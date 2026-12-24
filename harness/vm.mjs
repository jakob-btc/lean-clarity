// Runs transactions on the official VM (Clarinet simnet) and writes a trace for Lean to replay.
// Run it from the folder that contract paths are relative to; Lean reads them from the same place.
import { Cl } from "@stacks/transactions";
import fs from "fs";
import { start } from "./sim.mjs";

const EPOCH = process.env.EPOCH ?? "4.1"; // mainnet has been in epoch 4.1 since burn block 979500
export const SBTC = "SM3VDXK3WZZSA84XXFKAFAF15NNZX32CTSG82JFQ4";
export const MAX = 2n ** 128n - 1n;
export const u = Cl.uint, p = Cl.principal, B = Cl.bool;

/** A contract that says what is known of a block. */
export const ORACLE = `(define-read-only (ask (h uint)) {
  time: (get-stacks-block-info? time h), headerHash: (get-stacks-block-info? header-hash h), idHeaderHash: (get-stacks-block-info? id-header-hash h),
  tenureTime: (get-tenure-info? time h), vrfSeed: (get-tenure-info? vrf-seed h), burnHash: (get-tenure-info? burnchain-header-hash h),
  miner: (get-tenure-info? miner-address h), spendTotal: (get-tenure-info? miner-spend-total h), reward: (get-tenure-info? block-reward h),
  burnHeader: (get-burn-block-info? header-hash h), pox: (get-burn-block-info? pox-addrs h) })
  (define-read-only (supply) stx-liquid-supply)`;

/** Start a recording. `mode` names it, and `targets` lists, by contract, the functions whose every branch must be reached. */
export async function record(mode, seed, targets = {}) {
  let state = (Number(seed) * 2654435761 + 12345) >>> 0; // mulberry32
  const rand = () => { state = (state + 0x6d2b79f5) >>> 0; let t = state; t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const pick = (xs) => xs[Math.floor(rand() * xs.length)];
  const upTo = (n) => { let r = 0n; for (let i = 0; i < 4; i++) r = (r << 32n) | BigInt(Math.floor(rand() * 4294967296)); return r % (n + 1n); };

  const { sim, log } = await start();
  // As on mainnet, contracts are deployed in an epoch that accepts Clarity 4 and called in a later one.
  sim.setEpoch("3.3");
  function enterEpoch() {
    sim.setEpoch(EPOCH);
    if (sim.currentEpoch !== EPOCH) throw new Error(`this SDK has no epoch ${EPOCH}`);
  }
  const dep = sim.deployer;
  const users = ["ST1SJ3DTE5DN7X54YDH5D64R3BCB6A2AG2ZQ8YPD5", "ST2CY5V39NHDPWSXMW9QDT3HC3GD6Q6XX4CFRK9AG", "ST2JHG361ZXG51QTKY2NQCVBPPRRE2KZB1HR05NNC"];
  const id = (c) => (c.includes(".") ? c : `${dep}.${c}`);
  // the library escapes some characters as JSON does and Clarity doesn't; write them as they are
  const show = (v) => Cl.prettyPrint(v).replace(/\\(\\|"|u[0-9a-f]{4}|b|f)/g, (all, c) => (c === "\\" || c === '"' ? all : JSON.parse(`"${all}"`)));

  sim.deployContract("clock", "(define-read-only (now) { t: stacks-block-time, h: stacks-block-height, b: burn-block-height, n: tenure-height })", { clarityVersion: 4 }, dep);
  // simnet runs a transaction in the block it then leaves as the tip, so the clock is read afterwards
  const clock = () => {
    const v = sim.callReadOnlyFn("clock", "now", [], dep).result.value;
    return { time: String(v.t.value), height: String(v.h.value), burn: String(v.b.value), tenure: String(v.n.value) };
  };
  const stxBalances = () => Object.fromEntries([...(sim.getAssetsMap().get("STX") ?? [])].map(([k, v]) => [k, String(v)]));
  const trace = { mode, seed, epoch: EPOCH, targets, deployer: dep, stx: stxBalances(), steps: [] };
  const watched = [];
  let keys = () => [];
  /** Choose the map entries to observe: a function giving contract, map and key of each. */
  const observeMaps = (f) => { keys = f; };
  let tokens = () => [];
  /** Choose the non-fungible tokens to observe: a function giving contract, token, identifier and the contract's function for its owner. */
  const observeTokens = (f) => { tokens = f; };

  let chain = () => ({});
  /** Choose what to record beside each call about blocks and contracts, which the model takes as given. */
  const observeChain = (f) => { chain = f; };
  let known;
  /** What a contract declares. The simulator takes long to say, and it changes only when one is deployed. */
  const interfaceOf = (c) => (known ??= sim.getContractsInterfaces()).get(c);

  function entry(c, m, k) {
    try { return show(sim.getMapEntry(c, m, k)); } catch (e) {
      if (String(e?.message ?? e) === "value not found") return "none"; // how older SDKs say it
      throw e;
    }
  }
  const unclear = new Set(); // tokens of several contracts that simnet shows as one
  function observe() {
    const vars = {};
    for (const c of watched) {
      vars[c] = {};
      for (const v of interfaceOf(c).variables)
        if (v.access === "variable") vars[c][v.name] = show(sim.getDataVar(c, v.name));
    }
    const ft = {};
    for (const [asset, m] of sim.getAssetsMap()) {
      // simnet leaves out the address: its own sBTC, and any contract of that name, are `.sbtc-token`
      const [at, name, token] = asset.split("."), those = at ? [`${at}.${name}`] : watched.filter((c) => c.endsWith(`.${name}`));
      if (!at && name === "sbtc-token" && !those.includes(`${SBTC}.${name}`)) those.push(`${SBTC}.${name}`);
      if (those.length > 1) { unclear.add(asset); continue; }
      const [c] = those, full = `${c}.${token}`;
      if (!watched.includes(c)) continue;
      if (interfaceOf(c).non_fungible_tokens.some((t) => t.name === token)) continue;
      ft[full] = Object.fromEntries([...m].map(([k, v]) => [k, String(v)]));
    }
    const maps = keys().map(([c, m, k]) => [c, m, show(k), entry(c, m, k)]);
    const nfts = tokens().map(([c, t, i, fn]) => {
      const owner = sim.callReadOnlyFn(c, fn, [i], dep).result;
      return [`${c}.${t}`, show(i), owner.type === "none" ? "none" : owner.value.value];
    });
    return { vars, ft, stx: stxBalances(), nfts, maps };
  }
  // The VM's runtime errors that the model has. Anything else is a fault in this harness.
  const ABORTS = [["ArithmeticOverflow", "overflow"], ["ArithmeticUnderflow", "underflow"], ["DivisionByZero", "division by zero"], ["UnwrapFailure", "panic"],
    ["SupplyOverflow", "supply"], ["BadTokenName", "bad name"], ["Arithmetic(", "arithmetic"],
    // checks that the type checker let through
    ["RuntimeCheck(CircularReference", "check"], ["RuntimeCheck(BadTraitImplementation", "check"], ["RuntimeCheck(ReturnTypesMustMatch", "check"], ["is not public", "check"], ["RuntimeCheck(AtBlockUnavailable", "check"], ["RuntimeCheck(NameAlreadyUsed", "check"], ["RuntimeCheck(ExpectedContractPrincipalValue", "check"], ["RuntimeCheck(TypeValueError", "check"], ["RuntimeCheck(SequenceElementArityMismatch", "check"]];
  function abortKind(e) {
    const text = String(e?.message ?? e);
    const found = ABORTS.find(([name]) => text.includes(name));
    if (!found) throw new Error(`unexpected failure: ${text}`);
    return `abort: ${found[1]}`;
  }
  /** `brief` leaves the look at storage and tokens to the next step, which is much faster with many contracts. */
  function deploy(name, file, version = 4, sender = dep, watch = true, brief = false) {
    const src = fs.readFileSync(file, "utf8");
    // simnet ships with some contracts of its own; use them only if they are the recorded source
    const present = sim.getContractSource(`${sender}.${name}`);
    known = undefined;
    if (present === undefined) sim.deployContract(name, src, { clarityVersion: version }, sender);
    else if (present.trimEnd() !== src.trimEnd()) throw new Error(`${name}: simnet source differs from the recorded source`);
    if (watch) { watched.push(`${sender}.${name}`); trace.steps.push({ kind: "deploy", id: `${sender}.${name}`, file, version, sender, ...clock(), observe: brief ? { vars: {}, ft: {}, stx: stxBalances(), nfts: [], maps: [] } : observe() }); }
  }
  function call(c, fn, args, sender = dep, readOnly = false) {
    let result, events = [], moved = [], nftMoved = [], stxMoved = [];
    try {
      const r = readOnly ? sim.callReadOnlyFn(id(c), fn, args, sender) : sim.callPublicFn(id(c), fn, args, sender);
      result = show(r.result);
      events = r.events.filter((e) => e.event === "print_event").map((e) => show(e.data.value));
      // transfers and burns, in order; the model keeps the same list for allowances
      const left = (kind) => r.events.filter((e) => e.event === `${kind}_transfer_event` || e.event === `${kind}_burn_event`).map((e) => e.data);
      moved = left("ft").map((d) => [d.sender, d.asset_identifier.replace("::", "."), String(d.amount)]);
      nftMoved = left("nft").map((d) => [d.sender, d.asset_identifier.replace("::", "."), show(d.value)]);
      stxMoved = left("stx").map((d) => [d.sender, String(d.amount)]);
    } catch (e) { result = abortKind(e); }
    trace.steps.push({ kind: "call", contract: id(c), fn, args: args.map(show), sender, ...clock(), ...chain(args), result, events, moved, nftMoved, stxMoved, observe: observe() });
    return result;
  }
  /** Write the trace, and print how often each call gave each result. */
  function save(out) {
    fs.writeFileSync(out, JSON.stringify(trace));
    const calls = trace.steps.filter((s) => s.kind === "call");
    const tally = {};
    for (const c of calls) { const k = `${c.fn} ${c.result.startsWith("abort") ? "abort" : c.result.startsWith("(ok") ? "ok" : c.result.replace(/^\(err (.*)\)$/s, "err $1")}`; tally[k] = (tally[k] ?? 0) + 1; }
    log("SUMMARY " + JSON.stringify({ mode, seed, calls: calls.length, tally }));
  }
  return { unclear, sim, dep, users, id, show, trace, rand, pick, upTo, clock, observe, observeMaps, observeTokens, observeChain, deploy, call, enterEpoch, save };
}
