// Random calls to real contracts from mainnet, on the VM. Each program is a contract, what it names, and contracts that fit its traits.
// usage: node harness/real.mjs <seed> <part> <parts> <out.json> [contract]       with a contract at the end, only that one
import { Cl } from "@stacks/transactions";
import c32 from "c32check";
import crypto from "crypto";
import fs from "fs";
import path from "path";
import { bare, file, LIST, named, FIRST } from "./corpus.mjs";
import { ORACLE, record } from "./vm.mjs";

const [seed, part, parts, out, only] = process.argv.slice(2);
const dir = out.replace(/\.json$/, "");
fs.rmSync(dir, { recursive: true, force: true });
fs.mkdirSync(dir, { recursive: true });
const log = console.log, CALLS = 60, BOOT = "ST000000000000000000002AMW42H";

// Why the VM stops a call where the model has no answer or goes on, as docs/model.md says. Any other new error is a fault.
const UNMODELLED = { DefunctPoxContract: "it uses a stacking contract that the network has retired", IncorrectArgumentCount: "it passes a contract the wrong number of arguments" };

// The simulator is a test network, so every address becomes the one of the same key there.
const TEST = { 22: 26, 20: 21 };
const local = (s) => s.replace(/\bS[PM][0-9A-Z]{27,41}\b/g, (a) => { try { const [v, h] = c32.c32addressDecode(a); return c32.c32address(TEST[v], h); } catch { return a; } });

const list = new Map(JSON.parse(fs.readFileSync(LIST, "utf8")).map((c, i) => [c.id, { ...c, i }]));
for (const c of list.values()) c.src = fs.readFileSync(file(c.id), "utf8"), c.uses = named(c.id, c.src), c.text = bare(c.src);
/** The traits that a source mentions after this word, as `contract.trait`. */
const traits = (c, word) => [...c.text.matchAll(new RegExp(`\\(${word}\\s+(?:'(S[0-9A-Z]+))?\\.([\\w-]+)\\.([\\w-]+)`, "g"))].map((m) => `${m[1] ?? c.id.split(".")[0]}.${m[2]}.${m[3]}`);
for (const c of list.values()) c.fits = traits(c, "impl-trait"), c.wants = traits(c, "use-trait\\s+[\\w-]+");
/** A contract with all that it names, and what those name. */
function closure(ids, seen = new Set()) {
  for (const id of ids) if (list.has(id) && !seen.has(id)) { seen.add(id); closure(list.get(id).uses, seen); }
  return seen;
}
for (const c of list.values()) c.size = closure([c.id]).size;

// those that only define a trait or a constant have nothing to call
const targets = [...list.values()].filter((c) => (only ? c.id === only : /\(define-(public|read-only)/.test(c.text) && c.i % Number(parts) === Number(part)));
const programs = [], skipped = {}, ends = {};
const skip = (why, id) => (skipped[why] ??= []).push(id);
const plain = (e) => String(e?.message ?? e).replace(/^.*?-> /s, "").replace(/'?S[A-Z0-9]{28,}[\w.-]*/g, "…").replace(/\d+/g, "N").replace(/\s+/g, " ").slice(0, 160);

for (const target of targets) {
  // up to two small contracts for each trait that it takes
  const wanted = new Set(target.wants), extra = [];
  for (const t of wanted) extra.push(...[...list.values()].filter((c) => c.fits.includes(t) && c.size <= 12).sort((a, b) => a.size - b.size).slice(0, 2).map((c) => c.id));
  const ids = closure([target.id, ...extra]);
  const lacks = [...closure([target.id])].flatMap((id) => list.get(id).uses).find((id) => !list.has(id));
  const r = await record("real", Number(seed) * 100000 + target.i);
  const { sim, dep, users, trace, rand, pick, upTo } = r;
  const chance = (p) => rand() < p, int = (n) => Math.floor(rand() * n);
  const world = [...ids].map((id) => list.get(id)).sort((a, b) => a.i - b.i), here = (c) => local(c.id);
  const owners = [...new Set(world.map((c) => here(c).split(".")[0]))];
  for (const o of [...owners, ...users]) sim.mintSTX(o, 1000000000000n);
  sim.deployContract("oracle", ORACLE, { clarityVersion: 4 }, dep);
  trace.stxSupply = String(sim.callReadOnlyFn("oracle", "supply", [], dep).result.value);
  trace.stx = r.observe().stx;
  trace.people = [...new Set([...users, dep, ...owners, ...world.map(here)])];
  trace.program = target.id;

  // the network's own contracts, for names and stacking, are Clarity too, and the simulator has them already
  const boot = new Set(world.flatMap((c) => [...c.text.matchAll(/'SP0{10}\w*\.([\w-]+)/g)].map((m) => m[1])));
  for (const name of boot) {
    const src = sim.getContractSource(`${BOOT}.${name}`), f = path.join(dir, `${BOOT}.${name}.clar`);
    if (src === undefined) continue;
    fs.writeFileSync(f, src);
    r.deploy(name, f, Number(sim.getContractsInterfaces().get(`${BOOT}.${name}`).clarity_version.replace(/\D/g, "")), BOOT);
    trace.steps.at(-1).kind = "present";
  }
  let left = world, before = Infinity;
  const failed = {};
  while (left.length && left.length < before) {
    before = left.length;
    left = left.filter((c) => {
      const f = path.join(dir, `${here(c)}.clar`);
      fs.writeFileSync(f, local(c.src));
      const [sender, name] = here(c).split(".");
      sim.setEpoch([c.epoch, FIRST[c.version] ?? "2.0"].sort((a, b) => a - b).at(-1));
      try { r.deploy(name, f, c.version, sender, true, true); return false; } catch (e) { failed[c.id] = plain(e); return true; }
    });
  }
  if (left.includes(target)) { skip(lacks ? `names a contract that the list lacks, such as ${lacks.replace(/^S\w+/, "…")}` : `the VM refuses it: ${failed[target.id]}`, target.id); continue; }
  r.enterEpoch();

  const live = world.filter((c) => !left.includes(c));
  const hashes = Object.fromEntries(live.map((c) => [here(c), "0x" + crypto.createHash("sha512-256").update(local(c.src)).digest("hex")]));
  // what is known of each block, if a contract asks: only what is new since the last call
  const asks = live.some((c) => /\(get-(burn-|stacks-)?(block|tenure)-info\?/.test(c.text)), known = new Map();
  r.observeChain(() => {
    const blocks = {};
    for (let h = 0; asks && h <= Math.max(sim.blockHeight, sim.burnBlockHeight) + 1; h++) {
      const said = sim.callReadOnlyFn("oracle", "ask", [Cl.uint(h)], dep).result.value, b = {};
      for (const [k, v] of Object.entries(said)) if (v.type === "some") b[k] = Cl.prettyPrint(v.value);
      const text = JSON.stringify(b);
      if (known.get(h) !== text) known.set(h, text), blocks[h] = b;
    }
    return { blocks, hashes };
  });
  const all = sim.getContractsInterfaces(), abi = (c) => all.get(here(c));
  const fitting = live.filter((c) => c.fits.some((t) => wanted.has(t)));
  // numbers and texts that the sources use reach further than random ones
  const src = live.length > 12 ? target.text : live.map((c) => c.text).join("\n");
  const numbers = [...new Set([...src.matchAll(/(?<![\w-])u?(\d+)\b/g)].map((m) => BigInt(m[1])).filter((n) => n < 2n ** 127n))], texts = [...new Set([...src.matchAll(/"([ -!#-[\]-~]*)"/g)].map((m) => m[1]))];
  const number = () => chance(0.35) && numbers.length ? pick(numbers) + pick([0n, 0n, 1n]) : chance(0.06) ? pick([2n ** 127n - 1n, 2n ** 64n, upTo(2n ** 127n - 1n)]) : upTo(pick([3n, 3n, 20n, 1000n, 10n ** 6n, 10n ** 9n]));
  const people = [...users, ...owners, ...owners, ...live.map(here)];
  const said = []; // principals and numbers of earlier calls
  function value(t) {
    if (t === "uint128") { const n = chance(0.3) && said.length ? pick(said) : number(); said.push(n); return Cl.uint(n); }
    if (t === "int128") return Cl.int(chance(0.3) ? -number() : number());
    if (t === "bool") return Cl.bool(chance(0.5));
    if (t === "principal") return Cl.principal(pick(chance(0.6) ? users : people));
    if (t === "trait_reference") return Cl.principal(here(pick(fitting.length && chance(0.9) ? fitting : live)));
    if (t === "none") return Cl.none();
    if (t.buffer) return Cl.buffer(Uint8Array.from({ length: chance(0.6) ? t.buffer.length : int(t.buffer.length + 1) }, () => (chance(0.3) ? 0 : int(256))));
    const text = (n) => (chance(0.5) && texts.length ? pick(texts) : "abc 12-xyz".slice(0, int(11))).slice(0, n);
    if (t["string-ascii"]) return Cl.stringAscii(text(t["string-ascii"].length));
    if (t["string-utf8"]) return Cl.stringUtf8(text(t["string-utf8"].length));
    if (t.optional) return chance(0.4) ? Cl.none() : Cl.some(value(t.optional));
    if (t.response) return chance(0.6) ? Cl.ok(value(t.response.ok)) : Cl.error(value(t.response.error));
    if (t.list) return Cl.list(Array.from({ length: chance(0.8) ? int(Math.min(t.list.length, 4) + 1) : int(Math.min(t.list.length, 30) + 1) }, () => value(t.list.type)));
    if (t.tuple) return Cl.tuple(Object.fromEntries(t.tuple.map((f) => [f.name, value(f.type)])));
    throw new Error(`no value for ${JSON.stringify(t)}`);
  }
  const callable = (c) => abi(c).functions.filter((f) => f.access !== "private").map((f) => [c, f]);
  const own = callable(target), others = live.filter((c) => c !== target).flatMap(callable).filter(([, f]) => f.access === "public");
  if (!own.length) { skip("has no functions to call", target.id); continue; }
  const n = Math.min(CALLS, 4 * own.length + 8);
  const worked = []; // a call that went through is worth making again, by the same sender, with some of the same arguments
  for (let i = 0; i < n; i++) {
    const again = i >= own.length && worked.length && chance(0.4) ? pick(worked) : undefined;
    const [c, f] = again?.of ?? (i < own.length ? own[i] : others.length && chance(0.35) ? pick(others) : pick(own));
    if (chance(0.1)) sim.mineEmptyBlocks(1 + int(asks ? 5 : 200));
    const sender = again && chance(0.8) ? again.sender : pick(chance(0.45) ? [here(c).split(".")[0]] : chance(0.2) ? owners : users);
    const args = f.args.map((a, k) => (again && chance(0.6) ? again.args[k] : value(a.type)));
    try {
      const result = r.call(here(c), f.name, args, sender, f.access === "read_only");
      const end = (f.access === "public" ? "" : "read-only ") + (result.startsWith("abort") ? result : result.startsWith("(err") ? "err" : "ok");
      ends[end] = (ends[end] ?? 0) + 1;
      if (end === "ok") worked.push({ of: [c, f], sender, args });
    } catch (e) {
      const why = Object.keys(UNMODELLED).find((k) => String(e?.message ?? e).includes(k));
      if (!why) throw e;
      skip(`a single call: ${UNMODELLED[why]}`, `${c.id} ${f.name}`);
    }
  }
  for (const t of r.unclear) skip("the balances of one token: the simulator shows it as one with another contract's", `${target.id} ${t}`);
  programs.push(trace);
}
fs.writeFileSync(out, JSON.stringify({ mode: "real", programs }));
log(JSON.stringify({ targets: targets.length, ends, skipped }));
