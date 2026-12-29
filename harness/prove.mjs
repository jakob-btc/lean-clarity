// Makes the calls with which `clarity prove --json` breaks a property on the official VM, and asks the property there.
// usage: node harness/prove.mjs <folder with Clarinet.toml> <answers.json>
import { Cl } from "@stacks/transactions";
import fs from "fs";
import { start } from "./sim.mjs";

const show = (v) => Cl.prettyPrint(v);
/** Read a value as `clarity prove --json` writes it. The library's own parser takes no large numbers and no escapes. */
function parse(text) {
  const tokens = text.match(/u?"(?:[^"\\]|\\.)*"|'[\w.-]+|[(){}:]|[^\s(){}:,]+/g);
  const next = () => {
    const t = tokens.shift();
    if (t === "{") {
      const fields = {};
      while (tokens[0] !== "}") { const name = tokens.shift(); tokens.shift(); fields[name] = next(); }
      tokens.shift();
      return Cl.tuple(fields);
    }
    if (t === "(") {
      const kind = tokens.shift(), all = [];
      while (tokens[0] !== ")") all.push(next());
      tokens.shift();
      return kind === "list" ? Cl.list(all) : { some: Cl.some, ok: Cl.ok, err: Cl.error }[kind](all[0]);
    }
    if (t[0] === "'") return Cl.principal(t.slice(1));
    if (t[0] === '"') return Cl.stringAscii(JSON.parse(t));
    if (t.startsWith('u"')) return Cl.stringUtf8(JSON.parse(t.slice(1)));
    if (t.startsWith("0x")) return Cl.bufferFromHex(t.slice(2));
    if (t === "none") return Cl.none();
    if (t === "true" || t === "false") return Cl.bool(t === "true");
    return t[0] === "u" ? Cl.uint(BigInt(t.slice(1))) : Cl.int(BigInt(t));
  };
  return next();
}
const log = (s) => process.stdout.write(s + "\n"); // the simulator silences the console
let wrong = 0;
const [dir, file] = process.argv.slice(2);
const answers = JSON.parse(fs.readFileSync(file, "utf8"));
const sources = [...fs.readFileSync(`${dir}/Clarinet.toml`, "utf8").matchAll(/\[contracts\."?([^\]"]+)"?\]\s*path\s*=\s*"([^"]+)"\s*clarity_version\s*=\s*(\d)/g)].map(([, name, file, version]) => {
  const read = (f) => (fs.existsSync(f) ? fs.readFileSync(f, "utf8") : ""), at = `${dir}/${file}`;
  return { name, version: Number(version), src: `${read(at)}\n${read(at.replace(/\.clar$/, ".tests.clar"))}` };
});
/** The contracts that a source names after `before`. */
const names = (c, before = "[\\s(]") =>
  [...c.src.replace(/;;.*/g, "").matchAll(new RegExp(`${before}(?:'(S[0-9A-Z]{20,}\\.[\\w-]+)|\\.([a-zA-Z][\\w-]*))`, "g"))].map((m) => m[1] ?? m[2]);
// one of the project's own can be named with or without its address
const is = (d, u) => u === d.name || d.name.endsWith(`.${u}`) || (!d.name.includes(".") && u === `ST1PQHQKV0RJXZFY1DGX8MNSNYVE3VGZJSRTPGZGM.${d.name}`);
const found = (c, before) => sources.filter((d) => d !== c && names(c, before).some((u) => is(d, u)));
/** Those that have to be there first: it calls them or uses their traits. */
const needs = new Map(sources.map((c) => [c, found(c, "(?:contract-call\\?|use-trait\\s+[\\w-]+|impl-trait)\\s+")]));
const reaches = (c, d, seen = new Set()) => c === d || (!seen.has(c) && !!seen.add(c) && needs.get(c).some((e) => reaches(e, d, seen)));
// each after those that it names, unless they need it
const contracts = [], open = new Set();
const add = (c) => {
  if (open.has(c)) return;
  open.add(c);
  [...needs.get(c), ...found(c).filter((d) => !reaches(d, c))].forEach(add);
  contracts.push(c);
};
sources.forEach(add);
// what the project lacks can't be deployed
const here = (u) => sources.some((d) => is(d, u)) || /^S[PMTN]0{10,}/.test(u);
const lacks = [...new Set(sources.flatMap((c) => names(c)))].filter((u) => !here(u));
if (lacks.length) log(`not in the project: ${lacks.join(", ")}`);
/** `totals` are the sums that stand behind the `sum-of-` functions, once they are known: a second run then has them in the source, also while the calls run. */
async function check(a, totals = {}) {
  const { sim } = await start();
  const steps = [];
  try {
    sim.setEpoch("3.3");
    for (const c of contracts) {
      const [address, name] = c.name.includes(".") ? c.name.split(".") : [sim.deployer, c.name];
      // what `any-call` stands for
      let src = a.test?.any && `${address}.${name}` === a.contract ? c.src.replace(/\(define-private\s+\(any-call\)\s+true\s*\)/, () => `(define-private (any-call) (is-ok ${a.test.any}))`) : c.src;
      for (const [s, total] of Object.entries(totals)) if (s.startsWith(`${address}.${name} `))
        src = src.replace(new RegExp(`(\\(define-(?:private|read-only)\\s+\\(${s.split(" ")[1].replace(/[^\w-]/g, "\\$&")}\\)\\s+)u0\\s*\\)`), (_, head) => `${head}${total > 2n ** 128n - 1n ? "(/ u1 u0)" : `u${total}`})`);
      if (sim.getContractSource(`${address}.${name}`) === undefined) sim.deployContract(name, src, { clarityVersion: c.version }, address);
    }
    for (const s of a.standIns ?? []) { const [address, name] = s.contract.split("."); sim.deployContract(name, s.source, { clarityVersion: 3 }, address); }
    // a contract that isn't in the project makes its calls as itself
    for (const who of new Set(a.calls.map((c) => c.sender).filter((s) => s.includes(".")))) {
      const [address, name] = who.split(".");
      sim.deployContract(name, a.calls.map((c, i) => (c.sender === who ? `(define-public (go-${i}) (as-contract (contract-call? '${c.contract} ${c.fn} ${c.args.join(" ")})))` : "")).join("\n"), { clarityVersion: 3 }, address);
    }
    sim.setEpoch("4.1");
    // as in the model: all who call have STX, and the first one asks
    const people = [...a.accounts, ...a.calls.map((c) => c.sender), ...(a.test ? [a.test.sender] : [])].filter((s) => !s.includes(".") && s !== sim.deployer);
    for (const who of new Set(people)) sim.transferSTX(1000000000000n, who, sim.deployer);
    const [some] = sim.getAccounts().values();
    for (const [i, c] of a.calls.entries()) {
      if (sim.blockHeight < c.height - 1) sim.mineEmptyBlocks(c.height - 1 - sim.blockHeight);
      const r = c.sender.includes(".") ? sim.callPublicFn(c.sender, `go-${i}`, [], some) : sim.callPublicFn(c.contract, c.fn, c.args.map(parse), c.sender);
      steps.push(`${c.fn}: ${show(r.result)}`);
      if (r.result.type !== "ok") throw new Error("a call fails");
    }
    if (a.sums && !Object.keys(totals).length) {
      const one = (s, args) => { try { return sim.callReadOnlyFn(s.contract, s.of, args, a.accounts[0]); } catch { return sim.callPrivateFn(s.contract, s.of, args, a.accounts[0]); } };
      for (const s of a.sums) totals[`${s.contract} ${s.name}`] = s.args.reduce((n, args) => n + BigInt(one(s, args.map(parse)).result.value), 0n);
      return await check(a, totals);
    }
    let end;
    if (a.test && sim.blockHeight < a.test.height - 1) sim.mineEmptyBlocks(a.test.height - 1 - sim.blockHeight);
    try {
      const args = a.args.map(parse);
      end = show((a.test ? sim.callPrivateFn(a.contract, a.property, args, a.test.sender) : sim.callReadOnlyFn(a.contract, a.property, args, a.accounts[0])).result);
    } catch (e) {
      if (!/runtime error|Runtime/i.test(String(e?.message ?? e))) throw e;
      end = "aborted";
    }
    const agrees = a.test ? end.startsWith("(err") : end !== "true";
    if (!agrees) wrong++;
    log(`${agrees ? "broken on the VM, too" : "NOT BROKEN"}: ${a.property} is ${end} after ${steps.join(", ") || "deployment"}`);
  } catch (e) { wrong++; log(`NOT CONFIRMED: ${a.property}: ${String(e?.message ?? e).slice(0, 300)} after ${steps.join(", ")}`); }
}
for (const a of answers.filter((a) => a.answer === "broken")) await check(a);
process.exit(wrong ? 1 : 0);
