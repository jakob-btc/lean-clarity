// Random contracts, run on the VM with random arguments. Each program is one to three contracts that call each other.
// usage: node harness/fuzz.mjs <seed> <programs> <out.json> [program]       with a number at the end, only that program
import { Cl } from "@stacks/transactions";
import crypto from "crypto";
import fs from "fs";
import path from "path";
import { generator } from "./generate.mjs";
import { record } from "./vm.mjs";

const [seed, count, out, only] = process.argv.slice(2);
const dir = out.replace(/\.json$/, "");
fs.rmSync(dir, { recursive: true, force: true });
fs.mkdirSync(dir, { recursive: true });
const log = console.log, EPOCHS = { 5: "3.4", 6: "4.0", 7: "4.1" }; // others go in epoch 3.3
const programs = [], refusals = {}, ends = {}, unknown = [];
let tried = 0, deployed = 0;

for (let k = Number(only ?? 0); k < (only ? Number(only) + 1 : Number(count)); k++) {
  const r = await record("fuzz", Number(seed) * 10000 + k);
  const { sim, id, dep, users, trace, rand, pick, upTo } = r;
  const size = 1 + Math.floor(rand() * 3), names = ["c0", "c1", "c2"].slice(0, size);
  const people = [...users, dep, ...names.map(id)];
  for (const p of people) if (p !== dep) sim.transferSTX(500n, p, dep);
  sim.deployContract("oracle", "(define-read-only (supply) stx-liquid-supply)", { clarityVersion: 4 }, dep);
  trace.stxSupply = String(sim.callReadOnlyFn("oracle", "supply", [], dep).result.value);
  trace.stx = r.observe().stx;
  trace.people = people;
  trace.program = `${seed}-${k}`;
  const make = generator({ rand, pick, upTo }, people), trait = size > 1 ? make.trait("c0") : undefined, world = [];
  r.observeMaps(() => world.flatMap((g) => g.maps.flatMap((m) => m.keys.map(({ v }) => [id(g.name), m.name, v]))));
  r.observeTokens(() => world.flatMap((g) => g.nfts.flatMap((n) => n.keys.map(({ v }) => [id(g.name), n.name, v, n.owner]))));
  for (const [i, name] of names.entries()) {
    for (let attempt = 0; attempt < 4 && world.length === i; attempt++) {
      const version = rand() < 0.6 ? 4 : 1 + Math.floor(rand() * 7), g = make.contract(name, version, [...world], trait, i > 0 && i === size - 1), file = path.join(dir, `${k}-${name}.clar`);
      fs.writeFileSync(file, g.source);
      tried++;
      world.push(g);
      sim.setEpoch(EPOCHS[version] ?? "3.3");
      try { r.deploy(name, file, version); deployed++; } catch (e) {
        world.pop();
        const why = String(e?.message ?? e).replace(/^.*?-> /s, "").replace(/\b[a-zA-Z]+-?\d+\b/g, "_").replace(/\d+/g, "N").slice(0, 110);
        (refusals[why] ??= []).push(`${k}-${name}#${attempt}`);
        fs.writeFileSync(`${file}.refused${attempt}`, `;; ${e?.message ?? e}\n${g.source}`);
      }
    }
    if (world.length === i) break;
  }
  if (!world.length) continue;
  r.enterEpoch();
  const hashes = Object.fromEntries(world.map((g) => [id(g.name), "0x" + crypto.createHash("sha512-256").update(g.source).digest("hex")]));
  r.observeChain(() => ({ block: {}, hashes }));
  const fns = world.flatMap((g) => g.fns.filter((f) => f.kind === "public").map((f) => [g, f]));
  const targets = world.filter((g) => g.implements).map((g) => id(g.name));
  for (let i = 0; i < 40; i++) {
    const [g, f] = i < fns.length ? fns[i] : pick(fns);
    const args = f.params.map((p) => (p.t.k === "trait" ? Cl.principal(rand() < 0.85 ? pick(targets) : id(pick(world).name)) : make.value(p.t)));
    try {
      const result = r.call(g.name, f.name, args, rand() < 0.2 ? dep : pick(users));
      const end = result.startsWith("abort") ? result : result.startsWith("(ok") ? "ok" : "err";
      ends[end] = (ends[end] ?? 0) + 1;
    } catch (e) { unknown.push(`${seed}-${k} ${g.name}.${f.name}: ${String(e?.message ?? e).slice(0, 200)}`); break; }
  }
  programs.push(trace);
}
fs.writeFileSync(out, JSON.stringify({ mode: "fuzz", programs }));
log(`seed ${seed}: ${programs.length} programs; the VM accepted ${deployed} of ${tried} contracts (${Math.round((100 * deployed) / tried)}%)`);
log("calls: " + JSON.stringify(ends));
for (const [why, at] of Object.entries(refusals).sort(([, a], [, b]) => b.length - a.length)) log(`  refused ${at.length}: ${why} (${at[0]})`);
for (const u of unknown) log(`  unknown failure: ${u}`);
