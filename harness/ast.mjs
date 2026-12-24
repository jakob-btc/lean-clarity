// Writes the official parser's syntax tree of every contract, in the plain form that Replay.lean prints.
// usage: node harness/ast.mjs <contracts.json> <out.json>
// The list holds, in order of deployment: name, file, Clarity version, and the deployer if not the usual one.
import fs from "fs";
import { start } from "./sim.mjs";

const [list, out] = process.argv.slice(2);
const { sim } = await start();
sim.setEpoch("3.3");
const dep = sim.deployer;
const contracts = JSON.parse(fs.readFileSync(list, "utf8"));

const code = ([version, bytes]) => String(bytes.reduce((n, b) => (n << 8n) | BigInt(b), BigInt(version)));
const contractId = (c) => `${code(c.issuer)}.${c.name}`;
const chars = (tag, cs) => `${tag}[${cs.join(" ")}]`;
function literal(v) {
  const [kind, x] = Object.entries(v)[0];
  if (kind === "UInt") return `u${x}`;
  if (kind === "Int") return String(x);
  if (kind === "Principal") return x.Contract ? `'${contractId(x.Contract)}` : `'${code(x.Standard)}`;
  if (kind === "Sequence" && x.Buffer) return chars("0x", x.Buffer.data);
  if (kind === "Sequence" && x.String?.ASCII) return chars("a", x.String.ASCII.data);
  if (kind === "Sequence" && x.String?.UTF8) return chars("u", x.String.UTF8.data.map((b) => Buffer.from(b).toString().codePointAt(0)));
  throw new Error(`unknown literal ${JSON.stringify(v)}`);
}
function show({ expr }) {
  const [kind, x] = Object.entries(expr)[0];
  if (kind === "Atom") return x;
  if (kind === "List") return `(${x.map(show).join(" ")})`;
  if (kind === "LiteralValue" || kind === "AtomValue") return literal(x);
  if (kind === "TraitReference") return `<${x[0]}>`;
  if (kind === "Field") return `'${contractId(x.contract_identifier)}.${x.name}`;
  throw new Error(`unknown expression ${kind}`);
}

const trace = { mode: "ast", contracts: [] };
for (const [name, file, clarityVersion, sender = dep] of contracts) {
  const id = `${sender}.${name}`;
  const src = fs.readFileSync(file, "utf8");
  // the simulator accepts each version from some epoch on
  const epoch = { 5: "3.4", 6: "4.0", 7: "4.1" }[clarityVersion];
  if (epoch && sim.currentEpoch !== epoch) sim.setEpoch(epoch);
  const present = sim.getContractSource(id);
  if (present === undefined) sim.deployContract(name, src, { clarityVersion }, sender);
  else if (present.trimEnd() !== src.trimEnd()) throw new Error(`${name}: simnet source differs from the recorded source`);
  // the VM sorts definitions by dependency; list them in source order, and its order beside them
  const at = ({ span }) => span.start_line * 1e6 + span.start_column;
  const sorted = sim.getContractAST(id).expressions;
  const source = [...sorted].sort((a, b) => at(a) - at(b));
  trace.contracts.push({ id, file, forms: source.map(show), order: sorted.map((x) => source.indexOf(x)) });
}
fs.writeFileSync(out, JSON.stringify(trace));
