// The official parser's syntax tree in the plain form that Replay.lean prints, as harness/ast.mjs writes it.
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
/** Definitions in source order, and the VM's order of them. */
export function tree(ast) {
  const at = ({ span }) => span.start_line * 1e6 + span.start_column;
  const source = [...ast.expressions].sort((a, b) => at(a) - at(b));
  return { forms: source.map(show), order: ast.expressions.map((x) => source.indexOf(x)) };
}
