// Random calls to the contract for numbers, sequences, conversions and hashes.
// usage: node harness/values.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, SBTC, MAX, u, p, B } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, users, trace, rand, pick, upTo, deploy, call, enterEpoch, save } = await record("values", seed);
deploy("values", "harness/values.clar");
enterEpoch();
trace.people = [id("values"), ...users];
const TOP = 2n ** 127n;
const num = () => pick([0n, 1n, 2n, 3n, 7n, upTo(20n), upTo(300n), upTo(MAX), MAX, TOP, TOP - 1n, 2n ** 64n, 2n ** 64n - 1n]);
const signed = () => pick([0n, 1n, -1n, 2n, -2n, 7n, -7n, upTo(40n) - 20n, upTo(2n * TOP - 1n) - TOP, -TOP, TOP - 1n, 2n ** 64n, -(2n ** 64n)]);
const small = () => upTo(9n);
const int = (x) => Cl.int(x), few = (n, f) => Array.from({ length: Number(upTo(BigInt(n))) }, f);
const bytes = (n, zeros = 0.3) => Cl.buffer(Uint8Array.from({ length: n }, () => (rand() < zeros ? 0 : Math.floor(rand() * 256))));
const text = (n, chars) => few(n, () => pick([...chars])).join("");
const ascii = (n = 8) => Cl.stringAscii(text(n, "aabcz ~\\\"")), utf8 = (n = 8) => Cl.stringUtf8(text(n, "aebé€😀"));
const numerals = () => pick(["", "-", "+", "0", "-0", "+7", "-7", "007", "1 ", " 1", "12a", "1_0", "--1", "+-1", String(MAX), String(MAX + 1n), String(TOP), String(-TOP), String(-TOP - 1n), String(signed())]);
// lengths around the block sizes of the hashes
const LENGTHS = [0, 1, 3, 54, 55, 56, 63, 64, 65, 110, 111, 112, 119, 127, 128, 129, 134, 135, 136, 137, 239, 240, 271, 272, 273, 300];
let turn = Number(seed) * 7;
const uints = (f = small) => Cl.list(few(8, () => u(f()))), bools = () => Cl.list(few(8, () => B(rand() < 0.5)));
const two = () => [signed(), signed()].map(int);
const gens = {
  "int-add": two, "int-sub": two, "int-mul": two, "int-div": two, "int-rem": two, "int-cmp": two,
  "int-pow": () => [int(signed()), int(pick([0n, 1n, 2n, 3n, upTo(130n), -1n, 2n ** 32n, signed()]))].map((x, i) => (i === 0 && rand() < 0.6 ? int(upTo(12n) - 6n) : x)),
  "uint-pow": () => [u(pick([0n, 1n, 2n, 3n, 10n, num()])), u(pick([0n, 1n, upTo(130n), 2n ** 32n, num()]))],
  "int-many": () => [int(signed()), int(small()), int(small() - 5n)], "int-neg": () => [int(signed())], "uint-neg": () => [u(pick([0n, num()]))],
  constants: () => [],
  "uint-bits": () => [u(num()), u(num()), u(pick([small(), upTo(130n), num()]))], "int-bits": () => [...two(), u(pick([small(), upTo(130n), num()]))],
  "uint-root": () => [u(num())], "int-root": () => [int(signed())], "uint-log": () => [u(num())], "int-log": () => [int(signed())],
  signed: () => [u(num())], unsigned: () => [int(signed())], texts: () => [u(num()), int(signed())],
  parsed: () => [Cl.stringAscii(numerals()), Cl.stringUtf8(pick([numerals(), "١", "1é"]))],
  "from-bytes": () => [bytes(pick([0, 1, 2, 8, 15, 16, 16, 16]))],
  serialized: () => [int(signed()), u(num()), B(rand() < 0.5), p(pick([SBTC, id("values"), ...users])), bytes(Number(small() % 9n)), ascii(), utf8(),
    rand() < 0.5 ? Cl.none() : Cl.some(int(signed())), rand() < 0.5 ? Cl.ok(u(num())) : Cl.error(B(true))],
  "hash-bytes": () => [bytes(LENGTHS[turn++ % LENGTHS.length])], "hash-uint": () => [u(num())], "hash-int": () => [int(signed())],
  lists: () => [uints(), uints(), u(pick([small(), num()])), u(small()), u(small())],
  buffs: () => [bytes(Number(upTo(8n))), bytes(Number(upTo(8n))), u(pick([small(), num()])), u(small()), bytes(pick([0, 1, 1, 1, 1, 1]), 0.8)],
  asciis: () => [ascii(), ascii(), u(small()), u(small()), Cl.stringAscii(pick(["a", "b", "q", "a", "a", ""]))],
  utf8s: () => [utf8(), utf8(), u(small()), u(small()), Cl.stringUtf8(pick(["a", "é", "😀", "q", "é", ""]))],
  mapped: () => [uints(), bools(), bytes(Number(upTo(8n)))], folded: () => [uints(rand() < 0.1 ? num : small), bools(), ascii(), utf8()],
  "folded-sub": () => [uints(), u(small())], filtered: () => [uints(), bools(), bytes(Number(upTo(8n))), ascii(), utf8()],
};
const names = Object.keys(gens);
for (let i = 0; i < Number(steps); i++) {
  const f = i < names.length * 2 ? names[i % names.length] : pick(names);
  call("values", f, gens[f](), pick(users));
}
save(out);
