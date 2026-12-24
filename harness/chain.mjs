// What contracts ask about blocks and accounts, and reading serialized values.
// usage: node harness/chain.mjs <seed> <steps> <out.json>
import { Cl, serializeCVBytes } from "@stacks/transactions";
import crypto from "crypto";
import { record, SBTC, MAX, u, p, B } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { sim, id, dep, users, trace, rand, pick, upTo, observeChain, deploy, call, enterEpoch, save } = await record("chain", seed);
deploy("chain", "harness/chain.clar");
deploy("chain-v2", "harness/chain-v2.clar", 2);
// What the model takes as given: every property of the block that is asked about, and every contract's hash.
sim.deployContract("oracle", `(define-read-only (ask (h uint)) {
  time: (get-stacks-block-info? time h), headerHash: (get-stacks-block-info? header-hash h), idHeaderHash: (get-stacks-block-info? id-header-hash h),
  tenureTime: (get-tenure-info? time h), vrfSeed: (get-tenure-info? vrf-seed h), burnHash: (get-tenure-info? burnchain-header-hash h),
  miner: (get-tenure-info? miner-address h), spendTotal: (get-tenure-info? miner-spend-total h), reward: (get-tenure-info? block-reward h),
  burnHeader: (get-burn-block-info? header-hash h), pox: (get-burn-block-info? pox-addrs h) })
  (define-read-only (supply) stx-liquid-supply)`, { clarityVersion: 4 }, dep);
enterEpoch();
trace.stxSupply = String(sim.callReadOnlyFn("oracle", "supply", [], dep).result.value);
const hashes = Object.fromEntries(["chain", "chain-v2", "SP000000000000000000002Q6VF78.pox-4"].map((c) => [id(c), "0x" + crypto.createHash("sha512-256").update(sim.getContractSource(id(c))).digest("hex")]));
observeChain((args) => {
  const block = {};
  if (args.length === 1 && args[0].type === "uint" && args[0].value < 2n ** 32n)
    for (const [k, v] of Object.entries(sim.callReadOnlyFn("oracle", "ask", args, dep).result.value)) if (v.type === "some") block[k] = Cl.prettyPrint(v.value);
  return { block, hashes };
});
trace.people = [id("chain"), dep, ...users];
const few = (n, f) => Array.from({ length: Math.floor(rand() * n) }, f);
const byte = () => Math.floor(rand() * 256), bytes = (n) => Uint8Array.from({ length: n }, byte);
const text = (n, chars) => few(n, () => pick([...chars])).join("");
const names = ["a", "chain", "no", "__transient", "1a", "a.b", "a_b-c", "", "a".repeat(40), "é", "a b"];
const contract = (n) => p(`${pick(users)}.${n}`);
const height = () => u(pick([0n, 1n, 2n, upTo(60n), BigInt(sim.blockHeight), BigInt(sim.blockHeight) + 1n, BigInt(sim.blockHeight) - upTo(3n), BigInt(sim.burnBlockHeight) + 1n - upTo(3n), 2n ** 32n - 1n, 2n ** 32n, MAX]));
const value = (d = 0) => pick([() => u(upTo(MAX)), () => Cl.int(5n - upTo(9n)), () => B(rand() < 0.5), () => p(pick(users)), () => contract("some-name"),
  () => Cl.buffer(bytes(Math.floor(rand() * 7))), () => Cl.stringAscii(text(7, "ab ~")), () => Cl.stringUtf8(text(7, "aé😀")), () => Cl.none(),
  ...(d > 2 ? [] : [() => Cl.some(value(d + 1)), () => Cl.ok(value(d + 1)), () => Cl.error(value(d + 1)),
    () => Cl.tuple({ a: value(d + 1) }), () => Cl.tuple({ a: u(1), b: value(d + 1) }), () => Cl.tuple({ a: u(2), b: Cl.some(Cl.list(few(4, () => Cl.int(3)))) }),
    () => Cl.tuple({ x: Cl.tuple({ a: u(1), z: value(d + 1) }), y: pick([Cl.ok(Cl.stringAscii(text(5, "ab"))), Cl.error(p(dep))]), zz: value(d + 1) }),
    () => Cl.list(few(5, () => Cl.buffer(bytes(4)))), () => Cl.list(few(4, () => u(3)))])])();
const name = (s) => [s.length, ...Buffer.from(s, "latin1")];
const one = [1, ...Array(15).fill(0), 1];
// tuples and strings that no honest encoder writes
const odds = () => [
  [12, 0, 0, 0, 2, ...name("a"), ...one, ...name("a"), ...one], [12, 0, 0, 0, 2, ...name("b"), 9, ...name("a"), ...one], [12, 0, 0, 0, 1, ...name("b"), 9],
  [12, 0, 0, 0, 2, ...name("a"), ...one, ...name("1"), 3], [12, 0, 0, 0, 2, ...name("a"), ...one, ...name("<="), 3], [12, 0, 0, 0, 0],
  [12, 0, 0, 0, 3, ...name("a"), ...one, ...name("c"), 3, ...name("c"), 4], [12, 0, 0, 0, 2, ...name("a"), ...one, ...name("c"), 12, 0, 0, 0, 0],
  [12, 0, 0, 0, 2, ...name("a"), ...one, ...name("c"), ...Array(Math.floor(rand() * 40)).fill(10), 9],
  [13, 0, 0, 0, 1, pick([0, 9, 10, 11, 12, 13, 31, 32, 126, 127, 200])], [14, 0, 0, 0, 2, 0xc3, pick([0xa9, 0x28])], [14, 0, 0, 0, 1, pick([0, 65, 0x80])],
  [6, 26, ...bytes(20), ...name(pick([...names, "a".repeat(41)]))], [5, pick([0, 22, 31, 32, 255]), ...bytes(20)], [10, 10, 9], [11, 0, 0, 0, 0], [11, 0, 0, 0, 4, 9, 9, 9, 9], [15], [],
  // one too long
  [13, 0, 0, 0, 6, ...Array(6).fill(97)], [14, 0, 0, 0, 6, ...Array(6).fill(97)], [2, 0, 0, 0, 6, ...Array(6).fill(1)], [11, 0, 0, 0, 4, ...Array(4).fill([2, 0, 0, 0, 0]).flat()]];
const odd = () => pick(odds());
// what is at a limit, read once in every run: names of contracts and fields, and how deep a field that the type doesn't have may go
const edges = [...odds(), ...[...names, "a".repeat(41), "a".repeat(128), "a".repeat(129)].map((n) => [6, 26, ...bytes(20), ...name(n)]),
  ...[...names, "a".repeat(127), "a".repeat(128), "a".repeat(129)].map((n) => [12, 0, 0, 0, 3, ...name("a"), ...one, ...name("b"), 9, ...name(n), 3]),
  ...[28, 29, 30, 31, 32, 33, 34].map((n) => [12, 0, 0, 0, 3, ...name("a"), ...one, ...name("b"), 9, ...name("c"), ...Array(n).fill(10), 9]),
  [12, 0, 0, 0, 3, ...name("a"), ...one, ...name("b"), 9, ...name("c"), 12, 0, 0, 0, 0], [12, 0, 0, 0, 3, ...name("a"), ...one, ...name("b"), 9, ...name("c"), 11, 0, 0, 0, 0]];
const encoded = () => {
  let b = rand() < 0.3 ? Uint8Array.from(odd()) : serializeCVBytes(value());
  if (rand() < 0.15) b = b.slice(0, Math.floor(rand() * b.length)); // cut short
  if (rand() < 0.1) b = Uint8Array.from([...b, byte()]);
  if (rand() < 0.1 && b.length) { b = Uint8Array.from(b); b[Math.floor(rand() * b.length)] = byte(); }
  return b;
};
const anyone = () => pick([p(SBTC), p(pick(users)), p(dep), p(id("chain")), p(id("chain-v2")), contract("missing"), p("ST000000000000000000002AMW42H"), p("SP000000000000000000002Q6VF78"),
  p("SP000000000000000000002Q6VF78.pox-4"), Cl.standardPrincipal(users[0])]);
const calls = [
  () => call("chain", "about-block", [height()], pick(users)), () => call("chain-v2", "about-block", [height()], pick(users)),
  () => call(pick(["chain", "chain-v2"]), "spent", [u(pick([0n, 2n ** 32n, MAX, BigInt(sim.blockHeight) + 5n]))], pick(users)),
  () => call("chain-v2", "back-then", [], pick(users)), () => call("chain", "hash-of", [anyone()], pick(users)),
  () => call("chain", "account", [anyone()], pick(users)), () => call("chain", "burn-some", [u(upTo(5n))], pick([dep, dep, users[0]])),
  () => call("chain", "take-apart", [anyone()], pick(users)),
  () => call("chain", "put-together", [Cl.buffer(Uint8Array.from(pick([[], [0], [20], [21], [22], [26], [31], [32], [255]]))), Cl.buffer(bytes(pick([20, 20, 20, 20, 19, 0]))),
    Cl.stringAscii(pick(names.filter((n) => n !== "é")))], pick(users)),
  () => call("chain", "as-text", [u(upTo(MAX)), Cl.int(500n - upTo(1000n)), B(rand() < 0.5), anyone(), Cl.buffer(bytes(Math.floor(rand() * 41))),
    Cl.stringUtf8(pick(["", "plain", "tab\t", "line\n", "nul\0", "é", "\x7f", "~ !", "\x0b", "\x0c"]))], pick(users)),
  () => call("chain", "read-simple", [Cl.buffer(encoded().slice(0, 200))], pick(users)), () => call("chain", "read-nested", [Cl.buffer(encoded().slice(0, 400))], pick(users)),
  () => call("chain", "read-nested", [Cl.buffer(encoded().slice(0, 400))], pick(users)),
];
for (const b of edges) for (const f of ["read-simple", "read-nested"]) call("chain", f, [Cl.buffer(Uint8Array.from(b).slice(0, 200))], users[0]);
for (let i = 0; i < Number(steps); i++) (i < calls.length ? calls[i] : pick(calls))();
save(out);
