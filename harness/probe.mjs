// Random calls to a contract with one function per VM behaviour.
// usage: node harness/probe.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, SBTC, MAX, u, p } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { dep, users, id, trace, rand, pick, upTo, observeMaps, deploy, call, enterEpoch, save } = await record("probe", seed);
deploy("probe-callee", "harness/probe-callee.clar");
deploy("probe", "harness/probe.clar");
enterEpoch();
const self = id("probe");
trace.people = [self, id("probe-callee"), dep, ...users];
observeMaps(() => [dep, ...users].flatMap((w) => [0, 1, 2, 3, 9].map((i) => [self, "book", Cl.tuple({ id: u(i), who: p(w) })])));
const opt = () => (rand() < 0.5 ? Cl.none() : Cl.some(u(upTo(9n))));
const res = () => (rand() < 0.5 ? Cl.ok(u(upTo(9n))) : Cl.error(u(upTo(9n))));
const num = () => pick([0n, 1n, 2n, 3n, 7n, upTo(20n), upTo(200n), upTo(MAX), MAX, 2n ** 64n, 2n ** 64n - 1n]);
const small = () => pick([0n, 1n, 2n, 5n, upTo(12n), upTo(40n)]);
const who = () => pick([self, ...users]);
const gens = {
  add: () => [u(num()), u(num())], sub: () => [u(num()), u(num())], mul: () => [u(num()), u(num())],
  div: () => [u(num()), u(num())], rem: () => [u(num()), u(num())], power: () => [u(pick([0n, 1n, 2n, 3n, 10n])), u(upTo(140n))],
  many: () => [u(num()), u(small()), u(small())], listed: () => [u(num()), u(num())], sub3: () => [u(num()), u(small()), u(small())],
  div3: () => [u(num()), u(small()), u(small())], cmp: () => [u(small()), u(small())], lazy: () => [u(small())],
  "cmp-buff": () => [Cl.bufferFromHex(pick(["01", "02", "0100", "ff", "0101"])), Cl.bufferFromHex(pick(["01", "02", "0100", "ff"]))],
  "buff-uint": () => [Cl.bufferFromHex(pick(["", "00", "07", "0100", "00ff", "ff".repeat(16), "0102030405060708090a0b0c0d0e0f10"]))],
  "private-err-keeps": () => [u(upTo(200n))], "public-err-reverts": () => [], "callee-ok-kept": () => [u(small())],
  "callee-err-reverted": () => [u(small())], "callee-ok-then-err": () => [u(small())], "callee-abort": () => [u(small())],
  "early-private": () => [u(upTo(20n))], asserted: () => [u(upTo(8n))], tried: () => [u(upTo(200n))],
  unwrapped: () => [opt()], "unwrapped-err": () => [res()], panics: () => [opt()], matched: () => [opt(), res()],
  folded: () => [Cl.list(Array.from({ length: 1 + Math.floor(rand() * 5) }, () => u(small())))],
  "folded-checked": () => [Cl.list(Array.from({ length: 1 + Math.floor(rand() * 4) }, () => u(upTo(10n))))],
  mapped: () => [Cl.list(Array.from({ length: Math.floor(rand() * 5) }, () => u(upTo(10n))))],
  tuples: () => [u(small())], maps: () => [u(upTo(3n)), u(small())], keep: () => [u(upTo(3n)), u(small())],
  mint: () => [u(small()), p(who())], burn: () => [u(small()), p(who())], send: () => [u(small()), p(who()), p(who())],
  balances: () => [p(who())], "who-as-contract": () => [], "who-direct": () => [],
  allowed: () => [u(small()), u(small()), p(who())], "allowed-any": () => [u(small()), u(small()), p(who())],
  "allowed-twice": () => [u(small()), u(upTo(5n)), p(who())], "not-allowed": () => [u(small()), p(who())],
  "exit-kept": () => [u(small()), u(small()), p(who())], "abort-inside": () => [u(small()), u(small()), p(who())],
  "sender-spends": () => [u(small()), p(who())], dynamic: () => [p(id("probe-callee")), u(small())],
  "read-only-events": () => [u(small())], standard: () => [p(pick([self, SBTC, ...users]))],
  "panics-err": () => [res()], "panics-ok": () => [res()], kinds: () => [opt(), res()],
};
const names = Object.keys(gens);
call("probe", "mint", [u(5), p(self)], dep);
call("probe", "mint", [u(MAX), p(self)], dep); // supply would overflow
for (let i = 0; i < steps; i++) {
  if (i % 5 === 0) call("probe", "mint", [u(1n + upTo(30n)), p(self)], pick(users));
  const f = i < names.length * 2 ? names[i % names.length] : pick(names);
  call("probe", f, gens[f](), pick(users));
}
save(out);
