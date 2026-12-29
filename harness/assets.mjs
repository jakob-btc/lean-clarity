// Random calls to the contracts for STX, non-fungible tokens and allowances, and to one from before Clarity 4.
// usage: node harness/assets.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, MAX, u, p } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, dep, users, trace, rand, pick, upTo, observeMaps, observeTokens, deploy, call, enterEpoch, save } = await record("assets", seed);
deploy("probe-callee", "harness/probe-callee.clar");
deploy("legacy", "harness/legacy.clar", 2);
deploy("assets", "harness/assets.clar");
enterEpoch();
const self = id("assets"), legacy = id("legacy");
trace.people = [self, legacy, id("probe-callee"), dep, ...users];
const NAMES = ["a", "bcde"], badge = (by, name) => Cl.tuple({ by: p(by), name: Cl.stringAscii(name) });
observeTokens(() => [...[0, 1, 2, 3, 4].map((i) => [self, "item", u(i), "item-owner"]),
  ...users.flatMap((w) => NAMES.map((n) => [self, "badge", badge(w, n), "badge-owner"]))]);
observeMaps(() => users.map((w) => [legacy, "seen", p(w)]));
const who = () => pick([self, ...users]), item = () => u(upTo(4n)), few = () => u(upTo(12n)), amount = () => u(pick([0n, upTo(12n), upTo(12n), MAX]));
// names and texts that aren't one, at each edge of the rule
const TEXTS = ["*", "+", "-", "/", "=", "<", ">", "<=", ">=", "", "==", "**", "a b", "1a", "_a", "-a", "a.b", "a_b-c!?+<>=/*1", "!", "?", "A", "a".repeat(128), "a\"b", "a#", "<a", "~"];
const name = (t) => Cl.stringAscii(pick([t, t, "*", pick(TEXTS)]));
const gens = {
  "item-mint": () => [item(), p(who())], "item-send": () => [item(), p(who()), p(who())], "item-burn": () => [item(), p(who())], "item-look": () => [item()],
  "badge-mint": () => [Cl.stringAscii(pick(NAMES)), p(who())], "capped-mint": () => [u(upTo(60n)), p(who())], "capped-burn": () => [few()],
  pay: () => [amount(), p(who()), p(who())], "pay-memo": () => [amount(), p(who()), p(who())], burn: () => [amount(), p(who())],
  worth: () => [p(who())], heights: () => [],
  "stx-allowed": () => [few(), few(), few(), p(who())], "stx-two-limits": () => [few(), few(), few(), p(who())], "stx-forgotten": () => [few(), p(who())],
  "whose-ft": () => [p(who()), pick([Cl.none(), Cl.some(few())])], "whose-nft": () => [p(who()), pick([Cl.none(), Cl.some(Cl.list([item()]))])],
  "named-ft": () => [name("capped"), few(), few(), p(who())], "named-nft": () => [name("item"), item(), item(), p(who())],
  "named-first": () => [p(who()), name("capped"), pick([Cl.none(), Cl.some(few())])],
  "item-allowed": () => [Cl.list([item(), item()].slice(0, Number(upTo(2n)))), item(), p(who())], "item-joined": () => [item(), item(), item(), p(who())],
  "item-any": () => [item(), item(), item(), p(who())], "item-burned": () => [Cl.list([item(), item()]), item()], "item-forgotten": () => [item(), p(who())],
  everything: () => [item(), few(), p(who())], mixed: () => [few(), few(), item(), p(who())],
  restricted: () => [few(), few(), p(who())], "restricted-item": () => [item(), item(), p(who())], "restricted-other": () => [p(who()), few(), p(who())],
  "restricted-exit": () => [few(), few(), p(who())], "restricted-abort": () => [few(), few(), p(who())], nested: () => [few(), few(), few(), p(who())],
  "via-legacy": () => [u(upTo(20n)), p(who())],
  "pay-fee": () => [few(), pick([Cl.none(), Cl.some(few())]), p(who())], "pay-share": () => [few(), u(upTo(3n)), p(who())],
};
const old = {
  "pay-out": () => [amount(), p(pick([legacy, ...users]))], "owner-only": () => [few()], "as-who": () => [], kept: () => [few()], note: () => [],
  "old-names": () => [Cl.list([few(), few(), few()]), few()],
};
/** Keep everyone in funds, and the contract in items. */
function refill() {
  for (const w of [self, legacy, ...users]) call("assets", "pay", [u(40), p(dep), p(w)], dep);
  call("assets", "capped-mint", [u(5), p(self)], dep);
  for (const i of [1, 2, 3]) call("assets", "item-mint", [u(i), p(self)], dep);
}
const all = [...Object.keys(gens).map((f) => ["assets", f, gens[f]]), ...Object.keys(old).map((f) => ["legacy", f, old[f]])];
for (let i = 0; i < Number(steps); i++) {
  if (i % 12 === 0) refill();
  const [c, f, args] = i < all.length * 2 ? all[i % all.length] : pick(all);
  call(c, f, args(), rand() < 0.1 ? dep : pick(users));
}
save(out);
