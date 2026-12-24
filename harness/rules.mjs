// Random calls to the contracts for rules that are easy to miss: what is evaluated, checks at run time, Clarity versions.
// usage: node harness/rules.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, MAX, u, p, B } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, users, trace, pick, upTo, deploy, call, enterEpoch, save } = await record("rules", seed);
deploy("rules-other", "harness/rules-other.clar");
deploy("rules", "harness/rules.clar");
deploy("rules-order", "harness/rules-order.clar");
deploy("order", "harness/order.clar");
deploy("late", "harness/late.clar");
deploy("rules-v1", "harness/rules-v1.clar", 1);
deploy("rules-v3", "harness/rules-v3.clar", 3);
enterEpoch();
trace.people = [id("rules"), id("rules-other"), ...users];
const bool = () => B(pick([true, false])), few = () => u(upTo(3n)), poker = () => p(id(pick(["rules", "rules-other", "rules-other"])));
const gens = {
  deployed: () => [], "eager-unwrap": () => [pick([Cl.none(), Cl.some(few())]), few()],
  "eager-unwrap-err": () => [pick([Cl.ok(few()), Cl.error(few())]), few()], "lazy-asserts": () => [bool(), few()],
  "eager-default": () => [pick([Cl.none(), Cl.some(few())]), few()], "lazy-logic": () => [bool(), few()], order: () => [few(), few()],
  poke: () => [few()], run: () => [poker(), few()], "run-constant": () => [u(upTo(9n))], which: () => [poker()],
  around: () => [few(), bool(), p(pick(users))], swap: () => [few()], common: () => [bool()], "field-names": () => [],
  "reserved-match": () => [pick([Cl.ok(few()), Cl.error(few())])], "reserved-late": () => [pick([Cl.ok(few()), Cl.error(few())])], "reserved-let": () => [bool()],
  "big-powers": () => [u(pick([0n, 1n, 2n, 3n, MAX])), u(pick([0n, 1n, 127n, 128n, 2n ** 32n - 1n, 2n ** 32n, MAX]))],
};
const all = [...Object.keys(gens).map((f) => ["rules", f, gens[f]]), ["rules-order", "f", () => []], ["order", "get-log", () => []], ["late", "all", () => []], ["late", "bump", () => []], ["rules-v1", "names", () => []], ["rules-v1", "inner", () => []], ["rules-v3", "names", () => []]];
for (let i = 0; i < Number(steps); i++) {
  const [c, f, args] = i < all.length * 2 ? all[i % all.length] : pick(all);
  call(c, f, args(), pick(users));
}
save(out);
