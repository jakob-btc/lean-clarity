// Values that don't fit their declared type: stored, and given to each kind of call.
// usage: node harness/types.mjs <seed> <steps> <out.json>   (one step is one pass over the functions)
import { Cl } from "@stacks/transactions";
import fs from "fs";
import { record, u } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, dep, users, trace, pick, deploy, call, observeMaps, observeTokens, enterEpoch, save } = await record("types", seed);
const bytes = (...bs) => Cl.buffer(Uint8Array.from(bs));
const empty = Cl.list([]), full = Cl.list([bytes(1)]);
observeMaps(() => trace.steps.length < 2 ? [] : [[id("types"), "m", bytes(0)], [id("types"), "m", bytes(1)], [id("types"), "t", Cl.tuple({ k: bytes(1) })]]);
observeTokens(() => trace.steps.length < 2 ? [] : [[id("types"), "n", bytes(1), "owner-of"]]);
deploy("types-other", "harness/types-other.clar");
deploy("types", "harness/types.clar");
enterEpoch();
trace.people = [id("types"), id("types-other"), dep, ...users];

const fns = [...fs.readFileSync("harness/types.clar", "utf8").matchAll(/define-public \(([a-z-]+) \(l /g)].map((x) => x[1]);
for (let i = 0; i < Number(steps); i++) for (const fn of [...fns].sort(() => pick([-1, 1]))) {
  const user = pick(users);
  call("types", fn, [full], user);
  call("types", fn, [empty], user);
  // what a transaction itself passes
  call("types", "taken", [pick([bytes(), bytes(7), bytes(1, 2), u(1)])], user);
  call("types", fn, [pick([Cl.list([bytes(1, 2, 3, 4, 5)]), Cl.list([bytes(1), bytes(2), bytes(3)]), Cl.list([u(1)]), Cl.none()])], user);
}
save(out);
