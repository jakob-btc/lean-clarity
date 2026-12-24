// Random calls to the example contracts.
// usage: node harness/examples.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, MAX, u, p } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, dep, users, trace, pick, upTo, observeMaps, observeTokens, deploy, call, enterEpoch, save } =
  await record("examples", seed, { coin: ["transfer", "mint", "get-name", "get-symbol", "get-decimals", "get-balance", "get-total-supply", "get-token-uri"], bank: ["deposit", "withdraw"], owned: ["set-fee"], split: ["pay-two"],
    market: ["mint", "transfer", "offer", "cancel", "buy"] });
deploy("coin", "Examples/coin.clar");
deploy("bank", "Examples/bank.clar");
deploy("owned", "Examples/owned.clar");
deploy("split", "Examples/split.clar");
deploy("market", "Examples/market.clar");
enterEpoch();
trace.people = [id("bank"), id("market"), dep, ...users];
const ITEMS = [0, 1, 2, 3, 4, 5].map((i) => u(i));
observeMaps(() => [...users.map((w) => [id("bank"), "balances", Cl.tuple({ owner: p(w) })]), ...ITEMS.map((i) => [id("market"), "listings", i])]);
observeTokens(() => ITEMS.map((i) => [id("market"), "item", i, "owner-of"]));
const amount = () => u(pick([0n, 1n, upTo(100n), upTo(100n), MAX]));
const actions = [
  () => call("coin", "mint", [u(upTo(100n)), p(pick(users))], pick(users)),
  () => call("coin", "transfer", [amount(), p(pick(users)), p(pick([id("bank"), ...users])),
    pick([Cl.none(), Cl.some(Cl.bufferFromAscii("hello"))])], pick(users)),
  () => call("coin", pick(["get-name", "get-symbol", "get-decimals", "get-total-supply", "get-token-uri"]), [], pick(users), true),
  () => call("coin", "get-balance", [p(pick(users))], pick(users), true),
  () => call("bank", "deposit", [amount()], pick(users)),
  () => call("bank", "withdraw", [amount()], pick(users)),
  () => call("owned", "set-fee", [amount()], pick([dep, ...users])),
  () => call("split", "pay-two", [amount(), p(pick(users)), p(pick([id("bank"), ...users]))], pick(users)),
  () => call("market", "mint", [pick(ITEMS)], pick(users)),
  () => call("market", "transfer", [pick(ITEMS), p(pick(users))], pick(users)),
  () => call("market", "offer", [pick(ITEMS), amount()], pick(users)),
  () => call("market", "cancel", [pick(ITEMS)], pick(users)),
  () => call("market", "buy", [pick(ITEMS)], pick([dep, ...users])),
  () => {
    const item = pick(ITEMS), seller = pick(users);
    call("market", "mint", [item], seller);
    call("market", "offer", [item, u(1n + upTo(100n))], seller);
    call("market", "buy", [item], pick([dep, ...users])); // only the deployer starts with STX
  },
];
for (let i = 0; i < Number(steps); i++) pick(actions)();
save(out);
