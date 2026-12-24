// Random and hand-picked calls to the hBTC contracts, recorded on the official VM.
// usage, from the repository root: node hbtc/harness/record.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import { record, SBTC, u, p, B } from "../../harness/vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const OWNER = "SM1QXYXZG78DCWJZJKY0901KTK3350071W9YYRPMT";
// Entry points whose properties are proved or planned.
const { sim, dep, users, id, show, trace, rand, pick, upTo, clock, observe, observeMaps, deploy, call, enterEpoch, save } = await record("hbtc", seed, {
  "controller-hbtc-v1": ["log-reward", "settle-pending"],
  "vault-hbtc-v1-2": ["deposit", "request-redeem", "fund-claim", "fund-claim-many", "redeem", "redeem-many",
    "redeem-peg-out", "redeem-peg-out-many", "cancel-redeem"],
});
const lockCall = (fn, args) => sim.callPublicFn(`${SBTC}.sbtc-bootstrap-signers`, fn, args, dep).result;
function mint(token, to, amount) {
  // simulator-only: calls sBTC's private mint directly, since only the sBTC signers can mint or lock
  const r = sim.callPrivateFn(`${SBTC}.sbtc-token`, "protocol-mint-many-iter", [Cl.tuple({ amount: Cl.uint(amount), recipient: Cl.principal(to) })], dep);
  if (show(r.result) !== "(ok true)") throw new Error("mint failed");
  if (token.endsWith("-locked") && show(lockCall("lock", [Cl.uint(amount), Cl.principal(to)])) !== "(ok true)") throw new Error("lock failed");
  trace.steps.push({ kind: "mint", token, to, amount: String(amount), ...clock(), observe: observe() });
}
const M = "hbtc/contracts/mainnet/";
for (const n of ["sbtc-registry", "sbtc-token", "sbtc-withdrawal"]) deploy(n, `${M}${n}.clar`, 3, SBTC);
deploy("sbtc-bootstrap-signers", "hbtc/harness/locker.clar", 3, SBTC, false);
for (const n of ["sip-010-trait", "vault-trait-v1"]) deploy(n, `${M}${n}.clar`);
for (const n of ["hq-v1", "blacklist-v1", "token-hbtc", "state-hbtc-v1", "reserve-hbtc-v1", "reserve-fund-hbtc-v1",
  "fee-collector-hbtc-v1", "controller-hbtc-v1", "vault-hbtc-v1-2"]) deploy(n, `${M}${n}.clar`);
deploy("odd-token", "hbtc/harness/odd-token.clar");
deploy("proxy", "hbtc/harness/proxy.clar");
const S = "state-hbtc-v1", H = "hq-v1", C = "controller-hbtc-v1", V = "vault-hbtc-v1-2", sbtc = `${SBTC}.sbtc-token`;
const [alice, bob, keeper] = users;
// simnet starts the deployer with some sBTC; record it, then mint while in the deployment epoch
const start = observe().ft[`${sbtc}.sbtc-token`] ?? {};
for (const [to, amount] of Object.entries(start)) trace.steps.splice(1, 0, { kind: "mint", token: `${sbtc}.sbtc-token`, to, amount, ...clock(), observe: { vars: {}, ft: {}, stx: trace.stx, nfts: [], maps: [] } });
trace.steps[0].observe = { vars: {}, ft: {}, stx: trace.stx, nfts: [], maps: [] };
for (const w of [alice, bob]) mint(`${sbtc}.sbtc-token`, w, 10n ** 12n);
const fund = pick([0n, 1000n, 200000n, 5n * 10n ** 7n]);
if (fund > 0n) mint(`${sbtc}.sbtc-token`, id("reserve-fund-hbtc-v1"), fund);
enterEpoch();
const days = (n) => sim.mineEmptyBurnBlocks(Math.ceil(n * 144));
const protocol = [S, "reserve-hbtc-v1", "reserve-fund-hbtc-v1", "fee-collector-hbtc-v1", C, V].map(id);
for (const a of [...protocol, dep]) call(H, "request-protocol-update", [p(a), B(true)], OWNER);
for (const r of ["rewarder", "manager", "fee-setter", "guardian"]) call(H, `request-${r}-update`, [p(keeper), B(true)], OWNER);
call(S, "request-asset-add", [p(sbtc), Cl.bufferFromHex("00".repeat(32)), u(8), u(100), B(false)], OWNER);
call(S, "request-mgmt-fee-update", [u(pick([0, 5, 30, 55]))], OWNER);
call(S, "request-update-window-update", [u(3600)], OWNER);
call(S, "request-max-reward-update", [u(pick([5, 50, 100]))], OWNER);
call(S, "request-max-deviation-update", [u(pick([7, 60, 120]))], OWNER);
call(H, "confirm-protocol-request", [p(dep)], alice); // too early
days(1.1);
for (const a of [...protocol, dep]) call(H, "confirm-protocol-request", [p(a)], alice);
for (const r of ["rewarder", "manager", "fee-setter", "guardian"]) call(H, `confirm-${r}-request`, [p(keeper)], alice);
call(S, "confirm-asset-request", [p(sbtc)], alice);
for (const r of ["mgmt-fee", "update-window", "max-reward", "max-deviation"]) call(S, `confirm-${r}-request`, [], alice);
call(S, "set-deposit-cap", [u(10n ** 14n)], OWNER);
// before there are any shares
const op = (type, amount, add) => Cl.tuple({ type: Cl.stringAscii(type), amount: u(amount), "is-add": B(add) });
const update = (ops, reward, shares, who = dep) => call(S, "update-state", [Cl.list(ops),
  reward ? Cl.some(Cl.tuple({ reward: u(reward[0]), "is-add": B(reward[1]) })) : Cl.none(),
  shares ? Cl.some(Cl.tuple({ amount: u(shares[0]), "is-add": B(shares[1]), user: p(shares[2]) })) : Cl.none()], who);
update([op("pending-fees", 0, true)]);
update([op("pending-fees", 0, true)], [0, true]);
call(V, "deposit", [u(10n ** 9n + upTo(10n ** 10n)), Cl.none()], alice);
let claims = 0;
trace.people = [...protocol, dep, OWNER, ...users, `${SBTC}.sbtc-token`, SBTC];
observeMaps(() => Array.from({ length: claims + 1 }, (_, i) => [[id(V), "claims", Cl.tuple({ "claim-id": u(i + 1) })],
  [`${SBTC}.sbtc-registry`, "withdrawal-requests", u(i + 1)]]).flat());
// a Bitcoin address: 20 bytes for versions 0 to 4, 32 for 5 and 6
const btc = (version = "04", bytes = 20) => Cl.tuple({ hashbytes: Cl.bufferFromHex("ab".repeat(bytes)), version: Cl.bufferFromHex(version) });
const pegOut = (n, who, to = btc(), fee = 10n, c = V, fn = c === V ? "redeem-peg-out" : "peg-out") => call(c, fn, [u(n), to, u(fee)], who);
const pegOutMany = (ns, who, to = btc(), fee = 10n, c = V, fn = c === V ? "redeem-peg-out-many" : "peg-out-many") => call(c, fn, [Cl.list(ns.map((n) => u(n))), to, u(fee)], who);
const total = () => BigInt(sim.getDataVar(id(S), "total-assets").value);
const actions = {
  reward: () => { days(0.1); const cap = (total() * BigInt(sim.getDataVar(id(S), "max-reward").value)) / 10000n;
    const amount = pick([0n, 1n, upTo(cap / 50n), upTo(cap), upTo(cap), cap, cap + 1n]);
    call(C, "log-reward", [u(amount), B(rand() < 0.45)], rand() < 0.95 ? keeper : alice); },
  settle: () => call(C, "settle-pending", [], rand() < 0.9 ? keeper : bob),
  deposit: () => call(V, "deposit", [u(pick([0n, 99n, 100n, upTo(10n ** 9n)])), Cl.none()], pick([alice, bob])),
  request: () => { if (call(V, "request-redeem", [u(pick([50n, upTo(10n ** 8n), upTo(10n ** 9n)])), B(rand() < 0.3)], pick([alice, bob])).startsWith("(ok")) claims++; },
  fund: () => call(V, "fund-claim", [u(1n + upTo(BigInt(claims)))], pick([keeper, alice, bob])),
  fundMany: () => call(V, "fund-claim-many", [Cl.list([1, 2, 3].map(() => u(1n + upTo(BigInt(claims)))))], pick([keeper, alice])),
  redeem: () => { if (rand() < 0.5) days(3.1); call(V, "redeem", [u(1n + upTo(BigInt(claims)))], pick([alice, bob])); },
  redeemMany: () => { if (rand() < 0.5) days(3.1); call(V, "redeem-many", [Cl.list([1, 2, 3].map(() => u(1n + upTo(BigInt(claims)))))], pick(users)); },
  pegOut: () => { if (rand() < 0.5) days(3.1); pegOut(1n + upTo(BigInt(claims)), pick([alice, bob]), btc("06", 32), pick([0n, 10n, upTo(10n ** 6n)])); },
  pegOutMany: () => { if (rand() < 0.5) days(3.1); pegOutMany([1, 2].map(() => 1n + upTo(BigInt(claims))), pick([alice, bob])); },
  cancel: () => call(V, "cancel-redeem", [u(1n + upTo(BigInt(claims)))], pick([alice, bob])),
  rate: () => call(S, "set-reserve-rate", [u(pick([0, 500, 2500, 5000, 5001]))], OWNER),
  topUp: () => call(sbtc, "transfer", [u(upTo(300000n)), p(bob), p(id("reserve-fund-hbtc-v1")), Cl.none()], bob),
  raw: () => call(S, "update-state", [Cl.list([Cl.tuple({ type: Cl.stringAscii(pick(["total-assets", "pending-fees", "pending-rf", "other"])), amount: u(upTo(5000n)), "is-add": B(rand() < 0.5) })]), Cl.none(), Cl.none()], pick([dep, alice])),
  toggle: () => { const f = pick(["set-reward-enabled", "set-transfer-enabled", "set-vault-enabled"]); call(S, f, [B(false)], OWNER);
    call(C, "settle-pending", [], keeper); actions.reward(); call(S, f, [B(true)], OWNER); },
};
const names = ["reward", "reward", "reward", "reward", "settle", "settle", ...Object.keys(actions).slice(2)];
for (let i = 0; i < steps; i++) actions[pick(names)]();
errorPaths();

// Every refusal the target functions can give, one after another.
function errorPaths() {
  const T = "token-hbtc", L = "blacklist-v1", R = "reserve-hbtc-v1", F = "reserve-fund-hbtc-v1";
  const own = (c, fn, ...args) => call(c, fn, args, OWNER);
  const held = (asset, who) => (sim.getAssetsMap().get(asset) ?? new Map()).get(who) ?? 0n;
  const shares = (who) => held(`.${T}.hBTC`, who);
  const request = (n, who, express = false) => { const r = call(V, "request-redeem", [u(n), B(express)], who); if (r.startsWith("(ok")) claims++; return claims; };
  const fund = (n, who = keeper) => call(V, "fund-claim", [u(n)], who);
  const use = (fn, n, who = alice) => call(V, fn, [u(n)], who);
  const reward = (n, positive) => call(C, "log-reward", [u(n), B(positive)], keeper);
  const deposit = (n, who = alice) => call(V, "deposit", [u(n), Cl.none()], who);
  const settle = () => call(C, "settle-pending", [], keeper);
  const role = (who, on) => { own(H, "request-protocol-update", p(id(who)), B(on)); days(1.1); call(H, "confirm-protocol-request", [p(id(who))], alice); };
  const move = (c, asset, n, to, who = dep) => call(c, "transfer", [p(asset), u(n), p(to)], who);
  own(S, "set-deposit-cap", u(10n ** 14n)); deposit(10n ** 7n); deposit(10n ** 7n, bob);
  const open = request(1000, alice), funded = request(1000, alice);
  fund(funded, alice); // too early for anyone but a manager
  call(V, "fund-claim-many", [Cl.list([])], keeper);
  fund(funded); use("redeem", funded); // funded, still cooling down
  const everything = () => { deposit(1000); request(1000, alice); request(200, alice, true); use("redeem", funded); reward(1, false); settle(); move(R, sbtc, 1, id(V)); };
  // switches
  for (const [c, f] of [[H, "protocol"], [S, "vault"], [S, "deposit"], [S, "redeem"], [S, "request-redeem"], [S, "express"], [S, "express-limit"], [S, "transfer"], [S, "reward"]]) {
    own(c, `set-${f}-enabled`, B(false)); everything(); own(c, `set-${f}-enabled`, B(true)); }
  // blacklist
  own(L, "set-blacklister", p(keeper), B(true));
  const list = (who, full) => call(L, "add-blacklist", [Cl.list([Cl.tuple({ address: p(who), full: B(full) })])], keeper);
  const unlist = (who) => call(L, "remove-blacklist", [Cl.list([p(who)])], keeper);
  days(3.1);
  for (const full of [false, true]) for (const [soft, hard] of [[true, true], [false, true], [false, false]]) {
    own(L, "set-soft-blacklist-enabled", B(soft)); own(L, "set-full-blacklist-enabled", B(hard)); list(alice, full);
    deposit(1000);
    if (soft || (hard && full)) { request(1000, alice); use("cancel-redeem", open); use("redeem", funded); }
    call(T, "transfer", [u(5), p(alice), p(bob), Cl.none()], alice); call(T, "transfer", [u(5), p(bob), p(alice), Cl.none()], bob); unlist(alice); }
  own(L, "set-soft-blacklist-enabled", B(true)); own(L, "set-full-blacklist-enabled", B(true));
  list(id(V), true); use("cancel-redeem", open); unlist(id(V)); // the vault cannot give the shares back
  own(T, "set-blacklist-enabled", B(false)); call(T, "transfer", [u(5), p(alice), p(bob), Cl.some(Cl.bufferFromHex("aa"))], alice); own(T, "set-blacklist-enabled", B(true));
  // redeeming to Bitcoin
  const ready = () => { deposit(10n ** 5n); const n = request(10n ** 5n, alice); fund(n); return n; };
  const pegs = Array.from({ length: 4 }, ready); days(3.1);
  call(V, "redeem-many", [Cl.list([u(open), u(9999), u(pegs[3]), u(pegs[3])])], bob); // two entries fail, one pays, and then it is gone
  pegOut(9999, alice); pegOut(pegs[0], bob); pegOut(pegs[0], alice, btc(), 0n, "proxy"); pegOutMany([pegs[0]], alice, btc(), 0n, "proxy");
  pegOut(pegs[0], alice, btc(), 10n ** 9n); pegOut(pegs[0], alice, btc("07")); pegOut(pegs[0], alice, btc("04", 32)); pegOut(pegs[0], alice, btc("05", 20));
  pegOut(open, alice); pegOutMany([], alice); pegOutMany([9999], alice); pegOutMany([pegs[1], 9999, pegs[2]], alice); pegOutMany([pegs[1], open], alice);
  pegOutMany([pegs[1]], bob); pegOutMany([pegs[1]], alice, btc(), 10n ** 9n); pegOutMany([pegs[1]], alice, btc("07"));
  own(S, "set-redeem-enabled", B(false)); pegOut(pegs[0], alice); pegOutMany([pegs[0]], alice); call(V, "redeem-many", [Cl.list([u(pegs[0])])], alice); own(S, "set-redeem-enabled", B(true));
  const dust = request(300, alice); fund(dust); days(3.1); pegOut(dust, alice);
  pegOut(pegs[0], alice); pegOutMany([pegs[1], pegs[2]], alice);
  // sBTC's own checks, called directly
  const withdrawal = `${SBTC}.sbtc-withdrawal`, registry = `${SBTC}.sbtc-registry`;
  call(withdrawal, "initiate-withdrawal-request", [u(held(".sbtc-token.sbtc-token", alice) + 1n), btc(), u(0)], alice);
  call(sbtc, "protocol-lock", [u(5), p(alice), Cl.bufferFromHex("02")], alice);
  call(registry, "create-withdrawal-request", [u(5), u(0), p(alice), btc(), u(1)], alice);
  // tokens
  call(T, "transfer", [u(5), p(alice), p(bob), Cl.none()], bob); call(sbtc, "transfer", [u(5), p(alice), p(bob), Cl.none()], bob);
  call(sbtc, "transfer", [u(0), p(alice), p(bob), Cl.none()], alice); call(sbtc, "transfer", [u(5), p(alice), p(bob), Cl.some(Cl.bufferFromHex("bb"))], alice);
  // calls that only protocol contracts may make
  call(T, "mint-for-protocol", [u(5), p(alice)], alice); call(T, "burn-for-protocol", [u(5), p(alice)], alice); call(S, "increment-claim-id", [], alice);
  move(R, sbtc, 5, alice, alice); move(R, sbtc, 5, alice); move(R, id(T), 5, id(V)); move(F, id(T), 5, id(V)); move(F, sbtc, 5, alice, alice);
  for (const [c, addr] of [[R, id(R)], [F, id(F)]]) { move(c, sbtc, held(`.sbtc-token.sbtc-token`, addr) + 1n, id(V)); move(c, sbtc, 0, id(V)); }
  // a token that misbehaves, listed as an asset
  const O = "odd-token"; own(S, "request-asset-add", p(id(O)), Cl.bufferFromHex("00".repeat(32)), u(8), u(50), B(false)); days(1.1); call(S, "confirm-asset-request", [p(id(O))], alice);
  for (const c of [R, F]) { call(O, "mint", [u(100), p(id(c))], alice); move(c, id(O), 10, id(V)); call(O, "break", [B(true)], alice); move(c, id(O), 10, id(V), alice); call(O, "break", [B(false)], alice); }
  // accounting updates
  update([]); update([op("other", 1, true), op("total-assets", 1, true)]); update([op("pending-fees", 0, true)], null, [0, true, alice]);
  update([op("pending-fees", 0, true)], null, [shares(alice) + 1n, false, alice]); update([op("pending-fees", 0, true)], [total(), true]);
  // deposits
  deposit(1000, keeper); own(S, "set-deposit-cap", u(1)); deposit(1000); own(S, "set-deposit-cap", u(10n ** 14n));
  own(S, "set-min-deposit", u(1)); deposit(1); own(S, "set-min-deposit", u(100));
  // settings that make the cases below possible
  for (const [n, v] of [["mgmt-fee", 55], ["max-slippage", 50], ["min-redeem", 1], ["max-reward", 1000], ["max-deviation", 2000]]) own(S, `request-${n}-update`, u(v));
  days(1.1);
  for (const n of ["mgmt-fee", "max-slippage", "min-redeem", "max-reward", "max-deviation"]) call(S, `confirm-${n}-request`, [], alice);
  // rewards, each repeated within one window
  const read = (n) => BigInt(sim.getDataVar(id(S), n).value), rich = () => held(`.sbtc-token.sbtc-token`, id(F));
  const fee = () => (read("mgmt-fee") * (total() - read("pending-fees") - read("pending-rf"))) / 1000000n;
  const twice = (n, positive) => { days(1.1); reward(n, positive); reward(n, positive); };
  settle(); call(sbtc, "transfer", [u(3n * fee()), p(bob), p(id(F)), Cl.none()], bob);
  twice(1, false); twice(5n * fee(), true); days(1.1); reward(fee(), true); // the last pays its fee and no more
  update([op("pending-rf", fee() + 100n, true)]); twice(1, false); // covered by pending amounts alone
  settle(); role(F, false); update([op("pending-rf", 5, true)]); settle(); role(F, true); settle(); // the fund's share cannot be paid
  update([op("pending-rf", 5, true)]); settle(); // only a fund share is pending
  twice(rich() + 1000n, false); call(sbtc, "transfer", [u(3n * fee() + 1n), p(bob), p(id(F)), Cl.none()], bob); // more than the fund has
  const locked = 2n * fee() + 2000n; mint(`${sbtc}.sbtc-token-locked`, id(F), locked); // counted, but cannot be spent
  days(1.1); reward(rich() + 1000n, false); days(1.1); reward(rich() + locked + 1000n, false); days(1.1); reward(1, false);
  // a reserve that cannot pay what is pending
  days(1.1);
  reward(total() / 5000n, true); const all = held(`.sbtc-token.sbtc-token`, id(R)); move(R, sbtc, all, dep); settle(); fund(open);
  call(sbtc, "transfer", [u(all), p(dep), p(id(R)), Cl.none()], dep); settle();
  // express limit, then a vault without its role
  days(1.1); request(200, alice, true); request(200, alice, true); fund(claims, alice);
  use("cancel-redeem", claims); const express = request(1000, alice, true); fund(express); days(3.1); use("redeem", express); // pays the express fee
  role(V, false); request(200, alice); request(200, alice, true); fund(open); call(V, "fund-claim-many", [Cl.list([u(open)])], keeper); role(V, true);
  // fund all but one share: rounding moves the price too far
  for (let i = 1; i <= claims; i++) fund(i);
  call(T, "transfer", [u(shares(bob)), p(bob), p(alice), Cl.none()], bob);
  const last = request(shares(alice) - 1n, alice); fund(last); call(V, "fund-claim-many", [Cl.list([u(last)])], keeper); use("cancel-redeem", last);
  // a share worth less than one sat cannot be paid out
  update([op("total-assets", total() / 2n, false)]); update([op("total-assets", 1, false)], null, [shares(alice), true, alice]); fund(request(1, alice));
}
save(out);
