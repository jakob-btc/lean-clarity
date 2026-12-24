// Signatures, Merkle proofs and Bitcoin transactions: good ones, and ones that are a little wrong.
// usage: node harness/keys.mjs <seed> <steps> <out.json>
import { Cl } from "@stacks/transactions";
import crypto from "crypto";
import { record, MAX, u } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { sim, id, dep, users, trace, rand, pick, upTo, deploy, call, enterEpoch, save } = await record("keys", seed);
deploy("keys", "harness/keys.clar");
deploy("chain-v1", "harness/chain-v1.clar", 1);
sim.setEpoch("3.4"); deploy("newest-5", "harness/newest-5.clar", 5);
sim.setEpoch("4.0"); deploy("newest-6", "harness/newest.clar", 6);
enterEpoch();
deploy("newest", "harness/newest.clar", 7);
trace.people = [id("keys"), id("newest"), id("newest-6"), dep, ...users];
const N = { secp256k1: 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n, prime256v1: 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n };
const bytes = (n) => Uint8Array.from({ length: n }, () => Math.floor(rand() * 256));
const hex = (b) => Buffer.from(b).toString("hex"), big = (b) => BigInt("0x" + hex(b)), b32 = (n) => Uint8Array.from(Buffer.from(n.toString(16).padStart(64, "0"), "hex"));
const cat = (...bs) => Uint8Array.from(bs.flatMap((b) => [...b]));
const sha = (b) => Uint8Array.from(crypto.createHash("sha256").update(b).digest());
const buff = (b) => Cl.buffer(Uint8Array.from(b));

function pair(curve) {
  const e = crypto.createECDH(curve), d = 1n + upTo(N[curve] - 2n);
  e.setPrivateKey(Buffer.from(b32(d)));
  return { curve, d, key: Uint8Array.from(e.getPublicKey(null, "compressed")) };
}
function inverse(a, n) {
  let [r0, r1, s0, s1] = [n, a % n, 0n, 1n];
  while (r1) { const q = r0 / r1; [r0, r1, s0, s1] = [r1, r0 - q * r1, s1, s0 - q * s1]; }
  return ((s0 % n) + n) % n;
}
/** ECDSA by hand, since Node only signs whole messages, and doesn't give the recovery id. */
function sign({ curve, d }, digest) {
  const n = N[curve], k = 1n + upTo(n - 2n), e = crypto.createECDH(curve);
  e.setPrivateKey(Buffer.from(b32(k)));
  const R = e.getPublicKey(), r = big(R.subarray(1, 33)) % n;
  let s = (inverse(k, n) * (big(digest) + r * d)) % n, odd = R[64] & 1;
  if (rand() < 0.75 && s > n / 2n) { s = n - s; odd ^= 1; } // the lower half, which Bitcoin wants
  return cat(b32(r), b32(s), [odd]);
}
/** Cut a value short or change a byte. */
function spoil(b) {
  if (rand() < 0.3) return b.slice(0, Math.floor(rand() * b.length));
  b = Uint8Array.from(b); b[Math.floor(rand() * b.length)] ^= 1 + Math.floor(rand() * 255);
  return b;
}
const oddKey = (key) => (rand() < 0.5 ? key : pick([cat([key[0] ^ 1], key.slice(1)), cat([pick([0, 4, 5, 6])], key.slice(1)), cat([5], key.slice(1)), key.slice(0, 32),
  cat([2], b32(5n)), cat([2], b32(2n ** 256n - 1n)), cat([3], b32(1n)), []]));
const oddSig = (sig, n) => (rand() < 0.5 ? sig : pick([spoil(sig), sig.slice(0, 64), cat(b32(0n), sig.slice(32)), cat(sig.slice(0, 32), b32(0n), sig.slice(64)),
  cat(sig.slice(0, 32), b32(n)), cat(sig.slice(0, 64), [Math.floor(rand() * 6)]), cat(sig.slice(0, 32), b32(n - big(sig.slice(32, 64))), [sig[64] ^ 1]),
  cat(b32(5n), b32(7n), [2 + Math.floor(rand() * 2)]), []]));
const digest = () => (rand() < 0.8 ? bytes(32) : pick([b32(0n), b32(2n ** 256n - 1n)]));
const cut = (m) => (rand() < 0.05 ? m.slice(0, 31) : m);

function k1(fn) {
  const q = pair("secp256k1"), m = digest(), sig = oddSig(sign(q, m), N.secp256k1);
  call("keys", fn, [buff(cut(m)), buff(sig), ...(fn === "recover" ? [] : [buff(oddKey(q.key))])], pick(users));
}
function r1(c) {
  const q = pair("prime256v1"), m = digest(), again = rand() < (c === "keys" ? 0.9 : 0.1);
  const sig = oddSig(sign(q, again ? sha(m) : m), N.prime256v1).slice(0, 64);
  call(c, "verify-r1", [buff(cut(m)), buff(sig), buff(oddKey(q.key))], pick(users));
}
// points of small order, some of them written in two ways, and a small y that isn't on the curve
const SMALL = ["01" + "00".repeat(31), "00".repeat(32), "ec" + "ff".repeat(30) + "7f", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
  "ee" + "ff".repeat(30) + "7f", "01" + "00".repeat(30) + "80", "02" + "00".repeat(31)].map((h) => Uint8Array.from(Buffer.from(h, "hex")));
const L = 2n ** 252n + 27742317777372353535851937790883648493n, little = (n) => b32(n).reverse();
function ed(c) {
  const der = Buffer.concat([Buffer.from("302e020100300506032b657004220420", "hex"), Buffer.from(bytes(32))]);
  const key = crypto.createPrivateKey({ key: der, format: "der", type: "pkcs8" });
  let pub = Uint8Array.from(crypto.createPublicKey(key).export({ format: "der", type: "spki" }).subarray(-32));
  const m = bytes(Math.floor(rand() * 200)), r = rand(), small = pick(SMALL);
  let sig = Uint8Array.from(crypto.sign(null, m, key));
  if (r < 0.1) sig = cat(sig.slice(0, 32), little(big(sig.slice(32).reverse()) + L)); // the same, but not reduced
  else if (r < 0.2) { pub = small; sig = cat(rand() < 0.5 ? small : sig.slice(0, 32), little(0n)); }
  else if (r < 0.3) sig = cat(small, sig.slice(32));
  else if (r < 0.35) sig = sig.slice(0, 63);
  else if (r < 0.4) pub = pub.slice(0, 31);
  else if (r < 0.5) sig = spoil(sig);
  else if (r < 0.6) pub = spoil(pub);
  call(c, "verify-ed", [buff(m), buff(sig), buff(pub)], pick(users));
}
function merkle(c) {
  const n = 1 + Math.floor(rand() * 9), leaves = Array.from({ length: n }, () => bytes(32));
  let i = Math.floor(rand() * n), at = i, row = leaves, sibs = [];
  while (row.length > 1) {
    if (row.length % 2) row = [...row, row.at(-1)];
    sibs.push(row[at ^ 1]); at >>= 1;
    row = row.flatMap((x, j) => (j % 2 ? [] : [sha(sha(cat(x, row[j + 1])))]));
  }
  let count = n, leaf = leaves[i], root = row[0];
  if (rand() < 0.6) pick([() => { count += 1; }, () => { count = 0; }, () => { i += 1; }, () => { sibs = sibs.slice(1); }, () => { sibs = [...sibs, bytes(32)]; }, () => { leaf = spoil(leaf); },
    () => { root = spoil(root); }, () => { sibs = sibs.map(spoil); }, () => { sibs = sibs.map(() => leaf); }, () => { i += 2 ** Math.floor(rand() * 5); }, () => { count *= 2; }, () => { count = MAX; }])();
  call(c, "merkle", [buff(leaf), buff(root), u(i), u(count), Cl.list(sibs.map(buff))], pick(users));
}
const size = (n) => (n < 0xfd && rand() > 0.02 ? [n] : [0xfd, n & 255, n >> 8]);
const list = (n, f) => cat(size(n), ...Array.from({ length: n }, f)), script = (n) => cat(size(n), bytes(n));
function tx(c) {
  const ins = Math.floor(rand() * 4), outs = Math.floor(rand() * 4), witnesses = rand() < 0.5;
  let t = cat(bytes(4), witnesses ? [0, rand() < 0.05 ? 2 : 1] : [], list(ins, () => cat(bytes(36), script(Math.floor(rand() * 30)), bytes(4))),
    list(outs, () => cat(bytes(8), script(rand() < 0.1 ? pick([1023, 1024, 1025]) : Math.floor(rand() * 40)))),
    witnesses ? cat(...Array.from({ length: ins }, () => list(Math.floor(rand() * 3), () => script(Math.floor(rand() * 80))))) : [], bytes(4));
  if (rand() < 0.2) t = pick([() => spoil(t), () => cat(t, [0]), () => cat(bytes(4), [0, 0], bytes(4))])();
  call(c, "tx-output", [buff(t.slice(0, 4000)), u(pick([0, 0, 0, 1, 1, 2, 3, 2n ** 64n - 1n, 2n ** 64n, MAX]))], pick(users));
}
const newest = () => pick(["newest", "newest-6"]);
const calls = [
  () => k1("recover"), () => call("keys", "recover-first", [buff(digest().slice(0, pick([31, 32]))), pick([Cl.none(), Cl.some(buff(bytes(65)))])], pick(users)), () => k1("verify"), () => k1("verify-twice"), () => r1("keys"), () => r1("newest-5"), () => r1(newest()),
  () => ed(newest()), () => ed(newest()), () => merkle(newest()), () => merkle(newest()), () => tx(newest()), () => tx(newest()),
  () => call(newest(), "decompress", [buff(oddKey(pair("secp256k1").key))], pick(users)),
  () => call(pick(["keys", "chain-v1"]), "owner-of-key", [buff(oddKey(pair("secp256k1").key))], pick(users)),
  () => call(newest(), "three", [buff(bytes(2)), buff(bytes(3)), buff([])], pick(users)),
  () => call(newest(), "limits", [u(upTo(3n)), u(upTo(5n))], pick(users)),
];
for (let i = 0; i < Number(steps); i++) (i < calls.length ? calls[i] : pick(calls))();
save(out);
