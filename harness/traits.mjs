// Calls through traits: every type a trait can name against every type a contract can have there, as a parameter and as a result.
// usage: node harness/traits.mjs <seed> <steps> <out.json>   (one step is one pass over the results)
import fs from "fs";
import path from "path";
import { Cl } from "@stacks/transactions";
import { record, u, p } from "./vm.mjs";

const [seed, steps, out] = process.argv.slice(2);
const { id, dep, users, trace, pick, deploy, call, enterEpoch, save } = await record("traits", seed);
const dir = out.replace(/\.json$/, "");
fs.rmSync(dir, { recursive: true, force: true });
fs.mkdirSync(dir, { recursive: true });
const make = (name, source, version = 4) => { const file = path.join(dir, `${name}.clar`); fs.writeFileSync(file, source); deploy(name, file, version); };

// a type, and values of it. `<q>` and `<same>` are traits, which only a parameter can name here.
const TYPES = [["uint", "u1", "u0"], ["int", "1", "-1"], ["bool", "true", "false"], ["principal", "tx-sender", "current-contract"],
  ["(buff 4)", "0x", "0x01020304"], ["(buff 8)", "0x01", "0x0102030405"], ["(string-ascii 4)", '""', '"abcd"'], ["(string-ascii 8)", '"a"', '"abcde"'],
  ["(string-utf8 4)", 'u""', 'u"ab\\u{e9}\\u{1F600}"'], ["(string-utf8 8)", 'u"a"', 'u"abcd\\u{e9}"'],
  ["(optional uint)", "none", "(some u1)"], ["(optional (buff 4))", "none", "(some 0x01020304)"], ["(optional (buff 8))", "(some 0x)", "(some 0x0102030405)"],
  ["(response uint bool)", "(ok u1)", "(err true)"], ["(response (buff 4) uint)", "(ok 0x0102)", "(err u1)"], ["(response (buff 8) uint)", "(ok 0x0102030405)", "(err u2)"],
  ["(list 2 uint)", "(list)", "(list u1 u2)"], ["(list 3 uint)", "(list u1)", "(list u1 u2 u3)"], ["(list 2 (buff 8))", "(list 0x 0x0102030405)", "(list 0x01)"],
  ["(list 2 (buff 4))", "(list 0x01020304)", "(list 0x 0x01)"], ["(list 2 (optional uint))", "(list none none)", "(list none (some u1))"], ["(list 2 (list 2 uint))", "(list (list) (list u1))", "(list (list))"],
  ["{ a: uint }", "{ a: u1 }", "{ a: u2 }"], ["{ a: (buff 4) }", "{ a: 0x }", "{ a: 0x01020304 }"], ["{ a: (buff 8) }", "{ a: 0x01 }", "{ a: 0x0102030405 }"],
  ["{ a: uint, b: uint }", "{ a: u1, b: u2 }", "{ b: u1, a: u2 }"], ["{ b: uint }", "{ b: u1 }", "{ b: u2 }"], ["{ a: (optional uint) }", "{ a: none }", "{ a: (some u1) }"],
  ["<q>"], ["<same>"], ["(optional <q>)"], ["(list 2 <q>)"]];
const values = TYPES.filter((t) => t.length > 1);
const given = (t, i) => TYPES[i][1] ?? { "<q>": ".pal", "<same>": ".pal", "(optional <q>)": "(some .pal)", "(list 2 <q>)": "(list .pal)" }[t];

make("pal", "(define-public (hi) (ok u1))");
make("kinds", "(define-trait q ((hi () (response uint uint))))\n(define-trait same ((hi () (response uint uint))))");
const uses = "(use-trait q .kinds.q)\n(use-trait same .kinds.same)\n";
make("taker", uses + TYPES.map(([t], i) => `(define-trait t${i} ((go (${t}) (response uint uint))))
(define-public (take${i} (x <t${i}>)) (contract-call? x go ${given(t, i)}))`).join("\n"));
make("asker", values.map(([t], i) => `(define-trait t${i} ((back (uint) (response ${t} uint))))
(define-public (ask${i} (x <t${i}>) (n uint)) (let ((r (contract-call? x back n))) (if (is-ok r) (ok u1) (err u9))))`).join("\n"));
TYPES.forEach(([t, a, b], i) => make(`c${i}`, `${uses}(define-data-var calls uint u0)
(define-public (go (x ${t})) (begin (var-set calls (+ (var-get calls) u1)) (ok (var-get calls))))
${a ? `(define-public (back (n uint)) (begin (var-set calls (+ (var-get calls) u1)) (if (is-eq n u0) (ok ${a}) (if (is-eq n u1) (ok ${b}) (err n)))))` : ""}`));

// what else a contract can lack
deploy("traits-other", "harness/traits-other.clar");
deploy("traits", "harness/traits.clar");
const pay = (answer) => `(define-public (pay (a uint)) (begin (try! (stx-transfer? a tx-sender .pal)) ${answer}))`, go = "(define-public (go (a uint)) (if (> a u3) (err a) (ok a)))";
const WAYS = {
  good: `${go} ${pay("(ok true)")}`, declared: `(impl-trait .traits.t) (impl-trait .traits-other.t) ${go} ${pay("(ok true)")}`, "half-declared": `(impl-trait .traits-other.t) ${go}`,
  "no-go": pay("(ok true)"), "private-go": "(define-private (go (a uint)) (ok a)) (define-public (f) (go u1))", "read-go": "(define-read-only (go (a uint)) (ok a))",
  "more-go": "(define-public (go (a uint) (b uint)) (ok a))", "less-go": "(define-public (go) (ok u1))", "other-pay": `${go} ${pay("(ok u1)")}`, "err-pay": `${go} (define-public (pay (a uint)) (if (is-ok (stx-transfer? a tx-sender .pal)) (if (is-eq a u1) (err false) (ok true)) (err true)))`,
  echo: "(use-trait t .traits.t) (define-public (back (x <t>)) (ok x))", "err-echo": "(use-trait t .traits.t) (define-public (back (x <t>)) (if true (err u3) (ok x)))",
  "no-echo": "(use-trait t .traits.t) (define-public (back (x <t>)) (ok tx-sender))",
};
for (const [name, source] of Object.entries(WAYS)) make(name, source);
// a contract that is waiting for a call can be entered again, through another function
make("waiting", `(define-trait t ((ping () (response bool uint))))
(define-data-var v uint u0) (define-map m uint uint) (define-fungible-token gold)
(define-public (set (n uint)) (begin (map-set m u1 n) (try! (ft-mint? gold n current-contract)) (ok (var-set v n))))
(define-public (wait (x <t>)) (begin (var-set v u5) (map-set m u1 u6) (try! (contract-call? x ping)) (ok { v: (var-get v), m: (map-get? m u1), g: (ft-get-balance gold current-contract) })))
(define-public (wait-as (x <t>)) (begin (var-set v u5) (try! (as-contract? () (try! (contract-call? x ping)))) (ok { v: (var-get v), m: (map-get? m u1), g: (ft-get-balance gold current-contract) })))
(define-public (who-asks) (ok (is-eq tx-sender current-contract)))`);
make("enters", "(define-public (ping) (contract-call? .waiting set u9))");
make("asks", "(define-public (ping) (contract-call? .waiting who-asks))");
make("stays", "(define-public (ping) (ok true))");
enterEpoch();
trace.people = [id("traits"), id("pal"), dep, ...users];

const who = () => pick(users), one = (c) => p(id(c)), few = () => u(pick([0n, 1n, 2n, 5n, 9n]));
for (const w of users) call("traits", "fund", [u(500)], w);
if (Number(seed) === 1) for (const i of TYPES.keys()) for (const j of TYPES.keys()) call("taker", `take${i}`, [one(`c${j}`)], who());
const passed = [...Object.keys(WAYS), "traits"];
for (let k = 0; k < Number(steps); k++) {
  for (const i of values.keys()) for (const j of values.keys()) call("asker", `ask${i}`, [one(`c${j}`), u(pick([0n, 0n, 1n, 1n, 2n]))], who());
  for (const c of passed) {
    const x = one(c);
    for (const f of ["plain", "defined-elsewhere", "bound", "through"]) call("traits", f, [x], who());
    call("traits", "first", [Cl.list([x, one(pick(passed))])], who());
    call("traits", "each", [Cl.list([one("good"), x])], who());
    call("traits", "matched", [Cl.some(x)], who());
    call("traits", "field", [Cl.tuple({ t: x })], who());
    call("traits", "echoed", [x, one(pick(passed))], who());
    for (const limit of [0n, 5n]) call("traits", "moved", [x, u(limit)], who());
    call("traits", "asked", [x, u(pick([0n, 1n]))], who());
    for (let i = 0; i < 4; i++) call("traits", "limited", [x, few(), few()], who());
  }
}
for (const c of ["enters", "asks", "stays"]) for (const f of ["wait", "wait-as"]) call("waiting", f, [one(c)], who());
save(out);
