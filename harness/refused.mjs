// What the VM does with contracts that Lean must refuse to load. Each accepted one would run differently in the model.
// usage: node harness/refused.mjs <out.json>
import { Cl } from "@stacks/transactions";
import fs from "fs";
import { start } from "./sim.mjs";

const { sim } = await start();
sim.setEpoch("3.3");
const dep = sim.deployer;
sim.deployContract("a-poker", "(define-public (poke) (if true (ok u1) (err u0)))", { clarityVersion: 4 }, dep);
const POKER = "(define-trait t1 ((poke () (response uint uint)))) (define-trait t2 ((poke () (response uint uint))))";
const poker = Cl.principal(`${dep}.a-poker`);

const MORE = "(if false { a: u1 } { a: u1, b: u2 })"; // the VM's type for this has only `a`
// why the VM differs, the source, the arguments of `f`, what the VM answers, and part of Lean's reason if it isn't the first kind
const CASES = [
  ["the same with a value that Lean can't follow", "(define-public (f) (ok (is-eq (list { a: u1 } { a: u1 }) (append (if false (list (unwrap-panic (from-consensus-buff? { a: uint } 0x00))) (list { a: u1 })) { a: u1, b: u2 }))))", [], "(ok true)"],
  ["a field of a constant that is none", "(define-constant N (if true none (some { x: { a: u1, b: u2 } }))) (define-public (f) (ok (append (list { a: u1 }) (default-to { a: u1, b: u2 } (get x N)))))", [], "(ok (list { a: u1 } { a: u1 }))"],
  ["inside the owner of restrict-assets?", `(define-map m { a: uint } bool) (define-public (f) (ok (restrict-assets? (begin (map-set m ${MORE} true) tx-sender) () true)))`, [], "abort"],
  ["a list made by map, in an allowance", `(define-non-fungible-token tok { a: uint }) (define-private (mk (i uint)) (if (is-eq i u0) { a: i } { a: i, b: u2 }))
    (define-public (f) (let ((me tx-sender)) (try! (nft-mint? tok { a: u1 } current-contract))
      (as-contract? ((with-nft current-contract "tok" (map mk (list u0 u1)))) (try! (nft-transfer? tok { a: u1 } current-contract me)))))`, [], "(ok true)"],
  ["a token's identifier from a constant", `(define-constant C ${MORE}) (define-non-fungible-token tok { a: uint }) (define-public (f) (nft-mint? tok C tx-sender))`, [], "abort"],
  ["the identifier of a token", `(define-non-fungible-token tok { a: uint }) (define-public (f) (nft-mint? tok ${MORE} tx-sender))`, [], "abort"],
  ["an item put into a list", `(define-public (f) (ok (replace-at? (list { a: u1 }) u0 ${MORE})))`, [], "abort"],
  ["an argument", `(define-private (g (x { a: uint })) x) (define-public (f) (ok (g ${MORE})))`, [], "abort"],
  ["a map's key", `(define-map m { a: uint } uint) (define-public (f) (ok (map-set m ${MORE} u1)))`, [], "abort"],
  ["a map's value", `(define-map m uint { a: uint }) (define-public (f) (ok (map-set m u1 ${MORE})))`, [], "abort"],
  ["looking up a map's key", `(define-map m { a: uint } uint) (map-set m { a: u1 } u7) (define-public (f) (ok (map-get? m ${MORE})))`, [], "abort"],
  ["deleting a map's key", `(define-map m { a: uint } uint) (map-set m { a: u1 } u7) (define-public (f) (ok (map-delete m ${MORE})))`, [], "abort"],
  ["a list keeps only the fields that all its items have", "(define-public (f) (ok (append (list { a: u1 }) { a: u1, b: u2 })))", [], "(ok (list { a: u1 } { a: u1 }))"],
  ["the same inside a constant", "(define-constant F (is-eq (append (list { a: u1 }) { a: u1, b: u2 }) (list { a: u1 } { a: u1 }))) (define-public (f) (ok F))", [], "(ok true)"],
  ["a variable refuses an extra field", "(define-data-var v { a: uint } { a: u0 }) (define-public (f) (ok (var-set v (if false { a: u1 } { a: u1, b: u2 }))))", [], "abort"],
  ["traits with different names make different values", `${POKER} (define-public (f (a <t1>) (b <t2>)) (ok (is-eq a b)))`, [poker, poker], "(ok false)", "contract-of"],
  ["a constant hides a parameter that is a trait", `${POKER} (define-public (f (x <t1>)) (contract-call? x poke)) (define-constant x .a-poker)`, [poker], "(ok u1)", "is taken"],
  ["let can't take a function's name", "(define-public (f) (let ((g u5)) (ok g))) (define-private (g) u1)", [], "rejected", "is taken"],
  ["an extra argument that never runs", "(define-data-var n uint u0) (define-public (f) (ok (var-set n u1 (asserts! false (ok true)))))", [], "abort", "expected 2 arguments"],
  ["an allowance for a token that can't exist", "(define-public (f) (as-contract? ((with-ft current-contract \"bad name\" u1)) true))", [], "abort", "token's name"],
  ["map over several lists stopped early in old epochs", "(define-data-var n uint (len (map + (if true (list) (list u1)) (list u9)))) (define-public (f) (ok (var-get n)))", [], "(ok u1)", "at deployment"],
  ["a long contract name could be read in old epochs", `(define-constant P (is-some (from-consensus-buff? principal 0x06${"16".padEnd(42, "0")}${(100).toString(16)}${"61".repeat(100)}))) (define-public (f) (ok P))`, [], "(ok true)", "at deployment"],
];
const trace = { mode: "refused", cases: [] };
CASES.forEach(([why, src, args, want, says = "different fields"], i) => {
  const name = `refused-${i}`;
  try { sim.deployContract(name, src, { clarityVersion: 4 }, dep); } catch (e) {
    if (want !== "rejected") throw new Error(`${why}: ${e?.message ?? e}`);
    trace.cases.push({ why, says, src, version: 4, id: `${dep}.${name}`, vm: want });
    return;
  }
  trace.cases.push({ why, says, src, version: 4, id: `${dep}.${name}`, args, want });
});
sim.setEpoch("4.1");
for (const c of trace.cases.filter((c) => c.vm === undefined)) {
  let vm;
  try { vm = Cl.prettyPrint(sim.callPublicFn(c.id, "f", c.args, dep).result); } catch (e) { vm = "abort"; c.error = String(e?.message ?? e).slice(0, 200); }
  c.vm = vm.replace(/\s+/g, " ");
  delete c.args;
  if (process.env.SHOW) console.log(c.why, "|", c.vm, "|", c.error);
  else if (c.vm !== c.want) throw new Error(`${c.why}: expected ${c.want}, the VM gave ${c.vm} ${c.error ?? ""}`);
}
fs.writeFileSync(process.argv[2], JSON.stringify(trace));
