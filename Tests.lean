import Clarity
import Clarity.Allowances
import Examples.Settings
import Examples.Bank
import Examples.Mint
import Show

/-!
# What the loader refuses, and what the checks must not prove

Each contract below is one that the model would run differently from the VM, or that the VM doesn't accept. The recorded calls
in `harness/` can't cover these, because there is nothing to replay. `harness/refused.mjs` checks what the VM does with them.
-/
namespace Tests
open Clarity

def load (src : String) (version : Nat := 4) : Except String Contract := Parse.contract (.contract 5 "t") version src

/-- Refused, with a message that has `why` in it. -/
def refused (src why : String) (version : Nat := 4) : Bool := match load src version with
  | .error e => e.contains why
  | .ok _ => false

/-- What `f` returns when a user calls it on a chain with this contract alone. -/
def run (src : String) (args : List Value := []) (version : Nat := 4) : Option Value := do
  let c ← (load src version).toOption
  match deploy [c] 20 c { Parse.emptyState with height := 99, tenureHeight := 7 } with
  | .ok _ s => (transact [c] 20 (.standard 9) c.id "f" args s).result s |>.1
  | _ => none

/-! ## Not modelled -/

#guard refused "(define-fungible-token t 5)" "bad maximum supply"
#guard refused "(define-constant K burn-block-height)\n(define-fungible-token t K)" "line 2: t: a maximum supply that depends on the state"
-- a dropped field with a list of unlike items: the VM may refuse all of it, so the model has no answer
#guard run "(define-public (f) (ok (from-consensus-buff? {a: bool} 0x0c0000000201610301620b0000000203030b0000000203)))" = some (.ok .none)
#guard run "(define-public (f) (ok (from-consensus-buff? {a: bool} 0x0c0000000201610301620b000000020303)))" = some (.ok (.some (.tuple [("a", .bool true)])))
#guard run "(define-public (f) (ok (from-consensus-buff? {a: bool} 0x0c0000000201610301620b000000020309)))" = none
-- constants that depend on the state are set at deployment
#guard run "(define-data-var v uint u5) (define-constant C (+ (var-get v) (g))) (define-private (g) u2) (define-constant D (+ C u1)) (define-public (f) (begin (var-set v u9) (ok D)))" = some (.ok (.uint 8))
#guard refused "(define-constant C (at-block 0x00 u1))" "at deployment"
#guard refused "(define-constant C (begin (var-get v) (list {a: u1} {a: u1, b: u2}))) (define-data-var v uint u5)" "different fields"
#guard refused "(define-constant A B) (define-constant B A)" "not defined"
#guard refused "(define-public (f) (ok u1))" "isn't modelled" 8
-- names of later versions
#guard refused "(define-public (f) (ok (ed25519-verify 0x 0x 0x)))" "not in Clarity" 5
#guard refused "(define-public (f) (ok (get-block-info? time u1)))" "not in Clarity" 3
#guard refused "(define-public (f) (ok (get-block-info? block-reward u1)))" "unknown property" 1

/-! ## Where an error is -/

#guard refused "(define-public (f) (ok u1))\n\n;; a comment\n(define-public (g)\n  (ok (foo u1)))" "line 4: g: "
#guard refused "(define-public (f) (ok u1))\n(define-public (g)" "line 2: unclosed list"
#guard refused "\n(define-public (f) (ok (append (list {a: u1}) {a: u1, b: u2})))" "line 2: f: "

/-! ## Tuples with different fields, some of which the VM drops -/

#guard refused "(define-public (f) (ok (append (list {a: u1}) {a: u1, b: u2})))" "different fields"
#guard refused "(define-constant F (is-eq (append (list {a: u1}) {a: u1, b: u2}) (list {a: u1} {a: u1})))" "different fields"
#guard refused "(define-data-var v {a: uint} {a: u0}) (define-public (f) (ok (var-set v (if false {a: u1} {a: u1, b: u2}))))" "different fields"
#guard refused "(define-private (g (x uint) (acc {a: uint})) {a: x, b: x}) (define-public (f) (ok (fold g (list u1) {a: u0})))" "different fields"
-- reading a field that both have is fine
#guard run "(define-public (f) (ok (get a (if true {a: u1, b: u2} {a: u3}))))" = some (.ok (.uint 1))
#guard run "(define-map m uint {a: uint, b: uint}) (define-public (f) (ok (get a (default-to {a: u1} (map-get? m u1)))))" = some (.ok (.uint 1))
#guard run "(define-private (g) (if false {a: u1} {a: u1, b: u2})) (define-public (f) (ok (get a (g))))" = some (.ok (.uint 1))
#guard run "(define-public (f) (ok (get c (merge (if false {a: u1} {a: u1, b: u2}) {c: u3}))))" = some (.ok (.uint 3))
-- and so is a function's result, unless it may be called through a trait
#guard run "(define-private (g (x uint)) (if (is-eq x u1) {a: x, b: x} {b: x})) (define-public (f) (ok (g u1)))" = some (.ok (.tuple [("a", .uint 1), ("b", .uint 1)]))
#guard run "(define-private (g (x uint)) (begin (unwrap! (some u1) {a: x}) {b: x})) (define-public (f) (ok (g u1)))" = some (.ok (.tuple [("b", .uint 1)]))
#guard run "(define-map m uint {a: uint}) (define-public (f) (ok (default-to {a: u1, b: u2} (map-get? m u1))))" = some (.ok (.tuple [("a", .uint 1), ("b", .uint 2)]))
#guard refused "(define-trait tr ((f () (response {a: uint} uint)))) (define-public (f) (ok (if false {a: u1} {a: u1, b: u2})))" "different fields"
#guard refused "(define-private (g (x uint)) (if (is-eq x u1) {a: x, b: x} {b: x})) (define-public (f) (ok (list (g u1) (g u2))))" "different fields"
#guard refused "(define-public (f) (ok (merge {c: u3} (if false {a: u1} {a: u1, b: u2}))))" "different fields"
#guard refused "(define-data-var v {a: uint} (if false {a: u1} {a: u1, b: u2}))" "different fields"
-- the order of fields doesn't matter
#guard run "(define-public (f) (ok (list {a: u1, b: u2} {b: u4, a: u3})))" =
  some (.ok (.list [.tuple [("a", .uint 1), ("b", .uint 2)], .tuple [("a", .uint 3), ("b", .uint 4)]]))

/-! ## Traits -/

#guard refused "(define-trait a ((p () (response uint uint)))) (define-trait b ((p () (response uint uint))))
  (define-public (f (x <a>) (y <b>)) (ok (is-eq x y)))" "contract-of"
#guard refused "(define-trait a ((p () (response uint uint)))) (define-public (f (x <a>)) (ok (index-of? (list x) x)))" "contract-of"
#guard refused "(define-trait a ((p () (response uint uint)))) (define-public (f (x <a>)) (contract-call? x p)) (define-constant x .y)" "is taken"
#guard (load "(define-trait a ((p () (response uint uint)))) (define-public (f (x <a>)) (ok (is-eq (contract-of x) .y)))").toOption.isSome

def T := "(define-trait t ((g () (response uint uint)))) (define-public (f (x <t>)) (contract-call? x g)) (define-public (g) (f .other))"
#guard (load T).toOption.isSome
/-- Load two contracts, the first with its name, and check both in their world. -/
def pair (a b : String) (name : String) : Except String Unit := do
  let a ← Parse.contract (.contract 5 name) 4 a
  let b ← load b
  a.check [a, b]; b.check [a, b]
-- a function of the same name in a contract without the trait doesn't matter
#guard (pair "(define-public (go (p {to: principal})) (ok true))"
  "(define-trait tr ((go ({amount: uint}) (response bool uint)))) (define-public (run (t <tr>)) (contract-call? t go {amount: u1}))" "other").toOption.isSome
-- the trait's own types count
#guard match (pair "(define-trait tr ((go ({a: uint}) (response bool uint))))"
  "(use-trait tr .def.tr) (define-public (run (t <tr>)) (contract-call? t go (if false {a: u1} {a: u1, b: u2})))" "def") with
  | .error e => e.contains "different fields" | .ok _ => false
#guard refused "(define-trait tr ((go () (response {a: uint} uint)))) (define-public (run (t <tr>)) (ok (append (list (try! (contract-call? t go))) {a: u1, b: u2})))" "different fields"
-- `<q>` in what another contract returns is that contract's trait, not one of the same name here
def returned := do
  let m ← Parse.contract (.contract 5 "m") 4 "(define-trait q ((g () (response uint uint)))) (define-public (f (x <q>)) (ok x))"
  let c ← load "(define-trait q ((g () (response bool uint))))"
  (← (Check.expr [m, c] c [("x", .trait (some (c.id, "q")))] (.callContract m.id "f" [.var "x"])).run {}).1 |> pure
#guard match returned with | .ok t => t == .resp (.trait (some (.contract 5 "m", "q"))) .never | .error _ => false
-- a cycle through a trait that is defined elsewhere
-- a contract can't call itself through a trait, so its own functions don't matter here
#guard run "(use-trait t .def.t) (define-public (f (x <t>)) (contract-call? x g)) (define-public (g) (f .other))" [.principal (.contract 5 "t")] = none
#guard (load "(use-trait t .def.t) (define-public (g (id uint) (to principal)) (ok true)) (define-public (f (x <t>)) (contract-call? x g tx-sender u1))").isOk

-- whether a contract fits a trait: `.def.t` has it, and `f` calls the contract it is given
def through (callee : String) (withDef : Bool := true) : Option Value := do
  let d ← (Parse.contract (.contract 5 "def") 4 "(define-trait t ((g ((buff 4)) (response (list 2 (buff 4)) uint))))").toOption
  let a ← (Parse.contract (.contract 5 "a") 4 callee).toOption
  let c ← (load "(use-trait t .def.t) (define-public (f (x <t>)) (begin (try! (contract-call? x g 0x01)) (ok u1)))").toOption
  (transact ([c, a] ++ if withDef then [d] else []) 20 (.standard 9) c.id "f" [.principal a.id] Parse.emptyState).result Parse.emptyState |>.1
#guard through "(define-public (g (b (buff 9))) (ok (list b)))" = some (.ok (.uint 1))
#guard through "(define-public (g (b (buff 9))) (ok (list b)))" false = none
#guard through "(define-public (g (b (buff 3))) (ok (list b)))" = none
#guard through "(define-public (g (b (buff 9))) (ok (list b b b)))" = none
#guard through "(define-public (g (b (buff 9))) (ok (list 0x0102030405)))" = none
#guard through "(define-public (g (b (buff 9))) (ok b))" = none
#guard through "(define-private (g (b (buff 9))) (ok (list b)))" = none
-- `impl-trait` was checked when the contract was deployed, so nothing is checked again
#guard through "(impl-trait .def.t) (define-public (g (b (buff 4))) (ok (list b)))" false = some (.ok (.uint 1))
-- functions of the same name in two contracts keep their traits apart
#guard (pair "(define-trait u ((g () (response uint uint)))) (define-private (go (x <u>)) (contract-call? x g)) (define-public (h (x <u>)) (go x))"
  "(define-trait t ((g () (response uint uint)))) (use-trait u .m.u) (define-private (go (x <t>)) (contract-call? x g)) (define-public (f (x <t>) (y <u>)) (begin (try! (contract-call? .m h y)) (go x)))" "m").isOk

check_axioms Clarity.callN_keeps
check_axioms Clarity.Balanced.transact
check_axioms Clarity.Balanced.deploy

/-! ## Names -/

#guard run "(define-public (f) (let ((true false)) (ok true)))" = none
#guard run "(define-public (f) (ok (let ((tx-sender u1)) tx-sender)))" = none
#guard run "(define-public (f) (ok (let ((sha256 u1)) sha256)))" = none
-- the VM aborts only if it takes that branch
#guard run "(define-public (f (v (optional uint))) (ok (match v tx-sender (some tx-sender) none)))" [.some (.uint 1)] = none
#guard run "(define-public (f (v (optional uint))) (ok (match v tx-sender (some tx-sender) none)))" [.none] = some (.ok .none)
#guard refused "(define-public (f (x uint) (x uint)) (ok x))" "is taken"
#guard refused "(define-public (f (x uint)) (let ((x u2)) (ok x)))" "is taken"
#guard refused "(define-public (f) (let ((g u5)) (ok g))) (define-private (g) u1)" "is taken"
#guard refused "(define-constant X u1) (define-constant X u2)" "defined twice"
#guard refused "(define-private (len (x uint)) x)" "reserved"
#guard refused "(define-constant block-height u7)" "reserved" 3
#guard refused "(define-data-var n uint u0) (define-public (f) (ok (var-set n u1 (asserts! false (ok true)))))" "expected 2 arguments"
#guard refused "(define-public (f) (ok (var-set n u1)))" "not defined"
#guard refused "(define-public (f) (as-contract? ((with-ft current-contract \"bad name\" u1)) true))" "can't be a token's name"
#guard refused "(define-public (f) (as-contract? ((with-ft current-contract \"\" u1)) true))" "can't be a token's name"
-- one that isn't written out is looked at when it is used
#guard run "(define-public (f (n (string-ascii 9))) (as-contract? ((with-ft current-contract n u1)) true))" [.ascii "a-b"] = some (.ok (.bool true))
#guard run "(define-public (f (n (string-ascii 9))) (as-contract? ((with-ft current-contract n u1)) true))" [.ascii "a b"] = none
#guard refused "(define-constant N \"a b\") (define-public (f) (as-contract? ((with-ft current-contract N u1)) true))" "can't be a token's name"

-- a name that came with a later version is the contract's own
#guard run "(define-constant stacks-block-height u7) (define-public (f) (ok stacks-block-height))" [] 2 = some (.ok (.uint 7))
#guard run "(define-constant current-contract u7) (define-public (f) (ok current-contract))" [] 3 = some (.ok (.uint 7))
#guard run "(define-constant chain-id u7) (define-public (f) (ok chain-id))" [] 1 = some (.ok (.uint 7))
#guard run "(define-private (slice? (x uint)) (+ x u1)) (define-public (f) (ok (slice? u1)))" [] 1 = some (.ok (.uint 2))
#guard run "(define-public (f) (ok stacks-block-height))" [] 3 = some (.ok (.uint 99))
#guard refused "(define-public (f) (ok stacks-block-height))" "unknown name" 2
#guard refused "(define-public (f) (ok (as-contract tx-sender)))" "not in Clarity 4"
#guard refused "(define-public (f) (ok (slice? \"abc\" u0 u1)))" "not in Clarity 1" 1

/-! ## Deployment -/

#guard refused "(define-data-var n uint (len (map + (list) (list u9))))" "at deployment, map over"
#guard refused "(define-private (g) (len (map + (list u1) (list u9)))) (define-data-var n uint (g))" "at deployment, map over"
#guard refused "(define-data-var n uint (at-block 0x00 u1))" "at deployment"
#guard refused "(define-constant P (from-consensus-buff? (list 2 principal) 0x00))" "at deployment"
#guard (load "(define-constant P (from-consensus-buff? (list 2 bool) 0x00))").isOk
#guard refused "(define-constant L (map + (list u1) (list u9)))" "at deployment, map over"
/-- The VM sets `y` before the call to `var-set`, since `peek` refers to it. -/
def order := "(define-data-var x uint u0) (define-read-only (peek) (var-get y)) (var-set x u2) (define-data-var y uint (var-get x))
  (define-public (f) (ok (peek)))"
#guard run order = some (.ok (.uint 0))

/-! ## Other values -/

#guard run "(define-public (f) (ok u\"\\u{1f600}\"))" = some (.ok (.utf8 "😀"))
#guard run "(define-public (f) (ok (tuple (map u1))))" = some (.ok (.tuple [("map", .uint 1)]))
#guard refused "(define-public (f) (ok \"\\u{41}\"))" "string escape"
#guard Parse.contractId "SP1000000000000000000002Q6VF78QQQQQQQQQQQQ.x" |>.toOption |>.isNone
def stuck (src : String) : Bool := match load src with
  | .ok c => match transact [c] 20 (.standard 9) c.id "f" [] Parse.emptyState with | .stuck _ => true | _ => false
  | .error _ => false
-- only the list's declared type says if the item fits
#guard stuck "(define-public (f) (ok (replace-at? (list 0x01) u0 0x0203)))"
#guard stuck "(define-private (never (b (buff 1))) false) (define-public (f) (ok (replace-at? (filter never (list 0x01)) u0 0x0203)))"
#guard run "(define-private (never (n uint)) false) (define-public (f) (ok (replace-at? (filter never (list u1)) u0 u7)))" = some (.ok .none)
#guard run "(define-public (f) (ok (replace-at? (list u1) u0 u7)))" = some (.ok (.some (.list [.uint 7])))
#guard (load "(define-public (f) (ok stx-liquid-supply))").toOption.isSome
/-- A long exponent ends at once. -/
def pow := "(define-public (f (a uint) (b uint)) (ok (pow a b)))"
#guard run pow [.uint 2, .uint 4000000000] = none
#guard run pow [.uint 2, .uint 127] = some (.ok (.uint (2 ^ 127)))

/-! ## What the source checks must not accept

`run` calls a contract that its caller chose. That contract can call back, so nothing follows about what `run` changes. -/

def caller := "(define-trait poker ((poke () (response uint uint)))) (define-data-var n uint u0)
  (define-public (bump) (begin (var-set n (+ (var-get n) u1)) (ok (var-get n))))
  (define-public (run (x <poker>)) (contract-call? x poke))
  (define-public (out) (contract-call? .outside poke))"
def with_ (f : World → Principal → Bool) : Bool := match load caller with
  | .ok c => f [c] c.id
  | .error _ => false
#guard with_ fun w p => !changesOnly w p "run" []
#guard with_ fun w p => changesOnly w p "run" [] (closedWorld := true)
#guard with_ fun w p => !changesOnly w p "out" [] (closedWorld := true)
#guard with_ fun w p => !staysWithin w p "out" { cells := [], trusted := [(.contract 5 "outside", "poke")] }
#guard with_ fun w p => !changesOnly w p "bump" [] && changesOnly w p "bump" [.var p "n"]
-- next to contracts that aren't known, each function that is called outside has to be in the list
#guard with_ fun w p => changesHere w ["poke"] p "run" [] && !changesHere w [] p "run" [] && !changesHere w ["poked"] p "run" []
#guard with_ fun w p => changesHere w ["poke"] p "out" [] && !changesHere w [] p "out" []
#guard with_ fun w p => !changesHere w ["poke", "bump"] p "bump" [] && changesHere w [] p "bump" [.var p "n"] && !changesHere w [] p "nothing" []

/-- A trait call that can lead back to the same function, and one that can lead to another of its own. -/
def looping := "(define-trait poker ((poke (<poker>) (response bool uint)))) (define-data-var n uint u0) (define-data-var m uint u0)
  (define-public (poke (x <poker>)) (begin (var-set n u1) (contract-call? x poke x)))
  (define-public (start (x <poker>)) (begin (var-set m u1) (contract-call? x poke x)))"
def withLoop (f : World → Principal → Bool) : Bool := match load looping with
  | .ok c => f [c] c.id
  | .error _ => false
#guard withLoop fun w p => changesHere w ["poke"] p "poke" [.var p "n"] && !changesHere w ["poke"] p "poke" [] && !changesHere w [] p "poke" [.var p "n"]
#guard withLoop fun w p => changesHere w ["poke"] p "start" [.var p "n", .var p "m"]
#guard withLoop fun w p => !changesHere w ["poke"] p "start" [.var p "m"] && !changesHere w ["poke"] p "start" [.var p "n"]

/-- What `LeavesAlone.of` checks, for the other contract `other` and the function `poke`. -/
def calm (other : String) : Bool := match load caller, Parse.contract (.contract 5 "u") 4 other with
  | .ok c, .ok o => leavesAlone [c] [o] ["poke"]
  | _, _ => false
#guard calm "(define-data-var k uint u0) (define-public (poke) (begin (var-set k u1) (ok u1)))"
#guard calm "(define-public (poke) (ok u1)) (define-public (other) (contract-call? .t bump))"
#guard !calm "(define-public (poke) (contract-call? .t bump))"
#guard !calm "(define-public (poke) (begin (try! (contract-call? .unknown poke)) (ok u1)))"

/-- Steps that can be left out before a check, `n` of them. -/
def skips (f : String) (n : Nat) (out : List String := ["poke"]) (keep : List String := []) (cells : Principal → List Cell := fun _ => []) : Bool :=
  match load "(define-trait poker ((poke () (response uint uint)))) (define-data-var n uint u0)
    (define-public (late (x <poker>) (who principal)) (let ((a (try! (contract-call? x poke))) (b (+ a u1))) (asserts! (is-eq who tx-sender) (err u1)) (ok b)))
    (define-public (writes (x <poker>)) (begin (var-set n u1) (try! (contract-call? x poke)) (ok u1)))
    (define-public (leaves (x <poker>)) (begin (asserts! (is-eq (var-get n) u0) (ok u5)) (try! (contract-call? x poke)) (ok u1)))" with
  | .ok c => (World.find [c] c.id f).any fun fd => fd.body.harmlessTo [c] out (cells c.id) c.id keep n
  | .error _ => false
#guard skips "late" 2 && skips "late" 2 (keep := ["who"]) && skips "late" 3
#guard !skips "late" 2 (keep := ["b"]) && !skips "late" 2 (out := []) && !skips "late" 4
#guard !skips "writes" 1 && skips "writes" 2 (cells := fun p => [.var p "n"]) && !skips "leaves" 1

def guarded := "(define-trait poker ((poke () (response uint uint)))) (define-read-only (is-owner (who principal)) (if (is-eq who .boss) (ok true) (err u1)))
  (define-public (early (x <poker>)) (begin (try! (contract-call? x poke)) (try! (is-owner contract-caller)) (ok u1)))
  (define-public (open) (ok true)) (define-public (yes) (begin (try! (is-owner contract-caller)) (ok true)))"
def withGuard (f : World → Principal → Bool) : Bool := match load guarded with
  | .ok c => f [c] c.id
  | .error _ => false
#guard withGuard fun w p => guardedBy w p "yes" (p, "is-owner") && !guardedBy w p "open" (p, "is-owner")
#guard withGuard fun w p => !guardedBy w p "early" (p, "is-owner") && guardedBy w p "early" (p, "is-owner") true

/-- Does `f` only work for the owner, or for one of `more`? The contract's owner is a variable, and `ADMIN` is fixed. -/
def only (who : Who) (f : String) (more : List Key := []) (version : Nat := 4) : Bool :=
  match load ("(define-data-var owner principal tx-sender) (define-data-var other principal tx-sender) (define-data-var n uint u0)
    (define-constant ADMIN .boss) (define-constant ERR (err u1)) (define-data-var admins (list 3 principal) (list tx-sender))
    (define-data-var config {fee: uint, boss: principal} {fee: u0, boss: tx-sender}) (define-map roles principal bool)
    (define-map ranks {who: principal, rank: uint} {active: bool}) (define-read-only (get-owner) (var-get owner))
    (define-private (is-owner) (is-eq tx-sender (var-get owner)))
    (define-private (check (p principal)) (ok (asserts! (is-eq p (var-get owner)) ERR)))
    (define-read-only (same (a principal) (b principal)) (is-eq a b)) (define-public (set) (ok (var-set n u1))) " ++ f) version with
  | .ok c => onlyFor [c] c.id "f" who { keys := .var c.id "owner" :: more }
  | .error _ => false
-- the usual ways to check
#guard only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (var-get owner)) ERR) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (begin (asserts! (is-eq (var-get owner) tx-sender) (err u5)) (ok (var-set n u1))))"
#guard only .caller "(define-public (f) (if (is-eq contract-caller (var-get owner)) (ok (var-set n u1)) (err u1)))"
#guard only .sender "(define-public (f) (begin (asserts! (is-owner) ERR) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (let ((who tx-sender)) (asserts! (is-eq who (var-get owner)) ERR) (ok (var-set n u1))))"
#guard only .caller "(define-public (f) (begin (try! (check contract-caller)) (ok (var-set n u1))))"
#guard only .caller "(define-public (f) (begin (unwrap! (check contract-caller) (err u7)) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (begin (asserts! (and (is-eq (var-get n) u0) (is-owner)) ERR) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (begin (asserts! (or (is-owner) (is-eq tx-sender ADMIN)) ERR) (ok (var-set n u1))))" [.address (.contract 5 "boss")]
#guard only .sender "(define-constant BOSS tx-sender) (define-public (f) (begin (asserts! (is-eq tx-sender BOSS) ERR) (ok (var-set n u1))))" [.address (.standard 5)]
-- an owner that is read before, by a function, or in a tuple
#guard only .sender "(define-public (f) (let ((o (var-get owner))) (asserts! (is-eq tx-sender o) ERR) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (get-owner)) ERR) (ok (var-set n u1))))"
#guard only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (get boss (var-get config))) ERR) (ok (var-set n u1))))" [.field (.contract 5 "t") "config" "boss"]
#guard only .sender "(define-public (f) (let ((c (var-get config))) (asserts! (is-eq tx-sender (get boss c)) ERR) (ok (var-set n u1))))" [.field (.contract 5 "t") "config" "boss"]
-- the contract itself, as in a DAO
#guard only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (as-contract tx-sender)) ERR) (ok (var-set n u1))))" [.address (.contract 5 "t")] 3
#guard only .either "(define-public (f) (begin (asserts! (or (is-eq tx-sender current-contract) (default-to false (map-get? roles contract-caller))) ERR) (ok (var-set n u1))))" [.address (.contract 5 "t"), .entry (.contract 5 "t") "roles"]
#guard !only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (as-contract tx-sender)) ERR) (ok (var-set n u1))))" [] 3
#guard !only .sender "(define-public (f) (begin (asserts! (as-contract (is-eq tx-sender (as-contract tx-sender))) ERR) (ok (var-set n u1))))" [.address (.contract 5 "t")] 3
-- lists and maps
def inList (f : String) : Bool := only .sender f [.listed (.contract 5 "t") "admins"]
def inMap (m f : String) : Bool := only .sender f [.entry (.contract 5 "t") m]
#guard inList "(define-public (f) (begin (asserts! (is-some (index-of (var-get admins) tx-sender)) ERR) (ok (var-set n u1))))"
#guard inList "(define-public (f) (let ((l (var-get admins))) (unwrap! (index-of? l tx-sender) ERR) (ok (var-set n u1))))"
#guard !inList "(define-public (f) (begin (asserts! (is-none (index-of (var-get admins) tx-sender)) ERR) (ok (var-set n u1))))"
#guard !inList "(define-public (f) (begin (asserts! (is-some (index-of (list tx-sender) tx-sender)) ERR) (ok (var-set n u1))))"
#guard !inList "(define-public (f) (begin (asserts! (is-some (index-of (var-get admins) (var-get other))) ERR) (ok (var-set n u1))))"
#guard inMap "roles" "(define-public (f) (begin (asserts! (default-to false (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard inMap "roles" "(define-public (f) (begin (unwrap-panic (map-get? roles tx-sender)) (ok (var-set n u1))))"
#guard inMap "ranks" "(define-public (f) (begin (asserts! (is-some (map-get? ranks {who: tx-sender, rank: u1})) ERR) (ok (var-set n u1))))"
#guard inMap "ranks" "(define-public (f) (begin (asserts! (get active (default-to {active: false} (map-get? ranks {who: tx-sender, rank: u1}))) ERR) (ok (var-set n u1))))"
#guard inMap "ranks" "(define-public (f) (begin (asserts! (default-to false (get active (map-get? ranks {who: tx-sender, rank: u1}))) ERR) (ok (var-set n u1))))"
#guard !inMap "roles" "(define-public (f) (begin (asserts! (default-to true (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard !inMap "roles" "(define-public (f) (begin (map-set roles tx-sender true) (unwrap! (map-get? roles tx-sender) ERR) (ok (var-set n u1))))"
#guard !inMap "ranks" "(define-public (f) (begin (asserts! (is-some (map-get? ranks {who: (var-get other), rank: u1})) ERR) (ok (var-set n u1))))"
#guard !inMap "ranks" "(define-public (f) (begin (asserts! (get active (default-to {active: true} (map-get? ranks {who: tx-sender, rank: u1}))) ERR) (ok (var-set n u1))))"
-- an entry that has to be `true`
def flagged (m f : String) : Bool := only .sender f [.flag (.contract 5 "t") m]
#guard flagged "roles" "(define-public (f) (begin (asserts! (default-to false (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard flagged "roles" "(define-public (f) (begin (asserts! (is-eq (map-get? roles tx-sender) (some true)) ERR) (ok (var-set n u1))))"
#guard flagged "roles" "(define-public (f) (begin (asserts! (is-eq (some true) (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard flagged "roles" "(define-read-only (has (p principal)) (default-to false (map-get? roles p))) (define-public (f) (begin (asserts! (or (is-owner) (has tx-sender)) ERR) (ok (var-set n u1))))"
#guard flagged "roles" "(define-public (f) (begin (asserts! (and (has) (is-eq (var-get n) u0)) ERR) (ok (var-set n u1)))) (define-private (has) (default-to false (map-get? roles tx-sender)))"
#guard flagged "pairs" "(define-map pairs {who: principal, n: uint} bool) (define-public (f) (begin (asserts! (default-to false (map-get? pairs {who: tx-sender, n: u1})) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (is-some (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (unwrap! (map-get? roles tx-sender) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (default-to true (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (not (default-to false (map-get? roles tx-sender))) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (is-eq (map-get? roles tx-sender) (some false)) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (is-eq (map-get? roles tx-sender) none) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (asserts! (default-to false (map-get? roles (var-get other))) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (begin (map-set roles tx-sender true) (asserts! (default-to false (map-get? roles tx-sender)) ERR) (ok (var-set n u1))))"
#guard !flagged "roles" "(define-public (f) (if (default-to false (map-get? roles tx-sender)) ERR (ok (var-set n u1))))"
-- an entry with a field that has to be `true`, read from the map at once, with a default, or by a function that returns the tuple
def active (f : String) (more : List Key := []) : Bool := only .sender f (.entryField (.contract 5 "t") "people" "active" :: more)
def people := "(define-map people {who: principal} {active: bool, old: bool, since: (optional uint)}) (define-read-only (get-person (p principal)) (default-to {active: false, old: true, since: none} (map-get? people {who: p}))) (define-read-only (is-active (p principal)) (get active (get-person p))) "
def must (c : String) : String := people ++ "(define-public (f) (begin (asserts! " ++ c ++ " ERR) (ok (var-set n u1))))"
#guard active (must "(get active (default-to {active: false, old: true, since: none} (map-get? people {who: tx-sender})))")
#guard active (must "(default-to false (get active (map-get? people {who: tx-sender})))")
#guard active (must "(get active (get-person tx-sender))") && active (must "(is-active tx-sender)") && active (must "(or (is-owner) (is-active tx-sender))")
#guard active (must "(get active (unwrap! (map-get? people {who: tx-sender}) ERR))") && active (must "(get active (unwrap-panic (map-get? people {who: tx-sender})))")
#guard !active (must "(get old (unwrap! (map-get? people {who: tx-sender}) ERR))") && !active (must "(get active (unwrap! (map-get? people {who: (var-get other)}) ERR))")
#guard !active (must "(get active (unwrap! (map-get? people {who: tx-sender}) (ok true)))")
-- another field, another address, a default that lets everyone in, or the opposite
#guard !active (must "(get old (get-person tx-sender))") && !active (must "(get active (get-person (var-get other)))")
#guard !active (must "(get active (default-to {active: true, old: false, since: none} (map-get? people {who: tx-sender})))")
#guard !active (must "(default-to true (get active (map-get? people {who: tx-sender})))") && !active (must "(not (is-active tx-sender))")
#guard !active (must "(is-some (map-get? people {who: tx-sender}))") && !active (must "(is-some (get active (map-get? people {who: tx-sender})))")
#guard !active (people ++ "(define-public (f) (begin (map-set people {who: tx-sender} {active: true, old: false, since: none}) (asserts! (is-active tx-sender) ERR) (ok (var-set n u1))))")
-- a switch
def switch (c : String) (key : Key := .on (.contract 5 "t") "live") : Bool := match load ("(define-data-var live bool true) (define-data-var n uint u0) (define-read-only (is-live) (var-get live))
    (define-public (f) (begin (asserts! " ++ c ++ " (err u1)) (ok (var-set n u1))))") with
  | .ok c => onlyFor [c] c.id "f" .sender { keys := [key] }
  | .error _ => false
#guard switch "(var-get live)" && switch "(is-live)" && switch "(and (is-eq (var-get n) u0) (is-live))" && switch "(let ((l (var-get live))) l)"
#guard !switch "(not (var-get live))" && !switch "(or (is-live) (is-eq (var-get n) u0))" && !switch "(var-get live)" (.on (.contract 5 "t") "n")
#guard !switch "(begin (var-set live true) (var-get live))" && !switch "(let ((l (var-get live)) (l2 true)) l2)"
-- one address or the other
def oneOfTwo := "(define-public (f) (begin (asserts! (or (is-eq tx-sender (var-get owner)) (is-eq contract-caller ADMIN)) ERR) (ok (var-set n u1))))"
#guard only .either oneOfTwo [.address (.contract 5 "boss")]
#guard !only .sender oneOfTwo [.address (.contract 5 "boss")] && !only .caller oneOfTwo [.address (.contract 5 "boss")] && !only .either oneOfTwo
-- and what isn't one
#guard !only .caller "(define-public (f) (as-contract? () (try! (check contract-caller))))"
#guard !only .sender "(define-public (f) (begin (try! (check (var-get other))) (ok (var-set n u1))))"
#guard !only .sender "(define-read-only (f) (begin (asserts! (is-owner) ERR) (ok true)))"
#guard !only .sender "(define-public (f) (begin (asserts! (or (is-owner) (is-eq tx-sender ADMIN)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (begin (asserts! (is-eq tx-sender (var-get other)) ERR) (ok (var-set n u1))))"
#guard !only .caller "(define-public (f) (begin (asserts! (is-eq tx-sender (var-get owner)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (begin (asserts! (not (is-owner)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (begin (asserts! (or (is-owner) (is-eq (var-get n) u0)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (begin (is-owner) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (begin (var-set n u1) (asserts! (is-owner) ERR) (ok true)))"
#guard !only .sender "(define-public (f) (begin (var-set owner tx-sender) (asserts! (is-owner) ERR) (ok true)))"
#guard !only .sender "(define-public (f) (begin (asserts! (is-owner) (ok false)) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f (who principal)) (begin (asserts! (is-eq who (var-get owner)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f (who principal)) (begin (asserts! (same who (var-get owner)) ERR) (ok (var-set n u1))))"
#guard !only .sender "(define-public (f) (if (is-owner) (ok (var-set n u1)) (set)))"

/-- The same across two contracts: `f` calls `check` of the first with `arg`. -/
def across (who : Who) (check arg : String) (byCheck : Bool := false) : Bool :=
  match load ("(define-data-var owner principal tx-sender) (define-read-only (given (p principal)) (ok (asserts! (is-eq p (var-get owner)) (err u1))))
    (define-read-only (signer (p principal)) (ok (asserts! (is-eq tx-sender (var-get owner)) (err u1))))
    (define-read-only (direct (p principal)) (ok (asserts! (is-eq contract-caller (var-get owner)) (err u1))))"),
    Parse.contract (.contract 5 "u") 4 s!"(define-public (f) (begin (try! (contract-call? .t {check} {arg})) (ok true)))" with
  | .ok c, .ok e => onlyFor [c, e] e.id "f" who (if byCheck then { checks := [(c.id, check)] } else { keys := [.var c.id "owner"] })
  | _, _ => false
#guard across .caller "given" "contract-caller" && across .sender "given" "tx-sender" && across .sender "signer" "contract-caller"
#guard !across .caller "given" "tx-sender" && !across .sender "given" "contract-caller" && !across .caller "signer" "contract-caller"
-- there, `contract-caller` is the contract in between
#guard !across .caller "direct" "contract-caller" && !across .sender "direct" "tx-sender"
#guard across .sender "given" "tx-sender" true && !across .sender "given" "contract-caller" true

/-! ## What allowances let out -/

-- the least of several, as each has to hold, and nothing without one
example (a b : Nat) : capStx [.stx a, .ft (.contract 5 "t") "coin" 7, .stx b] = min a b := rfl
example : capStx [.ft (.contract 5 "t") "coin" 7] = 0 := rfl
-- `"*"` is for every token of the contract, but not for those of another
example (a b : Nat) : capFt (.contract 5 "t") "coin" [.ft (.contract 5 "t") "coin" a, .ft (.contract 5 "t") "*" b] = min a b := by simp [capFt, Allowance.ftLimit]
example (a : Nat) : capFt (.contract 5 "t") "coin" [.ft (.contract 5 "u") "*" a, .ft (.contract 5 "t") "gold" a, .stx a] = 0 := by simp [capFt, Allowance.ftLimit]

/-! ## What `clarity check` says -/

def answers : List (String × Report.Findings) := match load "(define-data-var owner principal tx-sender) (define-data-var fee uint u0) (define-data-var total uint u0)
    (define-map stakes principal uint) (define-fungible-token gold) (define-trait t ((ping () (response bool uint)) (rate () (response uint uint))))
    (define-private (pay (who principal) (amount uint)) (as-contract? ((with-stx amount)) (try! (stx-transfer? amount tx-sender who))))
    (define-public (set-fee (x uint)) (begin (asserts! (is-eq tx-sender (var-get owner)) (err u1)) (ok (var-set fee x))))
    (define-public (seize) (ok (var-set owner tx-sender)))
    (define-public (count) (ok (var-set total (+ (var-get total) u1))))
    (define-public (stake) (begin (map-set stakes tx-sender u1) (stx-transfer? u1 tx-sender current-contract)))
    (define-public (unstake) (begin (unwrap! (map-get? stakes tx-sender) (err u2)) (pay tx-sender u1) (ok true)))
    (define-public (mint) (ft-mint? gold u1 tx-sender))
    (define-public (move (from principal)) (ft-transfer? gold u1 from tx-sender))
    (define-public (move-own (from principal)) (begin (asserts! (is-eq tx-sender from) (err u3)) (ft-transfer? gold u1 from .x)))
    (define-public (ask (c <t>)) (as-contract? () (try! (contract-call? c ping))))
    (define-private (paid (who principal)) (is-ok (pay who u1)))
    (define-public (pay-many (l (list 5 principal))) (ok (len (filter paid l))))
    (define-public (capped (x uint)) (ok (var-set fee (if (> x u100) u100 x))))
    (define-map vips principal bool) (define-map seconds principal bool) (define-map admins principal bool)
    (define-public (register (who principal)) (ok (map-set vips who true)))
    (define-public (promote) (begin (unwrap! (map-get? vips tx-sender) (err u2)) (ok (map-set seconds tx-sender true))))
    (define-public (second) (begin (unwrap! (map-get? seconds tx-sender) (err u2)) (pay tx-sender u1)))
    (define-public (admit (who principal)) (begin (asserts! (is-eq tx-sender (var-get owner)) (err u1)) (ok (map-set admins who true))))
    (define-public (vet (who principal)) (begin (asserts! (match (if (is-eq tx-sender (var-get owner)) (some u1) none) y true false) (err u1))
      (ok (map-set admins who true))))
    (define-public (reset) (ok (map-set admins .boss true)))
    (define-public (sweep) (begin (unwrap! (map-get? admins tx-sender) (err u2)) (pay tx-sender u1)))
    (define-public (either-one (a principal) (b principal) (x bool)) (begin (asserts! (is-eq tx-sender a) (err u1)) (ft-transfer? gold u1 (if x a b) tx-sender)))
    (define-public (let-go (c <t>)) (as-contract? ((with-all-assets-unsafe)) (try! (contract-call? c ping))))
    (define-public (rated (c <t>)) (ok (var-set fee (try! (contract-call? c rate)))))
    (define-public (only-vip) (begin (asserts! (default-to false (map-get? vips tx-sender)) (err u2)) (ok (var-set fee u1))))
    (define-map staff principal {active: bool})
    (define-public (only-staff) (begin (asserts! (get active (default-to {active: false} (map-get? staff tx-sender))) (err u2)) (ok (var-set fee u1))))
    (define-map votes uint uint)
    (define-public (raise (by uint)) (ok (var-set fee (+ (var-get fee) by))))
    (define-public (until (n uint)) (ok (var-set total (+ burn-block-height n))))
    (define-public (vote (id uint) (n uint)) (ok (map-set votes id (+ (default-to u0 (map-get? votes id)) n))))
    (define-public (deposit (n uint)) (begin (var-set total (+ (var-get total) n)) (stx-transfer? n tx-sender current-contract)))
    (define-public (never) (begin (asserts! false (err u1)) (ok true)))" with
  | .ok c => c.fns.filterMap fun (n, f) => if f.kind = .pub then some (n, Report.report [c] c.id n) else none
  | .error _ => []
def says (f : String) (q : Report.Findings → Bool) : Bool := (answers.lookup f).any q
def me : Principal := .contract 5 "t"
#guard says "set-fee" fun a => a.guards = [(.sender, { keys := [.var me "owner"] })] && a.sets = [.var me "fee"] && a.complete
#guard says "seize" fun a => a.guards = [] && a.sets = [.var me "owner"]
#guard says "count" fun a => a.sets = [] && a.shifts = [] && a.changes = [.var me "total"]
#guard says "stake" fun a => a.pays = [] && a.sets = [] && a.joins = [.map me "stakes"]
#guard says "unstake" fun a => a.pays = [(.contract me, .stx)] && a.guards = [(.sender, { keys := [.entry me "stakes"] })]
#guard says "only-vip" fun a => a.guards = [(.sender, { keys := [.flag me "vips"] })]
#guard says "only-staff" fun a => a.guards = [(.sender, { keys := [.entryField me "staff" "active"] })]
#guard says "only-staff" fun a => a.limited [] && !a.limited [.map me "staff"]
#guard says "mint" fun a => a.mints = [.supply me "gold"]
#guard says "move" fun a => a.pays = [(.from_ [.arg "from"], .ft me "gold")] && a.asks = []
#guard says "move-own" fun a => a.asks = [.arg "from"] && !a.matters
#guard says "ask" fun a => a.pays = [] && a.acts = [(me, none, "ping")] && !a.complete
#guard says "pay-many" fun a => a.pays = [(.contract me, .stx)]
#guard says "capped" fun a => a.sets = [.var me "fee"]
#guard says "either-one" fun a => a.asks = [.arg "a"] && a.matters
#guard says "let-go" fun a => a.pays = [(.contract me, .any none "ping")]
#guard says "rated" fun a => a.sets = [.var me "fee"]
-- changed by an amount that the caller chooses
#guard says "raise" fun a => a.sets = [] && a.shifts = [.var me "fee"] && a.matters
#guard says "until" fun a => a.sets = [] && a.shifts = [.var me "total"] && a.matters
#guard says "vote" fun a => a.shifts = [] && !a.matters
#guard says "deposit" fun a => a.shifts = [.var me "total"] && !a.matters
#guard says "never" fun a => a.never && !a.matters
-- anyone can stake, so an entry in `stakes` is no permission, and nor is one in `vips` or `seconds`. One in `admins` is
#guard (answers.filter fun a => a.2.look (Report.open_ (answers.map (·.2)))).map (·.1) = ["seize", "unstake", "mint", "move", "ask", "pay-many", "capped", "register",
  "second", "vet", "reset", "either-one", "let-go", "rated", "only-vip", "raise", "until"]

/-! ## What `clarity explore` says -/

def explored (src : String) : Explore.Explored := match load src with
  | .ok c => Explore.explore [c] c.id "f"
  | .error e => { outcomes := [], names := [], gaps := [e], cut := true }
def told (src : String) : List String := Show.lines Principal.text me (explored src)
/-- What it prints, without the space at the start of each line. -/
def tells (src : String) (lines : List String) : Bool := (told src).map (·.trimAscii.toString) == lines

#guard tells "(define-map debts principal uint) (define-data-var total uint u0) (define-fungible-token gold)
    (define-read-only (owed (who principal)) (default-to u0 (map-get? debts who)))
    (define-public (f (amount uint)) (let ((debt (owed tx-sender))) (asserts! (<= amount debt) (err u9))
      (map-set debts tx-sender (- debt amount)) (var-set total (- (var-get total) amount)) (ft-transfer? gold amount tx-sender .x)))"
  ["(err u9)", "when   (> amount (default-to u0 (map-get? debts tx-sender)))", "(err u3)", "when   (is-eq amount u0)", "(err u2)", s!"when   (is-eq tx-sender '{(Principal.contract 5 "x").text})",
   "(err u1)", "when   (< (ft-get-balance gold tx-sender) amount)",
   "(ok true)", "otherwise", "writes (map-set debts tx-sender (- (default-to u0 (map-get? debts tx-sender)) amount))", "(var-set total (- (var-get total) amount))", s!"moves  amount gold from tx-sender to '{(Principal.contract 5 "x").text}",
   "aborts", "underflow when (< (var-get total) amount)"]
-- the check rules out that the subtraction aborts, but a product has to fit
#guard (explored "(define-public (f (a uint) (b uint)) (begin (asserts! (< b a) (err u1)) (ok (- a b u1))))").outcomes.length = 2
#guard ((explored "(define-public (f (a uint) (b uint)) (ok (* a b)))").outcomes.filter (·.result matches .abort .overflow)).length = 1
-- a name in a function that is called isn't the argument of the same name
#guard tells "(define-private (g (x uint)) (let ((a (if (> x u5) x u7))) (* a a))) (define-public (f (a uint)) (ok (g a)))"
  ["(ok (g a))", "always", "aborts", "overflow when (> (g a) max-uint)", "where", "a' = (if (> a u5) a u7)", "(g a) = (* a' a')"]
-- the fallback of `unwrap!` runs in any case
#guard ((explored "(define-data-var v uint u0) (define-public (f (a (optional uint))) (ok (unwrap! a (err (begin (var-set v u1) u2)))))").outcomes.filter
  fun o => !o.store.log.isEmpty).length = 1
-- two keys that may be the same
#guard tells "(define-map m uint uint) (define-public (f (a uint) (b uint)) (begin (map-set m a u7) (ok (map-get? m b))))"
  ["(ok (if (is-eq b a) (some u7) (map-get? m b)))", "always", "writes (map-set m a u7)"]
-- a contract that the caller names can call this one again, through another function, and move STX
def asks (after : String) : Explore.Explored := explored s!"(define-data-var v uint u0) (define-trait t ((ping () (response bool uint))))
  (define-public (f (c <t>)) (begin (var-set v u5) (try! (contract-call? c ping)) (ok {after})))"
#guard !(asks "u1").complete
#guard !(asks "(var-get v)").outcomes.any (·.result == .val (Explore.lit (.ok (.uint 5))))
#guard (asks "u1").outcomes.all (·.steps.any (!·.isEmpty))
#guard !(told s!"(define-data-var v uint u0) (define-trait t ((ping () (response bool uint)))) (define-public (f (c <t>)) (begin (var-set v u5) (contract-call? c ping)))").any (·.contains "var-set")
#guard ((asks "(is-eq stx-liquid-supply u0)").outcomes.any fun o => match o.result with | .val t => t.args.any fun a => a.args.any (·.head matches .unknown ..) | _ => false)
#guard (asks "(stx-get-balance tx-sender)").outcomes.all fun o => match o.result with | .val t => !t.args.any (·.head == .read (.standard 0) .stxBalance 0) | _ => true
-- a list that isn't known, and too many ways
#guard !(explored "(define-data-var v uint u0) (define-private (g (x uint)) (var-set v x)) (define-public (f (l (list 5 uint))) (ok (map g l)))").parts.isEmpty
#guard (explored "(define-data-var v uint u0) (define-private (g (x uint)) (var-set v x)) (define-public (f) (ok (map g (list u1 u2))))").complete
#guard (Explore.exploreWith (match load "(define-public (f (a uint)) (if (> a u1) (ok u1) (err u2)))" with | .ok c => [c] | _ => []) me "f" 3 none).cut

/-- For every combination of small arguments, exactly one outcome of `f` applies, also in the order in which they are printed, and it has the
interpreter's result. Recorded calls seldom hit the exact number at which a comparison turns. -/
def alwaysAgrees (src : String) (inputs : List Value) (short : Option Nat := none) : Bool := match load src with
  | .error _ => false
  | .ok c => match deploy [c] 20 c Parse.emptyState, c.fns.lookup "f" with
    | .ok _ s, some fd =>
      let e := if short.isNone then Explore.explore [c] c.id "f" else Explore.exploreWith [c] c.id "f" 60000 short
      let ordered := e.inOrder
      let all := fd.params.foldl (fun (l : List (List Value)) _ => l.flatMap fun vs => inputs.map (· :: vs)) [[]]
      e.complete && all.all fun vs =>
        let i := e.follow [c] 20 { args := fd.params.zip vs, sender := .standard 9, caller := .standard 9, state := s }
        let result (o : Explore.Outcome) : Option (Option Value) := match o.result with | .abort _ => some none | .val t | .ret t => (t.value i).map some
        match e.reached i, (transact [c] 20 (.standard 9) c.id "f" vs s).result s with
        -- a step aborts, on the way to any of these
        | (_, some a, _) :: more, (r, _) => r.isNone && more.all (·.2.1 == some a)
        | [(o, none, some true)], (r, _) => result o == some r && (r.isNone ||
          ((ordered.find? fun x => Explore.anyHolds x.2 i != some false).map (result ·.1)) == some (some r))
        | _, _ => false
    | _, _ => false
def uints : List Value := (List.range 6).map .uint
def ints : List Value := [-3, -2, -1, 0, 1, 2, 3].map .int

#guard alwaysAgrees "(define-public (f (a uint) (b uint) (c uint)) (begin (asserts! (< a b) (err u1)) (asserts! (<= b c) (err u2)) (asserts! (< (+ a u2) c) (err u3))
  (asserts! (not (is-eq (- c a) u3)) (err u4)) (ok (- c a u2))))" uints
#guard alwaysAgrees "(define-public (f (a uint) (b uint)) (begin (asserts! (> a b) (err u1)) (asserts! (> (+ b u2) a) (err u2)) (asserts! (is-eq a (+ b u1)) (err u3)) (ok a)))" uints
#guard alwaysAgrees "(define-public (f (a uint) (b uint)) (let ((q (/ a u2)) (r (mod a u2))) (asserts! (<= q b) (err u1)) (asserts! (>= (* q u2) b) (err (+ q r)))
  (asserts! (< a (* b u2)) (err u7)) (ok (- a q))))" uints
#guard alwaysAgrees "(define-public (f (a int) (b int)) (begin (asserts! (< a b) (err 1)) (asserts! (> (+ a 2) b) (err 2)) (asserts! (>= (* a b) 0) (err 3)) (ok (/ b (- a 1)))))" ints
#guard alwaysAgrees "(define-public (f (a int) (b int)) (let ((x (if (< a 0) (- 0 a) a)) (y (mod b 3))) (asserts! (>= x 1) (err y)) (asserts! (or (< b x) (is-eq a b)) (err 9)) (ok (pow x 2))))" ints
#guard alwaysAgrees "(define-public (f (a uint) (b uint) (c uint)) (let ((m (if (< a b) a b)) (n (if (< m c) m c))) (asserts! (and (> n u0) (or (< a u4) (>= b u3))) (err n))
  (ok (- (+ a b c) (* n u3)))))" uints

#guard alwaysAgrees "(define-public (f (a uint) (b uint)) (begin (asserts! (not (<= a b)) (err u1)) (asserts! (not (<= a (+ b u1))) (err u2)) (ok a)))" uints
#guard alwaysAgrees "(define-public (f (a uint)) (let ((q (/ a u3))) (asserts! (< (+ (* q u3) u1) a) (err u1)) (ok q)))" uints
#guard alwaysAgrees "(define-public (f (a uint) (b uint)) (let ((r (mod a b))) (asserts! (< (+ r u1) b) (err u1)) (ok r)))" uints

-- fields that are optional, in a tuple and in an optional one, and one key for two entries
def options : List Value := [.none, .some (.uint 0), .some (.uint 1)]
#guard alwaysAgrees "(define-public (f (a (optional uint)) (b (optional uint))) (let ((t { x: a, y: b, z: (if (is-some a) b none) }))
  (asserts! (is-some (get x t)) (err u1)) (asserts! (is-some (get y t)) (err u2)) (ok (unwrap-panic (get z t)))))" options
#guard alwaysAgrees "(define-map m uint { x: (optional uint), y: (optional uint) }) (define-public (f (a (optional uint)) (b (optional uint)))
  (begin (map-set m u1 { x: a, y: b }) (match (map-get? m (default-to u1 a)) e (if (is-some (get x e)) (if (is-none (get y e)) (ok u1) (ok u2)) (ok u3)) (err u4))))" options
#guard alwaysAgrees "(define-public (f (t { x: (optional uint), y: (optional uint) })) (if (is-some (get x t)) (if (is-none (get y t)) (ok u1) (ok u2)) (ok u3)))"
  (options.flatMap fun a => options.map fun b => .tuple [("x", a), ("y", b)])
-- what aborts inside a public function has moved nothing, so no allowance is exceeded
#guard alwaysAgrees "(define-fungible-token ft) (define-private (mv (n uint)) (begin (unwrap-panic (ft-burn? ft u1 tx-sender)) (unwrap-panic (if (> n u3) none (some true)))))
  (define-public (inner (n uint)) (begin (mv n) (ok true))) (define-public (g) (ft-mint? ft u9 tx-sender))
  (define-public (f (n uint)) (begin (try! (g)) (restrict-assets? tx-sender () (is-ok (inner n)))))" uints
#guard alwaysAgrees "(define-public (f (a int) (b int)) (ok (pow a b)))" ints
-- a private function may be asked while the contract acts as itself
#guard (explored "(define-private (f) (if (is-eq tx-sender current-contract) u1 u2))").outcomes.all (·.result != .val (Explore.lit (.uint 2)))
-- all of what sets an abort off
#guard (told "(define-public (f (a uint) (b uint)) (ok (pow a b)))").any (·.contains "arithmetic when (and (> b u4294967295) (> a u1))")
#guard (told "(define-public (f) (ok (unwrap-panic (if true none (some u1)))))").any (·.contains "panic always")
#guard (told "(define-fungible-token ft) (define-public (f) (ok (unwrap-panic (ft-burn? ft u1 tx-sender))))").any (·.contains "panic when (< (ft-get-balance ft tx-sender) u1)")
#guard (told "(define-public (f (a uint) (o (optional uint)) (x principal)) (restrict-assets? tx-sender ((with-stx u5)) (try! (stx-transfer? a tx-sender x)) (unwrap-panic o)))").any (·.contains "panic when (is-none o)")
-- a known reason, with fewer candidates left
#guard (explored "(define-public (f (a bool) (b bool) (c bool)) (begin (asserts! (not (and a b c)) (err u1)) (asserts! a (err u2)) (asserts! (not (and b c)) (err u3)) (ok true)))").outcomes.length = 3
-- the type of what an absent contract returns isn't known, so an overflow can't be ruled out
#guard (explored "(define-public (f) (ok (+ (try! (contract-call? .gone x)) (try! (contract-call? .gone y)))))").outcomes.any (·.result matches .abort .overflow)

-- an allowance whose token isn't known until the call may cover what moves
#guard (explored "(define-non-fungible-token item uint) (define-public (f (name (string-ascii 9)) (id uint) (to principal))
    (as-contract? ((with-nft current-contract name (list id))) (try! (nft-transfer? item id current-contract to))))").outcomes.any fun o =>
  o.result == .val (Explore.lit (.ok (.bool true))) && o.store.acts.length = 1
-- a contract that the caller names is known once it was compared with one
#guard (explored "(define-trait t ((ping () (response bool uint)))) (define-public (f (x <t>)) (begin (asserts! (is-eq (contract-of x) .gone) (err u1)) (contract-call? x ping)))").gaps.all
  (·.contains "which isn't here")
#guard (explored "(define-trait t ((ping () (response bool uint)))) (define-public (f (x <t>)) (begin (asserts! (not (is-eq (contract-of x) .gone)) (err u1)) (contract-call? x ping)))").gaps.all
  (·.contains "that the caller names")

/-! ## What `clarity post-conditions` suggests -/

def paid (src : String) : Except String Explore.Payments := do let c ← load src; Explore.payments [c] c.id "f"
def suggests (src : String) (lines : List String) : Bool :=
  (Show.payments Principal.text me (paid ("(define-fungible-token t) (define-non-fungible-token item uint) (define-data-var price uint u5) (define-data-var boss principal tx-sender)" ++ src))).map (·.trimAscii.toString) == lines
/-- What the numbers come to when user 7 calls `f` with these arguments, while `boss` is `boss`. -/
def limited (src : String) (args : List (String × Value)) (boss : Principal) : List (Nat × Bool) := match paid src with
  | .ok x => (Explore.limits x.list { args, sender := .standard 7, caller := .standard 7, state := Parse.emptyState.setVar me "boss" (.principal boss) }).filterMap fun
    | .amount _ _ n exact => some (n, exact) | _ => none
  | .error _ => []

-- a fee and the rest are the whole; two payments of one token are one amount, and so is a burn
#guard suggests "(define-public (f (a uint)) (let ((fee (/ a u50))) (try! (stx-transfer? fee tx-sender .x)) (stx-transfer? (- a fee) tx-sender .y)))" ["tx-sender  sends exactly  a STX"]
#guard suggests "(define-public (f (a uint)) (begin (try! (ft-burn? t a tx-sender)) (ft-transfer? t u3 tx-sender .y)))" ["tx-sender  sends exactly  (+ a u3) t"]
-- not in every case, or not the same in each
#guard suggests "(define-public (f (a uint)) (begin (and (> a u9) (try! (stx-transfer? a tx-sender .x))) (ok true)))" ["tx-sender  sends at most  a STX"]
#guard suggests "(define-public (f (a uint) (b uint)) (if (> a u9) (stx-transfer? a tx-sender .x) (stx-transfer? b tx-sender .x)))" ["tx-sender  sends at most  the largest of a, b STX"]
#guard suggests "(define-public (f (a uint)) (if (> a u9) (stx-transfer? a tx-sender .x) (stx-transfer? (+ a u1) tx-sender .x)))" ["tx-sender  sends at most  (+ a u1) STX"]
#guard suggests "(define-public (f (i uint)) (begin (is-ok (nft-burn? item i tx-sender)) (nft-transfer? item u1 tx-sender .x)))" ["tx-sender  sends     u1 item", "tx-sender  may send  i item"]
-- the larger amount isn't there in every case, so the smaller one stays
#guard suggests "(define-map fee uint uint) (define-public (f (k uint) (a uint)) (match (map-get? fee k) x (stx-transfer? (+ a x) tx-sender .q) (stx-transfer? a tx-sender .q)))"
  ["tx-sender  sends at most  the largest of (+ a (unwrap-panic (map-get? fee k))), a STX  (read before signing)"]
#guard suggests "(define-public (f (x uint) (y uint)) (if (is-eq y u0) (stx-transfer? u5 tx-sender .q) (stx-transfer? (+ u5 (/ x y)) tx-sender .q)))"
  ["tx-sender  sends at most  the largest of u5, (+ (/ x y) u5) STX"]
#guard suggests "(define-map fee uint uint) (define-public (f (k uint) (a uint)) (if (> a u9) (stx-transfer? a tx-sender .q) (stx-transfer? (+ a (default-to u0 (map-get? fee k))) tx-sender .q)))"
  ["tx-sender  sends at most  (+ a (default-to u0 (map-get? fee k))) STX  (read before signing)"]
-- the address that pays is the caller, by the contract's own check, and a transaction has no other caller
#guard suggests "(define-public (f (a uint) (from principal)) (begin (asserts! (is-eq from tx-sender) (err u4)) (ft-transfer? t a from .x)))" ["tx-sender  sends exactly  a t"]
#guard suggests "(define-public (f (a uint)) (begin (try! (ft-burn? t a contract-caller)) (ft-burn? t a tx-sender)))" ["tx-sender  sends exactly  (+ a a) t"]
-- storage may change before the call is mined, and an amount after a write is that amount
#guard suggests "(define-public (f) (stx-transfer? (var-get price) tx-sender .x))" ["tx-sender  sends exactly  (var-get price) STX  (read before signing)"]
#guard suggests "(define-private (pay) (stx-transfer? (var-get price) tx-sender .x)) (define-public (f (a uint)) (begin (var-set price a) (pay)))" ["tx-sender  sends exactly  a STX"]
#guard suggests "(define-map prices uint uint) (define-public (f (i uint)) (stx-transfer? (default-to u7 (map-get? prices i)) tx-sender .x))"
  ["tx-sender  sends exactly  (default-to u7 (map-get? prices i)) STX  (read before signing)"]
-- a function that is looked at on its own: with the arguments, the sender and the storage that the call gives it. It may fail and pay nothing
def paidInSteps (src : String) : List String := match load src with
  | .ok c => Show.payments Principal.text me (((Explore.parts [c] c.id "f" (some 1) 12 true).run.run []).1.mapError (·.text)) |>.map (·.trimAscii.toString)
  | .error e => [e]
def pays (call : String) : List String := paidInSteps s!"(define-data-var price uint u5) (define-private (pay (x uint) (y uint)) (stx-transfer? (+ x (var-get price)) tx-sender .x))
  (define-public (f (a uint)) (begin {call}))"
#guard pays "(pay a u1)" == ["tx-sender  sends at most  (+ a (var-get price)) STX  (read before signing)"]
#guard pays "(var-set price u2) (pay a u1)" == ["tx-sender  sends at most  (+ a u2) STX"]
#guard pays "(as-contract? ((with-all-assets-unsafe)) (try! (pay a u1)))" == ["current-contract  sends at most  (+ a (var-get price)) STX  (read before signing)"]
#guard pays "(try! (pay a u1)) (var-set price a) (pay a u1)" == ["tx-sender  sends at most  (+ a (var-get price) a a) STX  (read before signing)"]
#guard paidInSteps "(define-map fee uint uint) (define-private (g (k uint)) (match (map-get? fee k) x (stx-transfer? x tx-sender .q) (ok true)))
    (define-public (f (k uint) (a uint)) (begin (try! (g k)) (stx-transfer? a tx-sender .q)))" ==
  ["tx-sender  sends at most  the largest of a, (+ a (unwrap-panic (map-get? fee k))) STX  (read before signing)"]
#guard paidInSteps "(define-private (g) (stx-transfer? (/ stx-liquid-supply u9) tx-sender .q)) (define-public (f) (begin (try! (stx-burn? u7 tx-sender)) (g)))" ==
  ["no suggestion: what it pays depends on a step that isn't followed"]
-- what fails moves nothing
#guard suggests "(define-public (g) (begin (try! (stx-transfer? u5 tx-sender .x)) (err u1))) (define-public (f) (ok (is-ok (g))))" ["nothing moves"]
#guard suggests "(define-public (f) (begin (try! (stx-transfer? u5 tx-sender .x)) (if true (err u1) (ok u1))))" ["it never succeeds"]
#guard suggests "(define-public (f (x principal)) (ft-mint? t u5 x))" ["nothing moves"]
-- no guesses
#guard suggests "(define-private (g (x uint)) (stx-transfer? x tx-sender .x)) (define-public (f (l (list 5 uint))) (ok (map g l)))" ["no suggestion: it pays in a loop, in g"]
#guard suggests "(define-private (g (x uint)) (var-set price x)) (define-public (f (l (list 5 uint))) (ok (map g l)))" ["nothing moves"]
#guard suggests "(define-private (g (x uint)) (var-set price x)) (define-public (f (l (list 5 uint))) (begin (map g l) (stx-transfer? (var-get price) tx-sender .x)))"
  ["no suggestion: what it pays depends on a step that isn't followed"]
#guard suggests "(define-trait p ((ping () (response bool uint)))) (define-public (f (x <p>)) (contract-call? x ping))" ["no suggestion: it makes a call to ping of a contract that the caller names"]
-- two payers that may be one: the chain adds up what they send
def twoPayers := "(define-fungible-token t) (define-data-var boss principal tx-sender)
  (define-public (f (a uint) (b uint)) (begin (try! (ft-transfer? t a tx-sender .x)) (ft-transfer? t b (var-get boss) .x)))"
#guard suggests ((twoPayers.replace "(define-fungible-token t)" "").replace "(define-data-var boss principal tx-sender)" "")
  ["tx-sender       sends exactly  a t", "(var-get boss)  sends exactly  b t  (read before signing)", "if (var-get boss) is tx-sender, add up what both send of t"]
#guard suggests "(define-public (f (a uint) (b uint)) (begin (try! (ft-transfer? t a tx-sender .x)) (ft-transfer? t b 'SP000000000000000000002Q6VF78 .x)))"
  ["tx-sender                       sends exactly  a t", "'SP000000000000000000002Q6VF78  sends exactly  b t", "if 'SP000000000000000000002Q6VF78 is tx-sender, add up what both send of t"]
#guard limited twoPayers [("a", .uint 3), ("b", .uint 4)] (.standard 7) = [(7, true)]
#guard limited twoPayers [("a", .uint 3), ("b", .uint 4)] (.standard 8) = [(3, true), (4, true)]

-- a loop that isn't followed may change what it writes, and nothing else
def loops (after : String) : Explore.Explored := explored s!"(define-data-var v uint u0) (define-data-var w uint u0) (define-private (g (x uint)) (var-set v x))
  (define-public (f (l (list 5 uint))) (begin (var-set v u5) (var-set w u6) (map g l) (ok {after})))"
#guard !(loops "(var-get v)").outcomes.any (·.result == .val (Explore.lit (.ok (.uint 5))))
#guard (loops "(var-get w)").outcomes.all (·.result == .val (Explore.lit (.ok (.uint 6))))

-- loops over lists that aren't known, and what is written before, in and after them
def lists : List Value := [[], [0], [1, 2], [3, 1, 4], [5, 5]].map fun l => .list (l.map Value.uint)
#guard alwaysAgrees "(define-data-var v uint u0) (define-map m uint uint) (define-private (g (x uint) (acc (response uint uint)))
    (match acc n (if (> x u3) (err n) (begin (map-set m x n) (var-set v (+ (var-get v) x)) (ok (+ n u1)))) e acc))
  (define-public (f (l (list 5 uint))) (begin (var-set v u2) (let ((n (try! (fold g l (ok u0))))) (asserts! (> (var-get v) u4) (err n)) (var-set v (+ n (var-get v))) (ok (map-get? m u2)))))" lists
#guard alwaysAgrees "(define-data-var v uint u1) (define-private (g (x uint)) (begin (var-set v (- (var-get v) x)) (var-get v)))
  (define-public (f (l (list 5 uint))) (ok (map g l)))" lists
-- the same loop again gives something else after a write, or for another sender
#guard alwaysAgrees "(define-data-var v uint u1) (define-private (g (x uint)) (+ x (var-get v)))
  (define-public (f (l (list 5 uint))) (let ((a (map g l))) (var-set v u7) (ok { a: a, b: (map g l) })))" lists
#guard alwaysAgrees "(define-private (g (x uint) (acc (list 5 principal))) (default-to acc (as-max-len? (append acc tx-sender) u5)))
  (define-public (f (l (list 5 uint))) (ok { a: (fold g l (list)), b: (try! (as-contract? () (fold g l (list)))) }))" lists
#guard alwaysAgrees "(define-private (big (x uint)) (> x u2)) (define-public (f (l (list 5 uint))) (let ((k (filter big l))) (asserts! (is-some (element-at? k u0)) (err (len l))) (ok (- (len k) u1))))" lists
#guard (explored "(define-private (g (x uint)) (+ x u1)) (define-public (f (l (list 5 uint))) (ok (map g l)))").parts == [(me, "g")]
-- an optional field that holds a response, from a constant
#guard alwaysAgrees "(define-public (f (a uint)) (ok (match (get w (element-at? (list {v: true, w: (ok -15)} {v: false, w: (if true (ok 22) (err u1))}) a)) r (is-ok r) false)))" uints
-- a built-in has no section, so what it may do wrong is said where the loop is
#guard (explored "(define-public (f (l (list 5 uint))) (ok (fold - l u3)))").gaps == ["whether - aborts in a round of fold"]
#guard (explored "(define-public (f (l (list 5 uint))) (ok (map is-eq l l)))").complete
#guard match load "(define-public (f (l (list 5 uint)) (a uint)) (ok (+ (fold - l u3) (fold - (list a u1) u3))))" with
  | .ok c => let e := Explore.exploreWith [c] c.id "f" 60000 (some 1); e.gaps == ["whether - aborts in a round of fold"] && e.parts.isEmpty && e.steps.length = 1
  | _ => false
#guard alwaysAgrees "(define-public (f (l (list 5 uint))) (ok { a: (map < l l), b: (map <= l l) }))" lists
-- a contract that acts as itself calls its own function, whose section has to say what it does then
#guard match load "(define-data-var v uint u0) (define-public (h (x uint)) (if (is-eq tx-sender current-contract) (if (> x u2) (begin (var-set v x) (ok u1)) (ok u7)) (if (> x u3) (err u2) (err u3))))
    (define-public (f (a uint)) (as-contract? () (try! (h a))))" with
  | .ok c =>
    let how (w : World) (p : Principal) (f : String) (outside : Bool) := Explore.exploreWith w p f 60000 (some 1) outside
    let oks (l : List ((Principal × String) × Explore.Explored)) := ((l.lookup (me, "h")).map fun e => (e.outcomes.filter fun o => match o.result with | .val t | .ret t => t.head == .lit (.ok (.uint 1)) | _ => false).length)
    oks (Explore.exploreAll [c] [(me, "f")] how) == some 1 && oks (Explore.exploreAll [c] [(me, "h"), (me, "f")] how) == some 1 && oks (Explore.exploreAll [c] [(me, "h")] how) == some 0
  | _ => false
-- a step that calls a contract that the caller names may change anything
#guard match load "(define-data-var v uint u0) (define-trait t ((ping () (response bool uint)))) (define-private (g (c <t>) (n uint)) (if (> n u1) (contract-call? c ping) (if (> n u0) (ok true) (err n))))
    (define-public (f (c <t>) (n uint)) (begin (var-set v u5) (try! (g c n)) (ok (var-get v))))" with
  | .ok c => (Explore.exploreWith [c] c.id "f" 60000 (some 1)).outcomes.all (·.result != .val (Explore.lit (.ok (.uint 5))))
  | _ => false
-- a field of an option is one, whatever is in it
#guard (Explore.opType (.get "w") [Explore.app (.input "x") [] (some (.opt .nil))]) == some (.opt .nil)
-- functions as steps: a private one that writes, and a public one that fails
def inSteps : String := "(define-data-var v uint u0) (define-private (g (x uint)) (if (> x u2) (begin (var-set v x) u1) (if (> x u1) (/ x (- x u2)) u5)))
  (define-public (h (x uint)) (begin (var-set v (+ (var-get v) u10)) (asserts! (> x u1) (err x)) (asserts! (> x u3) (err u9)) (ok x)))
  (define-public (f (a uint) (b uint)) (let ((x (g a)) (y (h b)) (z (var-get v))) (ok { x: x, y: y, z: z, g: (g b), v: (var-get v) })))"
#guard alwaysAgrees inSteps uints (some 1)
#guard match load inSteps with | .ok c => (Explore.exploreWith [c] c.id "f" 60000 (some 1)).parts == [(me, "g"), (me, "h")] | _ => false
-- values that are too long to write out
#guard alwaysAgrees "(define-public (f (a0 uint) (b0 uint)) (let ((a1 (bit-xor (bit-and a0 u3) (bit-or a0 u1))) (a2 (bit-xor (bit-and a1 u4) (bit-or a1 u2))) (a3 (bit-xor (bit-and a2 u5) (bit-or a2 u3))) (a4 (bit-xor (bit-and a3 u6) (bit-or a3 u4))) (a5 (bit-xor (bit-and a4 u7) (bit-or a4 u5))) (a6 (bit-xor (bit-and a5 u8) (bit-or a5 u6))) (a7 (bit-xor (bit-and a6 u9) (bit-or a6 u7))) (a8 (bit-xor (bit-and a7 u10) (bit-or a7 u8))) (a9 (bit-xor (bit-and a8 u11) (bit-or a8 u9))) (b1 (bit-xor (bit-and b0 u3) (bit-or b0 u1))) (b2 (bit-xor (bit-and b1 u4) (bit-or b1 u2))) (b3 (bit-xor (bit-and b2 u5) (bit-or b2 u3))) (b4 (bit-xor (bit-and b3 u6) (bit-or b3 u4))) (b5 (bit-xor (bit-and b4 u7) (bit-or b4 u5))) (b6 (bit-xor (bit-and b5 u8) (bit-or b5 u6))) (b7 (bit-xor (bit-and b6 u9) (bit-or b6 u7))) (b8 (bit-xor (bit-and b7 u10) (bit-or b7 u8))) (b9 (bit-xor (bit-and b8 u11) (bit-or b8 u9)))) (asserts! (not (is-eq a9 b9)) (err a9)) (ok { a: a9, b: b9 })))" uints
-- what one condition says about another
#guard (let (p, q, r) := (Explore.app (.input "p") [] (some .bool), Explore.app (.input "q") [] (some .bool), Explore.app (.input "r") [] (some .bool))
  Explore.andT [Explore.notT p, Explore.orT [p, q]] == Explore.andT [Explore.notT p, q] && Explore.orT [p, Explore.andT [Explore.notT p, q]] == Explore.orT [p, q] &&
  Explore.andT [r, Explore.orT [q, Explore.notT r]] == Explore.andT [r, q])
-- what an `or` says is known afterwards
#guard told "(define-public (f (a uint) (b uint)) (begin (asserts! (and (> a u1) (> b u1)) (err u1)) (asserts! (> a b) (err u2)) (ok a)))" ==
  ["    (err u1)", "      when   (or (<= a u1) (<= b u1))", "    (ok a)", "      when   (< b a)", "    (err u2)", "      otherwise"]

/-! ## What `clarity prove` must not call proved -/

def proved (contracts : List (String × String)) : List String :=
  ((Prove.prove (contracts.filterMap fun (n, src) => (Parse.contract (.contract 5 n) 4 src).toOption)).filter (·.2 matches .proved)).map (·.1.name)

-- only a property of `a` calls `b`, so `b` can still be deployed after `a`, and change it
def early : String := "(define-data-var x uint u0) (define-public (set-x) (begin (asserts! (is-eq contract-caller .b) (err u1)) (var-set x u1) (ok true)))
    (define-read-only (invariant-x) (is-eq (var-get x) u0))"
def late (then_ : String) : String := s!"(define-data-var v uint u0) (define-read-only (get-v) (var-get v)) {then_}"
def about : String := "(define-read-only (invariant-v) (is-eq (contract-call? .b get-v) u0))"
#guard proved [("a", early ++ about), ("b", late "")] = ["invariant-x"]
#guard proved [("a", early ++ about), ("b", late "(if (> stacks-block-height u50) (contract-call? .a set-x) (ok true))")] = []

/-! Addresses in proofs: `addr!` reads what goals show. -/
#guard addr!"SP000000000000000000002Q6VF78" = .standard (22 * 2 ^ 160)
#guard addr!"SP000000000000000000002Q6VF78.vault" = .contract (22 * 2 ^ 160) "vault"
/-- info: addr!"SP000000000000000000002Q6VF78.vault" : Principal -/
#guard_msgs in #check Principal.contract 32153036021279864200481066319758226432430515945472 "vault"
/-- info: fun c => Principal.standard c : Nat → Principal -/
#guard_msgs in #check fun c => Principal.standard c
-- 32 isn't a version, so there is no such address
/-- info: Principal.standard 46768052394588893382517914646921056628989841375232 : Principal -/
#guard_msgs in #check Principal.standard 46768052394588893382517914646921056628989841375232
/-- error: bad address SP000000000000000000002Q6VF79, perhaps SP000000000000000000002Q6VF78 -/
#guard_msgs in #check (addr!"SP000000000000000000002Q6VF79" : Principal)

/-! ## Rules that are false -/

section
open Examples.Settings

/-- A block more than the notice. -/
def TooLong (s t : State) : Prop := s.burnHeight ≤ t.burnHeight ∧
  (asked s = false → s.burnHeight + 145 ≤ t.burnHeight ∨ fee t = fee s ∧ (asked t = true → s.burnHeight + 145 ≤ due t))
/-- Without the condition that it's frozen. -/
def NeverChanges (s t : State) : Prop := fee t = fee s

/-- The function `f` of the example keeps the rule. -/
abbrev Keeps (R : State → State → Prop) (f : String) (args : List Value) : Prop := ∀ (o : World) (h : Caller) (ctx : Ctx) (s t : State), Holds world (R s) t →
  (openCall (world ++ o) (within (world ++ o) world.ids h 12) true ctx settings f args t).Then (Holds world (R s))
local macro "runs" : tactic => `(tactic| (intro o h ctx s t ht; have typed := ht.typed; have holds := ht.holds; simp only [settings]; clar_keep))

example : True := by
  fail_if_success have : Keeps TooLong "request-fee" [.uint 1] := by runs; clar_leaves TooLong [asked, due, fee]
  fail_if_success have : Keeps NeverChanges "confirm-fee" [] := by runs; clar_leaves NeverChanges [fee]
  trivial
-- it isn't the steps that fail: they show the rules that are true
example : Keeps Notice "request-fee" [.uint 1] := by runs; clar_leaves Notice [asked, due, fee]
example : Keeps Notice "confirm-fee" [] := by runs; clar_leaves Notice [asked, due, fee]
example : Keeps NeverChanges "request-fee" [.uint 1] := by runs; clar_leaves NeverChanges [fee]
end

/-! ## What it means that a test passes -/

section
def shop : String := "(define-data-var n uint u5) (define-private (any-call) true)
  (define-public (set (x uint)) (begin (asserts! (< x u9) (err u1)) (ok (var-set n x)))) (define-public (sub (x uint)) (ok (var-set n (- (var-get n) x))))
  (define-private (test-set (x uint)) (begin (asserts! (is-ok (set x)) (ok false)) (ok (asserts! (is-eq (var-get n) x) (err u2)))))
  (define-private (test-stays (x uint)) (begin (asserts! (is-ok (set x)) (ok false)) (ok (asserts! (is-eq (var-get n) u5) (err u2)))))
  (define-private (test-sub (x uint)) (begin (unwrap! (sub x) (err u3)) (ok true)))
  (define-private (test-own (x uint)) (ok (< (- u5 x) u9)))
  (define-private (test-any (x uint)) (let ((before (var-get n))) (any-call) (ok (asserts! (is-eq before (var-get n)) (err u2)))))"
def shopAt : Principal := .contract 5 "shop"
/-- Does the test pass once the contract is deployed? `none` if the model has no answer. -/
def passes (f : String) (x : Nat) (any : Option (String × Nat) := none) : Option Bool := do
  let w := [← (Parse.contract shopAt 4 shop).toOption]
  let .ok _ s := World.deployAll w 9 w Prove.first | none
  let any := match any with | some (g, y) => anyCall w 9 shopAt g [.uint y] | none => noCall
  match (runTest w (World.ids w) 9 any (.standard 1) (.standard 1) shopAt f [.uint x] s).tried with
  | .stuck (.illTyped "passed") | .stuck (.illTyped "the call aborts, which ends the test") => some true
  | .stuck _ => none
  | _ => some false
#guard passes "test-set" 7 = some true
#guard passes "test-set" 9 = some true
#guard passes "test-stays" 5 = some true && passes "test-stays" 6 = some false
-- an abort in a public function ends the test, and one in its own code is a failure
#guard passes "test-sub" 6 = some true && passes "test-own" 6 = some false
-- `any-call` does what the call does, or nothing if that returns an error
#guard passes "test-any" 0 = some true && passes "test-any" 0 (some ("set", 6)) = some false && passes "test-any" 0 (some ("set", 9)) = some true
end

/-! ## Proofs that must not run away

The first three made the kernel count down from 100000000 until the memory was full, the fourth made `clar_run` try every operation there is. -/

example (n : Nat) (s : State) : (if n * 100000000 / 100000000 + 1 = 0 then .stuck .depth else .ok .none s : Out Value).Sat fun _ _ => True := by
  clar_run
example (s : State) (a n k : Nat) (h : 0 < a - n * (a * 100000000 / k) / 100000000) :
    0 < ((s.setVar (.standard 1) "n" (.uint (a - n * (a * 100000000 / k) / 100000000))).varOf (.standard 1) "n").nat := by
  clar_auto [clar_state]
  exact h
-- the kernel compared the balances before and after a transfer, to see that a variable written earlier is still the same
example (s : State) (typed : Examples.Settings.world.Typed s) (p q : Principal) (a n k : Nat) : Examples.Settings.world.Typed
    (((s.setVar Examples.Settings.settings "changes" (.uint 5)).setFt p "t" p (s.ft p "t" p - n * (a * 100000000 / k) / 100000000)).setFt
      p "t" q (s.ft p "t" q + n * (a * 100000000 / k) / 100000000)) := by
  clar_types
/--
error: the run can't go on at Op.gt with [v, Value.uint 0], since the type of a value there isn't known. What is known of it:
  s.var addr!"S000000000000000000006EKBDDS" "n" = some v
Say what it is, for instance with `h : s.var contract "name" = some (.uint n)`, and use that: `clar_run [h]`
-/
#guard_msgs in
example (c : Ctx) (s : State) (v : Value) (_ : s.var (.standard 1) "n" = some v) : (evalOp c .gt [v, .uint 0] s).Sat fun _ _ => True := by
  clar_run
-- once the type is known, it goes on
example (c : Ctx) (s : State) (n : Nat) : (evalOp c .gt [.uint n, .uint 0] s).Sat fun v _ => v = .bool (decide (0 < n)) := by
  clar_run
  rfl

/-! ## Runs that the model can't follow -/

-- a rule about a whole chain holds for these, whatever it says, so a proof has to say that it met one
/--
warning: the model can't follow one way through this function, `replace-at?` with an item unlike those in the list, so nothing is shown for it, and the VM may go on there. See "What a statement leaves open" in docs/guide.md
-/
#guard_msgs in
example : (Out.stuck (.noAnswer "`replace-at?` with an item unlike those in the list") : Out Value).Then fun _ => False := by clar_auto

#guard evalPure .replaceAt [.list [.none], .uint 0, .some (.uint 1)] matches .noAnswer _

-- a value of the wrong kind is none that the VM would go on with
#guard_msgs in
example : (Out.stuck (.illTyped "built-in arguments") : Out Value).Then fun _ => False := by clar_auto

-- only theorems have proofs to check
def notProved : Prop := 1 = 2
/-- error: Tests.notProved isn't a theorem, so nothing is proved -/
#guard_msgs in check_axioms notProved

/-! ## Transactions in which some take no part

`only_listed` assumes that nobody on the list takes part. Here a listed contract does, and lets anyone create coins through it. -/

section
open Examples.Mint
def relay : Except String Contract := Parse.contract (.contract 7 "relay") 4
  "(define-public (f) (contract-call? 'SP000000000000000000002Q6VF78.gold mint u5 tx-sender))"
/-- The supply after account 9, which isn't on the list, calls the relay. -/
def relayed (listed : Bool) : Option Nat := do
  let r ← relay.toOption
  let s := Parse.emptyState.setVar gold "owner" (.principal (.standard 1)) |>.setMap gold "minters" (.principal r.id) (some (.bool listed))
  return ((transact (world ++ [r]) 20 (.standard 9) r.id "f" [] s).result s).2.supply gold "gold"
#guard relayed true = some 5 && relayed false = some 0

-- the declared types are enough to run a function, and it can end in each of these ways
example (d : Nat) (ctx : Ctx) (n : Nat) (to : Principal) (s : State) (_ : world.Typed s) :
    (callN world (d + 5) true ctx gold "mint" [.uint n, .principal to] s).Sat fun v _ => v ∈ [.ok (.bool true), .err (.uint 1), .err (.uint 401)] := by
  clar_run_typed <;> simp
end

/-! ## Sums over a map -/

section
local notation "bank" => addr!"SP000000000000000000002Q6VF78.bank"
clarity_sum Owed := Examples.world "SP000000000000000000002Q6VF78.bank" "get-balance"
check_axioms Owed.adds
def user (n : Nat) : Value := .tuple [("owner", .principal (.standard n))]
def entry (n : Nat) : Option Value := some (.tuple [("amount", .uint n)])

-- two deposits, one that replaces another, and one that is gone
example (s : State) (fin : Owed.finite s) (start : Owed s = 0) (empty : ∀ k, s.hasMap bank "balances" k = false) :
    Owed ((((s.setMap bank "balances" (user 1) (entry 5)).setMap bank "balances" (user 2) (entry 7)).setMap bank "balances" (user 1) (entry 9)).setMap bank "balances" (user 2) .none) = 9 := by
  simp_all [Owed, Owed.finite, user, entry, clar_state, Value.part, Value.nat]
-- another number isn't the sum
example (s : State) (h : Examples.world.Typed s) (fin : Owed.finite s) : ¬SumOf Examples.world bank "get-balance" [.principal] s (Owed s + 1) := fun wrong => by
  have := wrong.unique (Owed.adds s h fin); omega
-- a map that nobody knows to be finite has no sum to speak of
example (s : State) (empty : s.hasMap bank "balances" (user 1) = false) : True := by
  have (_ : Owed.finite s) : Owed (s.setMap bank "balances" (user 1) (entry 5)) = Owed s + 5 := by
    simp_all [Owed, Owed.finite, user, entry, clar_state, Value.part, Value.nat]
  fail_if_success
    have : Owed (s.setMap bank "balances" (user 1) (entry 5)) = Owed s + 5 := by
      simp_all [Owed, Owed.finite, user, entry, clar_state, Value.part, Value.nat]
  trivial
/-- error: it has to return a number in every case, not -/
#guard_msgs (substring := true) in
clarity_sum NoSum := Examples.world "SP000000000000000000002Q6VF78.bank" "deposit"
end

end Tests
