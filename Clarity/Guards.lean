import Clarity.Effects

/-!
# Who a function works for

Many functions begin by checking who called them:

    (asserts! (is-eq tx-sender (var-get owner)) ERR_NOT_OWNER)
    (try! (contract-call? .roles check-is-owner contract-caller))

`onlyFor w p f who guard` checks the source of `f` for this: on every path, `f` or a function it calls compares the address `who`,
which is `tx-sender` or `contract-caller`, with one of the guard's `keys`, or passes it to one of the guard's `checks`, which return an error if they refuse it. A key can also be a switch. If that fails,
the function returns an error, and nothing before it does more than read. The address is followed through `let`, arguments and calls.

If it says yes, `contractCall_only` proves that `f` only succeeds for an address that equals one of the keys. `callN_onlyFor` is the
general form, and `guardedBy` and `callN_guarded` are for a single check of `contract-caller`.
-/
namespace Clarity

/-- An error, or `none`: what `try!` stops at. -/
def Value.Refusal (v : Value) : Prop := v = .none ∨ ∃ e, v = .err e

theorem Value.Refusal.not_true {v : Value} (h : v.Refusal) : v ≠ .bool true := by
  rcases h with rfl | ⟨_, rfl⟩ <;> exact nofun

/-- The run did not succeed: it gave an error or `none`, or was cut short. -/
def Out.Fails : Out Value → Prop
  | .ok v _ | .ret v _ => v.Refusal
  | .abort _ _ | .stuck _ => True

/-- An error that is written out, or a constant. -/
def Expr.isErr : Expr → Bool
  | .lit (.err _) | .op .mkErr [.lit _] => true
  | _ => false

mutual
/-- Every early return in the expression is an error or `none`. -/
def Expr.returnsErr : Expr → Bool
  | .lit _ | .var _ => true
  | .ret e => e.isErr
  | .tryE e | .filter _ e | .asSelf e => e.returnsErr
  | .let1 _ a b | .seq a b | .fold _ a b => a.returnsErr && b.returnsErr
  | .unwrapE a b | .unwrapErrE a b => a.returnsErr && b.isErr
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.returnsErr && b.returnsErr && c.returnsErr
  | .op _ es | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => returnsErrAll es
  | .restrict o _ es b => o.returnsErr && returnsErrAll es && b.returnsErr
  | .asContract _ es b => returnsErrAll es && b.returnsErr
def returnsErrAll : List Expr → Bool
  | [] => true
  | e :: es => e.returnsErr && returnsErrAll es
end

/-- What an address is compared with, or looked up in, or a switch. -/
inductive Key where
  /-- A data variable of a contract. A constant that reads storage at deployment is one too, with `#` after its name. -/
  | var (contract : Principal) (name : String)
  /-- An address that is written out, or a constant. For `(define-constant OWNER tx-sender)` it is the address that deployed the contract. -/
  | address (p : Principal)
  /-- A field of a data variable that holds a tuple. -/
  | field (contract : Principal) (name field : String)
  /-- A data variable that holds a list of addresses. -/
  | listed (contract : Principal) (name : String)
  /-- A map with an entry for the address. -/
  | entry (contract : Principal) (map : String)
  /-- A map whose entry for the address is `true`. -/
  | flag (contract : Principal) (map : String)
  /-- A map whose entry for the address is a tuple with `true` in the field. -/
  | entryField (contract : Principal) (map field : String)
  /-- A data variable that is `true`. It lets everyone through or no one: a switch. -/
  | on (contract : Principal) (name : String)
deriving DecidableEq, Repr

/-- A map's key that is the address, or a tuple with it. -/
def Value.names (x : Principal) (k : Value) : Prop := k = .principal x ∨ ∃ fs n, k = .tuple fs ∧ (n, .principal x) ∈ fs

/-- The key lets `x` through, in state `s`: it is that address, or its list or map has it. For `entry`, that may say anything, also `false`. -/
def Key.Admits (s : State) (x : Principal) : Key → Prop
  | .var p n => s.var p n = some (.principal x)
  | .address p => p = x
  | .field p n f => ∃ fs, s.var p n = some (.tuple fs) ∧ lookup fs f = some (.principal x)
  | .listed p n => ∃ l, s.var p n = some (.list l) ∧ .principal x ∈ l
  | .entry p m => ∃ k, k.names x ∧ s.map p m k ≠ none
  | .flag p m => ∃ k, k.names x ∧ s.map p m k = some (.bool true)
  | .entryField p m f => ∃ k fs, k.names x ∧ s.map p m k = some (.tuple fs) ∧ lookup fs f = some (.bool true)
  | .on p n => s.var p n = some (.bool true)

/-- What lets an address through: being let through by a key, or accepted by a check, a function that gets it as its first argument. -/
structure Guard where
  keys : List Key := []
  checks : List Fn := []
deriving DecidableEq, Repr

/-- Which expressions are known to be the address in question. -/
structure Names where
  sender : Bool := false
  caller : Bool := false
  vars : List String := []
  /-- Names of values that the guard's keys rule out: they are not the address. -/
  others : List String := []
  /-- Names of what a data variable holds, with that variable. -/
  holds : List (String × String) := []

def Names.put (l : List String) (n : String) (is : Bool) : List String := if is then n :: l else l.filter (· ≠ n)
def Names.bind (N : Names) (n : String) (is : Bool) (other : Bool := false) (var : Option String := none) : Names :=
  { N with vars := put N.vars n is, others := put N.others n other
           holds := (var.map (n, ·)).toList ++ N.holds.filter (·.1 ≠ n) }
/-- The parameters that got the address. -/
def held : List String → List Bool → List String
  | n :: ns, b :: bs => if b then n :: held ns bs else (held ns bs).filter (· ≠ n)
  | _, _ => []

def Expr.isWho (N : Names) : Expr → Bool
  | .var n => N.vars.contains n
  | .op .txSender [] => N.sender
  | .op .contractCaller [] => N.caller
  | _ => false

/-- What is shown of an expression, for an address that the guard doesn't let through. -/
inductive Goal where
  /-- It isn't `true`, so no condition is met by it, and it has changed nothing. -/
  | no
  /-- It is an error or `none`, and has changed nothing. -/
  | absent
  /-- It isn't a tuple with `true` in the field, and has changed nothing. For `opt`, the same for the tuple in an optional or a response. -/
  | lacks (opt : Bool) (field : String)
  /-- It is an error or `none`, or ends the function with one. -/
  | fails
  /-- It has no value: it ends the function with an error or `none`. -/
  | ends
deriving DecidableEq

/-- Is the goal reached when the function ends with an error or `none`, whatever it has changed? -/
def Goal.mayEnd : Goal → Bool
  | .fails | .ends => true
  | _ => false
/-- Is it reached by an error or `none` that has changed nothing? -/
def Goal.mayRefuse : Goal → Bool
  | .fails | .absent | .lacks .. => true
  | _ => false

/-- Does a value that is written out reach the goal? -/
def Goal.lit : Goal → Value → Bool
  | .no, .bool false | .fails, .err _ | .fails, .none | .absent, .none | .lacks .., .none => true
  | _, _ => false

section
variable (w : World) (closed : Bool) (G : Guard)

/-- The expression changes nothing, and can end the function only with an error or `none`. -/
def Expr.onlyReads (self : Principal) (e : Expr) : Bool :=
  e.inside w (fun _ => closed) [] (callInside w { cells := [], closedWorld := closed } 30) self [] && e.returnsErr

/-- The data variable that the expression reads, perhaps through a name. -/
def Expr.reads (N : Names) : Expr → Option String
  | .op (.varGet n) [] => some n
  | .var n => N.holds.lookup n
  | _ => none

/-- A key that is written out where it is used. -/
def Expr.isPlainKey (self : Principal) (N : Names) : Expr → Bool
  | .op (.varGet n) [] => decide (.var self n ∈ G.keys)
  | .op (.get f) [e] => match e.reads N with
    | some n => decide (.field self n f ∈ G.keys)
    | none => false
  | .lit (.principal p) => decide (.address p ∈ G.keys)
  | .asSelf (.op .txSender []) | .op .currentContract [] => decide (.address self ∈ G.keys)
  | _ => false

/-- A key, perhaps through a name, or a function that does nothing but return it. -/
def Expr.isKey (self : Principal) (N : Names) (e : Expr) : Bool :=
  let returns (p : Principal) (f : String) := match w.find p f with
    | some fd => fd.body.isPlainKey G p {}
    | none => false
  match e with
  | .var n => N.others.contains n
  | .call f [] => returns self f
  | .callContract p f [] => returns p f
  | e => e.isPlainKey G self N

/-- The address is compared with a key. -/
def comparesKey (self : Principal) (N : Names) : Op → List Expr → Bool
  | .isEq, [a, b] => (a.isWho N && b.isKey w G self N) || (a.isKey w G self N && b.isWho N)
  | _, _ => false

/-- A map's key that is the address, or a tuple with it. -/
def Expr.isMapKey (self : Principal) (N : Names) : Expr → Bool
  | .tuple ns es => es.all (·.onlyReads w closed self) && decide (ns.length = es.length ∧ ns.Nodup) && es.any (·.isWho N)
  | a => a.isWho N

/-- The entry for the address in a map where one of the guard's keys asks for `true`. -/
def Expr.readsFlag (self : Principal) (N : Names) : Expr → Bool
  | .op (.mapGet m _) [a] => a.isMapKey w closed self N && decide (.flag self m ∈ G.keys)
  | _ => false

def Expr.isSomeTrue : Expr → Bool
  | .lit (.some (.bool true)) | .op .mkSome [.lit (.bool true)] => true
  | _ => false

/-- The address is looked up in one of the guard's lists or maps. -/
def looksUp (self : Principal) (N : Names) : Op → List Expr → Bool
  | .pure .indexOf, [l, a] => a.isWho N && match l.reads N with
    | some n => decide (.listed self n ∈ G.keys)
    | none => false
  | .mapGet m _, [a] => a.isMapKey w closed self N && decide (.entry self m ∈ G.keys)
  | _, _ => false

/-- One of the guard's checks gets the address. -/
def isCheck (N : Names) (g : Fn) : List Expr → Bool
  | e :: _ => e.isWho N && decide (g ∈ G.checks)
  | [] => false

def Expr.literal : Expr → Option Value
  | .lit v => some v
  | _ => none
/-- A tuple that is written out, whose field `f` is `false`. -/
def Expr.isFalseAt (f : String) : Expr → Bool
  | .lit (.tuple fs) => decide (lookup fs f = some (.bool false))
  | .tuple ns es => match es.mapM (·.literal) with
    | some vs => decide (lookup (mkFields ns vs) f = some (.bool false))
    | none => false
  | _ => false

/-- A switch of the guard's, perhaps through a name. -/
def isOff (self : Principal) (N : Names) (e : Expr) : Bool := match e.reads N with
  | some n => decide (.on self n ∈ G.keys)
  | none => false

/-- What is claimed of a function: the goal, the function, what is known of the sender and the caller, and which arguments are the
address. -/
abbrev Claims := Goal → Principal → String → Names → List Bool → Bool

mutual
/-- The expression reaches the goal, for an address that the guard doesn't let through. `sub` says which functions do. -/
def Expr.stops (sub : Claims) (self : Principal) (k : Goal) (N : Names) : Expr → Bool
  | .lit v => k.lit v
  | .var n => decide (k = .no) && isOff G self N (.var n)
  | .ret e => k.mayEnd && e.isErr
  | .op o es => (decide (k = .no) && comparesKey w G self N o es) || (decide (k = .fails) && (Expr.op o es).isErr) ||
      (k.mayEnd && argsEnd sub self N es) || (k.mayRefuse && looksUp w closed G self N o es) || opStops sub self k N o es
  | .tryE e => k.mayEnd && e.stops sub self .fails N
  | .unwrapE a b => k.mayEnd && (a.stops sub self .ends N || (a.stops sub self .fails N && b.isErr)) || match k with
    | .lacks false f => b.isErr && a.stops sub self (.lacks true f) N
    | _ => false
  | .let1 n a b => (k.mayEnd && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n (a.isWho N) (a.isKey w G self N) (a.reads N)))
  | .seq a b => (k.mayEnd && a.stops sub self .ends N) || (a.onlyReads w closed self && b.stops sub self k N)
  | .ite a b c => (k.mayEnd && a.stops sub self .ends N) || (a.stops sub self .no N && c.stops sub self k N) ||
      (a.onlyReads w closed self && b.stops sub self k N && c.stops sub self k N)
  | .matchOpt a n b c => (k.mayEnd && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n false) && c.stops sub self k N)
  | .matchRes a n b m c => (k.mayEnd && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n false) && c.stops sub self k (N.bind m false))
  | .call f es => (k.mayEnd && argsEnd sub self N es) || (es.all (·.onlyReads w closed self) &&
      ((decide (k = .fails) && isCheck G N (self, f) es) || (decide (k ≠ .ends) && sub k self f N (es.map (·.isWho N)))))
  | .callContract p f es => (k.mayEnd && argsEnd sub self N es) || (es.all (·.onlyReads w closed self) &&
      ((decide (k = .fails) && isCheck G N (p, f) es) ||
        (decide (k ≠ .ends) && sub k p f { N with caller := false } (es.map (·.isWho N)))))
  | _ => false
/-- A built-in that asks whether something is there, and it isn't, or whether it is `true`. -/
def opStops (sub : Claims) (self : Principal) (k : Goal) (N : Names) : Op → List Expr → Bool
  | .isSome, [e] => decide (k = .no) && e.stops sub self .absent N
  | .varGet n, [] => decide (k = .no) && isOff G self N (.op (.varGet n) [])
  | .mapGet m _, [a] => match k with
    | .lacks true f => a.isMapKey w closed self N && decide (.entryField self m f ∈ G.keys)
    | _ => false
  | .defaultTo, [.lit (.bool false), .op (.get f) [e]] => decide (k = .no) && e.stops sub self (.lacks true f) N
  | .defaultTo, [.lit (.bool false), e] => decide (k = .no) && (e.stops sub self .absent N || e.readsFlag w closed G self N)
  | .isEq, [a, b] => decide (k = .no) && ((a.isSomeTrue && b.readsFlag w closed G self N) || (a.readsFlag w closed G self N && b.isSomeTrue))
  | .defaultTo, [d, e] => match k with
    | .lacks false f => d.isFalseAt f && e.stops sub self (.lacks true f) N
    | _ => false
  | .get f, [e] => (decide (k = .no) && e.stops sub self (.lacks false f) N) || (k.mayRefuse && e.stops sub self .absent N)
  | .unwrapPanic, [e] => (k.mayEnd && e.stops sub self .fails N) || e.stops sub self .absent N || match k with
    | .lacks false f => e.stops sub self (.lacks true f) N
    | _ => false
  | _, _ => false
/-- One of the arguments ends the function. -/
def argsEnd (sub : Claims) (self : Principal) (N : Names) : List Expr → Bool
  | [] => false
  | e :: es => e.stops sub self .ends N || (e.onlyReads w closed self && argsEnd sub self N es)
end

/-- The function reaches the goal, for an address that the guard doesn't let through. Calls are followed `n` deep. -/
def fnStops : (n : Nat) → Claims
  | 0, _, _, _, _, _ => false
  | n + 1, k, p, f, N, bs => match w.find p f with
    | some fd => fd.body.stops w closed G (fnStops n) p k { N with vars := held fd.params bs, others := [], holds := [] }
    | none => false
end

/-- The account that signed the transaction, `tx-sender`, the one that made the call, `contract-caller`, or one of the two. -/
inductive Who where
  | sender | caller | either
deriving DecidableEq, Repr

def Who.names : Who → Names
  | .sender => { sender := true }
  | .caller => { caller := true }
  | .either => { sender := true, caller := true }
/-- The addresses that this stands for. -/
def Who.Is (sender caller : Principal) : Who → Principal → Prop
  | .sender, x => x = sender
  | .caller, x => x = caller
  | .either, x => x = sender ∨ x = caller

/-- Function `f` of contract `p` only succeeds for an address that `G` lets through. -/
def onlyFor (w : World) (p : Principal) (f : String) (who : Who) (G : Guard) (closedWorld : Bool := false) : Bool :=
  match w.find p f with
  | none => false
  | some fd => decide (fd.kind = .pub) &&
    fnStops w closedWorld G 6 .fails p f who.names []

/-- Function `f` of contract `p` cannot succeed unless `g` accepts its caller. -/
def guardedBy (w : World) (p : Principal) (f : String) (g : Fn) (closedWorld : Bool := false) : Bool :=
  onlyFor w p f .caller { checks := [g] } closedWorld

/-! ## Why that is enough -/

/-- An early return, if this is one, is an error or `none`. -/
def Out.ReturnsErr {α : Type} : Out α → Prop
  | .ret v _ => v.Refusal
  | _ => True

theorem Fit.close_returnsErr {r : Out Value} {s : State} (k : Fit) (h : r.ReturnsErr) : (k.close r s).ReturnsErr := by
  cases k with
  | declared => exact h
  | fits t => cases r <;> first
    | exact h
    | (show Out.ReturnsErr (if _ then _ else _); split <;> trivial)
  | _ => trivial

/-- The run has no value: it was cut short, or ended the function with an error or `none`. -/
def Out.Ends {α : Type} : Out α → Prop
  | .ok _ _ => False
  | .ret v _ => v.Refusal
  | _ => True

namespace Out
variable {α β : Type}

theorem ReturnsErr.bind {x : Out α} {f : α → State → Out β} (hx : x.ReturnsErr) (hf : ∀ a s, (f a s).ReturnsErr) : (x.bind f).ReturnsErr := by
  cases x <;> first | exact hf _ _ | exact hx
theorem Ends.bind {x : Out α} {f : α → State → Out β} (hx : x.Ends) : (x.bind f).Ends := by
  cases x <;> first | exact hx.elim | exact hx
theorem Ends.bind' {x : Out α} {f : α → State → Out β} {s : State} (hx : x.ReturnsErr) (hk : x.Keeps [] s)
    (hf : ∀ a t, ChangedOnly [] s t → (f a t).Ends) : (x.bind f).Ends := by
  cases x <;> first | exact hf _ _ hk | exact hx
theorem ReturnsErr.closeAsContract {r : Out Value} {o as t} (h : r.ReturnsErr) : (closeAsContract o as t r).ReturnsErr := by
  cases r <;> simp only [Clarity.closeAsContract] <;> (repeat' split) <;> first | trivial | exact h
end Out

theorem arith_returnsErr {o} : ∀ (vs : List Value) (a : Nat) (s : State), (arith o a vs s).ReturnsErr
  | [], _, _ => trivial
  | v :: vs, a, s => by
    cases v <;> first
      | trivial
      | (rw [arith]
         refine Out.ReturnsErr.bind ?_ fun r t => arith_returnsErr vs r t
         cases o <;> simp only [step] <;> first | trivial | ((repeat' split) <;> trivial))
theorem arithInt_returnsErr {o} : ∀ (vs : List Value) (a : Int) (s : State), (arithInt o a vs s).ReturnsErr
  | [], _, _ => trivial
  | v :: vs, a, s => by
    cases v <;> first
      | trivial
      | (rw [arithInt]
         refine Out.ReturnsErr.bind ?_ fun r t => arithInt_returnsErr vs r t
         cases o <;> simp only [stepInt, fits] <;> first | trivial | ((repeat' split) <;> trivial))
theorem evalOp_returnsErr (ctx : Ctx) (o : Op) (vs : List Value) (s : State) : (evalOp ctx o vs s).ReturnsErr := by
  unfold evalOp
  split
  all_goals try (repeat' split)
  all_goals first | trivial | exact arith_returnsErr _ _ _ | exact arithInt_returnsErr _ _ _

theorem isErr_eval {h ctx env} {e : Expr} (he : e.isErr = true) (s : State) : ∃ v, eval h ctx env e s = .ok (.err v) s := by
  unfold Expr.isErr at he
  split at he
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd he Bool.false_ne_true

/-- A call never lets an early return out. -/
def HandlerCloses (h : Caller) : Prop := ∀ inter ctx p f args s, (h inter ctx p f args s).ReturnsErr

section
variable {h : Caller} {fit : TraitId → Principal → String → Fit} (hh : HandlerCloses h)
include hh
theorem foldVals_returnsErr (ctx : Ctx) (f : String) : ∀ (vs : List Value) (a : Value) (s : State), (foldVals h ctx f vs a s).ReturnsErr
  | [], _, _ => trivial
  | _ :: vs, _, _ => (hh ..).bind fun a t => foldVals_returnsErr ctx f vs a t
theorem mapVals_returnsErr (ctx : Ctx) (f : String) : ∀ (rows : List (List Value)) (s : State), (mapVals h ctx f rows s).ReturnsErr
  | [], _ => trivial
  | _ :: rows, _ => (hh ..).bind fun _ t => (mapVals_returnsErr ctx f rows t).bind fun _ _ => trivial
theorem filterVals_returnsErr (ctx : Ctx) (f : String) : ∀ (vs : List Value) (s : State), (filterVals h ctx f vs s).ReturnsErr
  | [], _ => trivial
  | _ :: vs, _ => (hh ..).bind fun _ t => by
      split
      · exact (filterVals_returnsErr ctx f vs t).bind fun _ _ => trivial
      · trivial

set_option linter.unusedSectionVars false in
mutual
theorem eval_returnsErr (ctx : Ctx) (env : List (String × Value)) : ∀ (e : Expr) (s : State),
    e.returnsErr = true → (eval ⟨h, fit⟩ ctx env e s).ReturnsErr
  | .lit _, _, _ => trivial
  | .var n, s, _ => by rw [eval]; split <;> trivial
  | .let1 n a b, s, hi | .seq a b, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    exact (eval_returnsErr ctx env a s hi.1).bind fun v t => eval_returnsErr ctx _ b t hi.2
  | .ite a b c, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (eval_returnsErr ctx env a s hi.1.1).bind fun v t => ?_
    split
    · split
      · exact eval_returnsErr ctx _ b t hi.1.2
      · exact eval_returnsErr ctx _ c t hi.2
    · trivial
  | .ret a, s, hi => by
    simp only [Expr.returnsErr] at hi
    obtain ⟨v, hv⟩ := isErr_eval (h := ⟨h, fit⟩) (ctx := ctx) (env := env) hi s
    rw [eval, hv]; first | exact .inr ⟨_, rfl⟩ | exact .inl rfl
  | .op o es, s, hi => by
    simp only [Expr.returnsErr] at hi
    exact (evalArgs_returnsErr ctx env es s hi).bind fun v t => evalOp_returnsErr ..
  | .tuple ns es, s, hi => by
    simp only [Expr.returnsErr] at hi
    exact (evalArgs_returnsErr ctx env es s hi).bind fun v t => trivial
  | .tryE a, s, hi => by
    simp only [Expr.returnsErr] at hi
    refine (eval_returnsErr ctx env a s hi).bind fun v t => ?_
    split <;> first | trivial | first | exact .inr ⟨_, rfl⟩ | exact .inl rfl
  | .unwrapE a b, s, hi | .unwrapErrE a b, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (eval_returnsErr ctx env a s hi.1).bind fun v t => ?_
    obtain ⟨u, hu⟩ := isErr_eval (h := ⟨h, fit⟩) (ctx := ctx) (env := env) hi.2 t
    rw [hu]; simp only [Out.bind]
    split <;> first | trivial | exact .inr ⟨_, rfl⟩ | exact .inl rfl
  | .matchOpt a n b c, s, hi | .matchRes a n b m c, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (eval_returnsErr ctx env a s hi.1.1).bind fun v t => ?_
    split <;> first | exact eval_returnsErr ctx _ b t hi.1.2 | exact eval_returnsErr ctx _ c t hi.2 | trivial
  | .call f es, s, hi | .callContract p f es, s, hi => by
    simp only [Expr.returnsErr] at hi
    exact (evalArgs_returnsErr ctx env es s hi).bind fun v t => hh ..
  | .callTrait x _ f es, s, hi => by
    simp only [Expr.returnsErr] at hi
    rw [eval]; split
    · refine (evalArgs_returnsErr ctx env es s hi).bind fun v t => ?_
      split
      · trivial
      · exact Fit.close_returnsErr _ (hh ..)
    · trivial
  | .asContract ks es b, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (evalArgs_returnsErr ctx env es s hi.1).bind fun v t => ?_
    split
    · exact (eval_returnsErr _ env b _ hi.2).closeAsContract
    · trivial
  | .fold f a b, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (eval_returnsErr ctx env a s hi.1).bind fun l t => (eval_returnsErr ctx env b t hi.2).bind fun i u => ?_
    split
    · exact foldVals_returnsErr hh ctx f _ _ _
    · trivial
  | .map f es, s, hi => by
    simp only [Expr.returnsErr] at hi
    refine (evalArgs_returnsErr ctx env es s hi).bind fun l t => ?_
    split
    · exact (mapVals_returnsErr hh ctx f _ _).bind fun _ _ => trivial
    · trivial
  | .filter f a, s, hi => by
    simp only [Expr.returnsErr] at hi
    refine (eval_returnsErr ctx env a s hi).bind fun l t => ?_
    split
    · exact (filterVals_returnsErr hh ctx f _ _).bind fun _ _ => trivial
    · trivial
  | .restrict o ks es b, s, hi => by
    simp only [Expr.returnsErr, Bool.and_eq_true] at hi
    refine (eval_returnsErr ctx env o s hi.1.1).bind fun p u => (evalArgs_returnsErr ctx env es u hi.1.2).bind fun v t => ?_
    split
    · exact (eval_returnsErr _ env b _ hi.2).closeAsContract
    · trivial
  | .asSelf b, s, hi => by
    rw [Expr.returnsErr] at hi
    exact eval_returnsErr _ env b s hi
theorem evalArgs_returnsErr (ctx : Ctx) (env : List (String × Value)) : ∀ (es : List Expr) (s : State),
    returnsErrAll es = true → (evalArgs ⟨h, fit⟩ ctx env es s).ReturnsErr
  | [], _, _ => trivial
  | e :: es, s, hi => by
    simp only [returnsErrAll, Bool.and_eq_true] at hi
    exact (eval_returnsErr ctx env e s hi.1).bind fun _ t => (evalArgs_returnsErr ctx env es t hi.2).bind fun _ _ => trivial
end
end

unseal callN in
theorem callN_closes (w : World) (d : Nat) : HandlerCloses (callN w d) := by
  intro inter ctx p f args s
  cases d with
  | zero => trivial
  | succ d =>
    show Out.ReturnsErr (match w.find p f with | none => _ | some fd => _)
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · split
          case isFalse => trivial
          rename_i fd _ _ _ _ _ _
          generalize eval _ _ _ _ _ = r
          cases r <;> cases fd.kind <;> simp only [closeCall, finish] <;> first | trivial | (split <;> trivial)

/-- `g` refuses this caller, in every state that agrees with `s`. -/
def Refuses (w : World) (g : Fn) (caller : Principal) (s : State) : Prop :=
  ∀ d inter ctx rest t, inter = true ∨ ctx.self = g.1 → ChangedOnly [] s t →
    (callN w d inter ctx g.1 g.2 (.principal caller :: rest) t).Fails

/-- `G` lets none of these addresses through, in state `s`. -/
structure Guard.Stops (w : World) (G : Guard) (X : Principal → Prop) (s : State) : Prop where
  keys : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s x
  checks : ∀ g ∈ G.checks, ∀ x, X x → Refuses w g x s := by simp

/-- What the proofs need: the guard stops `X`, which isn't empty, and there are no others if the check was for a closed world. -/
structure Guard.Blocks (w ow : World) (closed : Bool) (G : Guard) (X : Principal → Prop) (s : State) : Prop extends G.Stops (w ++ ow) X s where
  any : ∃ x, X x
  alone : closed = true → ow = []

/-- What the goal `lacks` rules out: a tuple with `true` in the field, or for `opt` one in `some` or `ok`, and any tuple that isn't in one. -/
def Value.TrueAt (f : String) : Bool → Value → Prop
  | true, .tuple _ => True
  | false, .tuple fs => lookup fs f = Option.some (.bool true)
  | true, .some (.tuple fs) | true, .ok (.tuple fs) => lookup fs f = Option.some (.bool true)
  | _, _ => False
theorem Value.not_trueAt_inner {f : String} {v : Value} : (¬ (Value.some v).TrueAt f true → ¬ v.TrueAt f false) ∧ (¬ (Value.ok v).TrueAt f true → ¬ v.TrueAt f false) := by
  cases v <;> exact ⟨id, id⟩
theorem Value.Refusal.not_trueAt {v : Value} (h : v.Refusal) (f : String) (opt : Bool) : ¬ v.TrueAt f opt := by
  rcases h with rfl | ⟨_, rfl⟩ <;> cases opt <;> exact id

/-- What each goal says of a run that started in a state that agrees with `s0`. -/
def Out.Reaches (s0 : State) : Goal → Out Value → Prop
  | .no, .ok v t => v ≠ .bool true ∧ ChangedOnly [] s0 t
  | .no, .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
  | .absent, .ok v t | .absent, .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
  | .lacks opt f, .ok v t => ¬ v.TrueAt f opt ∧ ChangedOnly [] s0 t
  | .lacks .., .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
  | .no, _ | .absent, _ | .lacks .., _ => True
  | .fails, r => r.Fails
  | .ends, r => r.Ends

/-- A value is one of the addresses `X`. -/
def Value.Is (X : Principal → Prop) (v : Value) : Prop := ∃ x, X x ∧ v = .principal x

/-- The expressions that `N` names are addresses of `X`, and the others are not. -/
structure Names.Good (N : Names) (s0 : State) (ctx : Ctx) (env : List (String × Value)) (X : Principal → Prop) : Prop where
  sender : N.sender = true → X ctx.sender
  caller : N.caller = true → X ctx.caller
  vars : ∀ n ∈ N.vars, ∃ v, lookup env n = some v ∧ v.Is X
  others : ∀ n ∈ N.others, ∃ v, lookup env n = some v ∧ ¬ v.Is X
  holds : ∀ n v, N.holds.lookup n = some v → ∃ u, lookup env n = some u ∧ s0.var ctx.self v = some u

/-- The arguments that the list marks are addresses of `X`. -/
def Marked (X : Principal → Prop) : List Bool → List Value → Prop
  | b :: bs, v :: vs => (b = true → v.Is X) ∧ Marked X bs vs
  | _, _ => True

section
variable {w ow : World} {closed : Bool} {G : Guard} {d : Nat} {ctx : Ctx} {s0 : State} {X : Principal → Prop} {N : Names}
  {env : List (String × Value)}

theorem Names.put_mem {l : List String} {n m : String} {b : Bool} (h : m ∈ put l n b) : (m = n ∧ b = true) ∨ (m ≠ n ∧ m ∈ l) := by
  unfold put at h
  cases b with
  | true => rcases List.mem_cons.mp h with h | h <;> by_cases e : m = n <;> simp_all
  | false => simp at h; exact .inr ⟨h.2, h.1⟩

theorem Names.Good.bind (h : N.Good s0 ctx env X) (n : String) {b o : Bool} {r : Option String} {v : Value} (hb : b = true → v.Is X)
    (ho : o = true → ¬ v.Is X) (hr : ∀ m, r = some m → s0.var ctx.self m = some v) : (N.bind n b o r).Good s0 ctx ((n, v) :: env) X := by
  refine ⟨h.sender, h.caller, fun m hm => ?_, fun m hm => ?_, fun m u hm => ?_⟩ <;> rw [lookup]
  · rcases Names.put_mem hm with ⟨rfl, e⟩ | ⟨hne, hm⟩
    · exact ⟨v, ite_eq_left rfl, hb e⟩
    · rw [ite_eq_right hne]; exact h.vars m hm
  · rcases Names.put_mem hm with ⟨rfl, e⟩ | ⟨hne, hm⟩
    · exact ⟨v, ite_eq_left rfl, ho e⟩
    · rw [ite_eq_right hne]; exact h.others m hm
  · have old (hm : (N.holds.filter (·.1 ≠ n)).lookup m = some u) : m ≠ n ∧ N.holds.lookup m = some u := by
      revert hm
      induction N.holds with
      | nil => exact nofun
      | cons a l ih =>
        rw [List.filter_cons]
        by_cases e : a.1 = n
        · simp only [e, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false]
          intro hm
          have := ih hm
          refine ⟨this.1, ?_⟩
          obtain ⟨a1, a2⟩ := a
          rw [List.lookup_cons]
          simp only at e
          rw [show (m == a1) = false from beq_eq_false_iff_ne.mpr (e ▸ this.1)]
          exact this.2
        · simp only [ne_eq, e, not_false_eq_true, decide_true, ite_true]
          obtain ⟨a1, a2⟩ := a
          rw [List.lookup_cons, List.lookup_cons]
          cases hq : m == a1 with
          | true => exact fun hm => ⟨by rw [eq_of_beq hq]; exact e, hm⟩
          | false => exact ih
    cases r with
    | none =>
      have ⟨hne, hm⟩ := old hm
      rw [ite_eq_right hne]; exact h.holds m u hm
    | some q =>
      simp only [Names.bind, Option.map_some, Option.toList_some, List.singleton_append, List.lookup_cons] at hm
      cases hq : m == n with
      | true =>
        rw [hq] at hm; cases hm
        exact ⟨v, ite_eq_left (eq_of_beq hq), hr _ rfl⟩
      | false =>
        rw [hq] at hm
        have ⟨hne, hm⟩ := old hm
        rw [ite_eq_right hne]; exact h.holds m u hm

theorem held_good : ∀ {ns : List String} {bs : List Bool} {vs : List Value} {env}, bindParams ns vs = some env → Marked X bs vs →
    ∀ n ∈ held ns bs, ∃ v, lookup env n = some v ∧ v.Is X
  | [], _, _, _, _, _, _, hn => by simp [held] at hn
  | _ :: _, [], _, _, _, _, _, hn => by simp [held] at hn
  | m :: ns, b :: bs, [], _, he, _, _, _ => by simp [bindParams] at he
  | m :: ns, b :: bs, v :: vs, env, he, hm, n, hn => by
    simp only [bindParams, Option.map_eq_some_iff] at he
    obtain ⟨rest, hr, rfl⟩ := he
    have ih := held_good hr hm.2
    rw [held] at hn
    rw [lookup]
    split
    · subst_vars
      cases b with
      | true => exact ⟨v, rfl, hm.1 rfl⟩
      | false => simp at hn
    · rename_i hne
      refine ih n ?_
      cases b with
      | true => simpa [hne] using hn
      | false => exact (List.mem_filter.mp hn).1

theorem who_eval {h : Handler} (hN : N.Good s0 ctx env X) {e : Expr} (he : e.isWho N = true) (s : State) :
    ∃ x, X x ∧ eval h ctx env e s = .ok (.principal x) s := by
  unfold Expr.isWho at he
  split at he
  · obtain ⟨_, hv, x, hx, rfl⟩ := hN.vars _ (by simpa using he)
    exact ⟨x, hx, by rw [eval, hv]⟩
  · exact ⟨_, hN.sender he, rfl⟩
  · exact ⟨_, hN.caller he, rfl⟩
  · exact absurd he Bool.false_ne_true

/-- An expression that reads a data variable gives what it holds, or gets stuck. -/
theorem reads_eval {h : Handler} (hN : N.Good s0 ctx env X) {e : Expr} {n : String} (he : e.reads N = some n) {s : State}
    (hs : ChangedOnly [] s0 s) : (∃ v, s0.var ctx.self n = some v ∧ eval h ctx env e s = .ok v s) ∨ ∃ r, eval h ctx env e s = .stuck r := by
  unfold Expr.reads at he
  split at he
  · cases he
    simp only [eval, evalArgs, Out.bind, evalOp, hs.var _ _ List.not_mem_nil]
    cases s0.var ctx.self n with
    | none => exact .inr ⟨_, rfl⟩
    | some v => exact .inl ⟨v, rfl, rfl⟩
  · obtain ⟨u, h1, h2⟩ := hN.holds _ _ he
    exact .inl ⟨u, h2, by rw [eval, h1]⟩
  · cases he

/-- A run that gives something else than an address of `X` and changes nothing, or is cut short. -/
def Out.IsNot (X : Principal → Prop) (s : State) : Out Value → Prop
  | .ok v t => ¬ v.Is X ∧ t = s
  | .ret _ _ => False
  | _ => True

theorem plainKey_eval {h : Handler} (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) (hN : N.Good s0 ctx env X) {e : Expr}
    (he : e.isPlainKey G ctx.self N = true) {s : State} (hs : ChangedOnly [] s0 s) : (eval h ctx env e s).IsNot X s := by
  unfold Expr.isPlainKey at he
  split at he
  · rename_i n
    have := hG _ (of_decide_eq_true he)
    rcases reads_eval (h := h) hN (e := .op (.varGet n) []) rfl hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> rw [e]
    · exact ⟨fun ⟨x, hx, e⟩ => this x hx (by rw [Key.Admits, hv, e]), rfl⟩
    · trivial
  · rename_i f a
    split at he
    · rename_i n hn
      have := hG _ (of_decide_eq_true he)
      simp only [eval, evalArgs]
      rcases reads_eval (h := h) hN hn hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> rw [e]
      · simp only [Out.bind]
        cases v <;> try trivial
        case tuple fs =>
          simp only [evalOp]
          cases hf : lookup fs f with
          | none => trivial
          | some u => exact ⟨fun ⟨x, hx, e⟩ => this x hx ⟨fs, hv, by rw [hf, e]⟩, rfl⟩
        case some v =>
          cases v <;> try trivial
          case tuple fs =>
            simp only [evalOp]
            cases hf : lookup fs f with
            | none => trivial
            | some u => exact ⟨fun ⟨_, _, e⟩ => (by cases e), rfl⟩
        case none => exact ⟨fun ⟨_, _, e⟩ => (by cases e), rfl⟩
      · trivial
    · exact absurd he Bool.false_ne_true
  · have := hG _ (of_decide_eq_true he)
    exact ⟨fun ⟨x, hx, e⟩ => this x hx (by cases e; rfl), rfl⟩
  · have := hG _ (of_decide_eq_true he)
    exact ⟨fun ⟨x, hx, e⟩ => this x hx (by cases e; rfl), rfl⟩
  · have := hG _ (of_decide_eq_true he)
    exact ⟨fun ⟨x, hx, e⟩ => this x hx (by cases e; rfl), rfl⟩
  · exact absurd he Bool.false_ne_true

unseal callN in
theorem returnsKey_eval (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) {p : Principal} {f : String} {inter : Bool} (hi : inter = true ∨ ctx.self = p)
    (he : (match w.find p f with | some fd => fd.body.isPlainKey G p {} | none => false) = true) {s : State} (hs : ChangedOnly [] s0 s) :
    (callN (w ++ ow) d inter ctx p f [] s).IsNot X s := by
  cases d with
  | zero => trivial
  | succ d =>
    show Out.IsNot X s (match (w ++ ow).find p f with | none => _ | some fd => _)
    split at he
    · rename_i fd hfd
      simp only [find_append hfd]
      split
      · trivial
      · split
        · trivial
        · split
          case isFalse => trivial
          rename_i env _ _
          have hc : (callee inter ctx p).self = p := by
            unfold callee; split
            · rfl
            · exact hi.resolve_left ‹_›
          have r := plainKey_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) (ctx := callee inter ctx p) (env := env) hG (N := {}) ⟨nofun, nofun, nofun, nofun, nofun⟩ (by rw [hc]; exact he) hs
          revert r
          cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ (callee inter ctx p) env fd.body s with
          | ok v t =>
            rintro ⟨hv, rfl⟩
            cases fd.kind with
            | priv | readOnly => exact ⟨hv, rfl⟩
            | pub => cases v <;> first | trivial | exact ⟨fun ⟨_, _, e⟩ => (by cases e), rfl⟩
          | ret v t => exact False.elim
          | abort | stuck => exact fun _ => trivial
    · exact absurd he Bool.false_ne_true

theorem key_eval (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) (hN : N.Good s0 ctx env X) {e : Expr} (he : e.isKey w G ctx.self N = true)
    {s : State} (hs : ChangedOnly [] s0 s) : (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s).IsNot X s := by
  unfold Expr.isKey at he
  simp only at he
  split at he
  · obtain ⟨v, hv, hx⟩ := hN.others _ (by simpa using he)
    rw [eval, hv]; exact ⟨hx, rfl⟩
  · rw [eval]; exact returnsKey_eval hG (.inr rfl) he hs
  · rw [eval]; exact returnsKey_eval hG (.inl rfl) he hs
  · exact plainKey_eval hG hN he hs

theorem compares_no (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) (hN : N.Good s0 ctx env X) {o : Op}
    {es : List Expr} (he : comparesKey w G ctx.self N o es = true) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env (.op o es) s).Reaches s0 .no := by
  unfold comparesKey at he
  split at he
  · rename_i a b
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    simp only [evalArgs]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN h1 s
      rw [e]
      simp only [Out.bind]
      have r := key_eval (ow := ow) (d := d) hG hN h2 hs
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env b s with
      | ok v t => rintro ⟨hv, rfl⟩; exact ⟨by simp [allEq, show ¬ Value.principal x = v from fun e => hv ⟨x, hx, e.symm⟩], hs⟩
      | ret => exact False.elim
      | abort | stuck => exact fun _ => trivial
    · have r := key_eval (ow := ow) (d := d) hG hN h1 hs
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
      | ok v t =>
        rintro ⟨hv, rfl⟩
        simp only [Out.bind]
        obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN h2 t
        rw [e]
        exact ⟨by simp [allEq, show ¬ v = Value.principal x from fun e => hv ⟨x, hx, e⟩], hs⟩
      | ret => exact False.elim
      | abort | stuck => exact fun _ => trivial
  · exact absurd he Bool.false_ne_true

theorem onlyReads_run (hc : closed = true → ow = []) {e : Expr} (he : e.onlyReads w closed ctx.self = true) (env) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s).ReturnsErr ∧ (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s).Keeps [] s0 := by
  simp only [Expr.onlyReads, Bool.and_eq_true] at he
  refine ⟨eval_returnsErr (callN_closes (w ++ ow) d) ctx env e s he.2, ?_⟩
  have hi : e.inside (w ++ ow) (fun _ => closed) [] (callInside (w ++ ow) { cells := [], closedWorld := closed } 30) ctx.self [] = true := by
    cases closed with
    | true => rw [hc rfl, List.append_nil]; exact he.1
    | false => exact Expr.inside_mono (callInside_append rfl 30) _ _ he.1
  exact eval_leaves (.changedOnly []) (callN_leaves (l := { cells := [], closedWorld := closed }) (.changedOnly []) (fun _ _ h => absurd h (by simp)) 30 d)
    (C := (·.Outside [])) (fun _ _ => ⟨by simp, by simp, by simp⟩) (fun _ _ _ h hp => absurd (callInside_ids h) hp) ctx ⟨by simp, by simp, by simp⟩ [] env
    (by intro n v h; simp [lookup] at h) e s hi hs

/-- After something that only reads. -/
theorem Out.Reaches.after {α : Type} {k : Goal} {r : Out α} {f : α → State → Out Value} (hr : r.ReturnsErr) (hk : r.Keeps [] s0)
    (hf : ∀ a t, r = .ok a t → ChangedOnly [] s0 t → (f a t).Reaches s0 k) : (r.bind f).Reaches s0 k := by
  cases r with
  | ok a t => exact hf a t rfl hk
  | ret v t => cases k <;> first | exact ⟨hr, hk⟩ | exact hr
  | abort | stuck => cases k <;> trivial

/-- After something that ends the function. -/
theorem Out.Reaches.ended {α : Type} {k : Goal} {r : Out α} {f : α → State → Out Value} (hk : k.mayEnd = true) (hr : r.Ends) :
    (r.bind f).Reaches s0 k := by
  cases r <;> cases k <;> first | exact absurd hk Bool.false_ne_true | exact hr.elim | exact hr | trivial

/-- After a condition that is false. -/
theorem Out.Reaches.no {k : Goal} {r : Out Value} {f g : State → Out Value} (hr : r.Reaches s0 .no)
    (hg : ∀ t, ChangedOnly [] s0 t → (g t).Reaches s0 k) :
    (r.bind fun v s => match v with
      | .bool b => if b = true then f s else g s
      | _ => .stuck (.illTyped "condition")).Reaches s0 k := by
  cases r with
  | ok v t =>
    obtain ⟨hv, ht⟩ := hr
    cases v with
    | bool b => cases b with
      | false => exact hg t ht
      | true => exact absurd rfl hv
    | _ => cases k <;> trivial
  | ret v t => cases k <;> first | exact hr | exact hr.1
  | abort | stuck => cases k <;> trivial

theorem try_ends {r : Out Value} (hr : r.Fails) : (r.bind fun v s => match v with
    | .ok v => .ok v s
    | .some v => .ok v s
    | .err v => .ret (.err v) s
    | .none => .ret .none s
    | _ => .stuck (.illTyped "try!") : Out Value).Ends := by
  cases r with
  | ok v t => rcases hr with rfl | ⟨e, rfl⟩ <;> simp [Out.bind, Out.Ends, Value.Refusal]
  | ret v t => exact hr
  | abort | stuck => trivial

theorem Out.Reaches.refused {k : Goal} {r : Out Value} (hk : k.mayRefuse = true) (h : r.Reaches s0 .absent) : r.Reaches s0 k := by
  cases r <;> cases k <;> first | exact ⟨h.1.not_trueAt _ _, h.2⟩ | exact absurd hk Bool.false_ne_true | exact h | exact h.1 | trivial

theorem Out.Ends.reaches {k : Goal} {r : Out Value} (hk : k.mayEnd = true) (h : r.Ends) : r.Reaches s0 k := by
  cases r <;> cases k <;> first | exact absurd hk Bool.false_ne_true | exact h.elim | exact h | trivial

/-- Arguments that only read, and which of them are the address. -/
theorem args_run (hc : closed = true → ow = []) (hN : N.Good s0 ctx env X) : ∀ (es : List Expr) (s : State), es.all (·.onlyReads w closed ctx.self) = true →
    ChangedOnly [] s0 s → (evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s).ReturnsErr ∧ (evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s).Keeps [] s0 ∧
      ∀ vs t, evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s = .ok vs t → Marked X (es.map (·.isWho N)) vs
  | [], _, _, hs => ⟨trivial, hs, fun _ _ _ => trivial⟩
  | e :: es, s, he, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    have a := onlyReads_run (ow := ow) (d := d) hc he.1 env hs
    have o (h : e.isWho N = true) := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN h s
    rw [evalArgs]
    revert a o; cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
    | ok v t =>
      intro a o
      have b := args_run hc hN es t he.2 a.2
      revert b
      simp only [Out.bind]
      cases evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es t with
      | ok vs u =>
        rintro ⟨b1, b2, b3⟩
        refine ⟨b1, b2, fun vs' u' h => ?_⟩
        cases h
        exact ⟨fun h => by obtain ⟨x, hx, e⟩ := o h; cases e; exact ⟨x, hx, rfl⟩, b3 _ _ rfl⟩
      | ret | abort | stuck => exact fun b => ⟨b.1, b.2.1, fun _ _ h => by cases h⟩
    | ret | abort | stuck => exact fun a _ => ⟨a.1, a.2, fun _ _ h => by cases h⟩

/-- What `sub` claims is true. -/
def Claims.True (w ow : World) (X : Principal → Prop) (s0 : State) (sub : Claims) : Prop :=
  ∀ k p f N bs, sub k p f N bs = true → k ≠ .ends → ∀ d inter ctx args t, inter = true ∨ ctx.self = p →
    (N.sender = true → X ctx.sender) → (N.caller = true → X (callee inter ctx p).caller) → Marked X bs args → ChangedOnly [] s0 t →
    (callN (w ++ ow) d inter ctx p f args t).Reaches s0 k

theorem check_fails (hG : G.Blocks w ow closed X s0) {g : Fn} {inter : Bool} {es : List Expr} (hc : isCheck G N g es = true)
    (hi : inter = true ∨ ctx.self = g.1) {vs : List Value} {s t : State} (hN : N.Good s0 ctx env X)
    (hv : evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s = .ok vs t) (ht : ChangedOnly [] s0 t) :
    (callN (w ++ ow) d inter ctx g.1 g.2 vs t).Fails := by
  unfold isCheck at hc
  split at hc
  · rename_i e es
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN hc.1 s
    rw [evalArgs, e] at hv
    simp only [Out.bind] at hv
    revert hv
    cases evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s with
    | ok us u => intro hv; cases hv; exact hG.checks g hc.2 x hx d inter ctx us _ hi ht
    | ret | abort | stuck => exact fun hv => by cases hv
  · exact absurd hc Bool.false_ne_true

theorem isErr_reaches {h : Handler} {e : Expr} (he : e.isErr = true) (s : State) : (eval h ctx env e s).Fails := by
  obtain ⟨v, hv⟩ := isErr_eval (h := h) (ctx := ctx) (env := env) he s
  rw [hv]; exact .inr ⟨_, rfl⟩

theorem findIdx_none {x : Principal} {l : List Value} (h : Value.principal x ∉ l) : l.findIdx? (fun y => decide (y = .principal x)) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  exact decide_eq_false fun e => h (e ▸ hy)

theorem mem_insertField (n : String) (v : Value) : ∀ l : List (String × Value), (n, v) ∈ insertField n v l
  | [] => by simp [insertField]
  | (m, u) :: l => by
    rw [insertField]; split
    · simp
    · split <;> simp [mem_insertField n v l]
theorem insertField_mem {n m : String} {v u : Value} (h : m ≠ n) : ∀ {l : List (String × Value)}, (m, u) ∈ l → (m, u) ∈ insertField n v l
  | (a, b) :: l, hl => by
    rw [insertField]
    rcases List.mem_cons.mp hl with e | hl
    · cases e; rw [ite_eq_right (Ne.symm h)]; split <;> simp
    · split
      · simp [hl]
      · split
        · simp [hl]
        · exact List.mem_cons_of_mem _ (insertField_mem h hl)

/-- A tuple with a field that is marked as the address. -/
theorem marked_field : ∀ {ns : List String} {es : List Expr} {vs : List Value}, ns.length = es.length → es.length = vs.length → ns.Nodup →
    es.any (·.isWho N) = true → Marked X (es.map (·.isWho N)) vs → ∃ n x, X x ∧ n ∈ ns ∧ (n, .principal x) ∈ mkFields ns vs
  | [], [], _, _, _, _, h, _ => by simp at h
  | n :: ns, e :: es, v :: vs, hl, hv, hn, hw, hm => by
    simp only [List.any_cons, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := hm.1 hw
      exact ⟨n, x, hx, by simp, mem_insertField ..⟩
    · have ⟨m, x, hx, hm1, hm2⟩ := marked_field (by simpa using hl) (by simpa using hv) (List.nodup_cons.mp hn).2 hw hm.2
      exact ⟨m, x, hx, by simp [hm1], insertField_mem (fun e => (List.nodup_cons.mp hn).1 (by rw [← e]; exact hm1)) hm2⟩

theorem mapKey_run (hc : closed = true → ow = []) (hN : N.Good s0 ctx env X) {a : Expr} (he : a.isMapKey w closed ctx.self N = true) {s : State} (hs : ChangedOnly [] s0 s) :
    match eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
    | .ok k t => (∃ x, X x ∧ k.names x) ∧ ChangedOnly [] s0 t
    | .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
    | _ => True := by
  unfold Expr.isMapKey at he
  split at he
  · rename_i ns es
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨ha, hl, hn⟩, hw⟩ := he
    have r := args_run (ow := ow) (d := d) hc hN es s ha hs
    simp only [eval]
    revert r
    cases hv : evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s with
    | ok vs u =>
      intro r
      have ⟨n, x, hx, _, hf⟩ := marked_field hl (evalArgs_length es s u vs hv).symm hn hw (r.2.2 vs u rfl)
      exact ⟨⟨x, hx, .inr ⟨_, n, rfl, hf⟩⟩, r.2.1⟩
    | ret v u => exact fun r => ⟨r.1, r.2.1⟩
    | abort | stuck => exact fun _ => trivial
  · obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN he s
    rw [e]; exact ⟨⟨x, hx, .inl rfl⟩, hs⟩

/-- An entry that isn't `true`. -/
theorem readsFlag_run (hc : closed = true → ow = []) (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) (hN : N.Good s0 ctx env X) {e : Expr}
    (he : e.readsFlag w closed G ctx.self N = true) {s : State} (hs : ChangedOnly [] s0 s) :
    match eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
    | .ok v t => v ≠ .some (.bool true) ∧ ChangedOnly [] s0 t
    | .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
    | _ => True := by
  unfold Expr.readsFlag at he
  split at he
  · rename_i m t a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    have r := mapKey_run (ow := ow) (d := d) hc hN he.1 hs
    simp only [eval, evalArgs]
    revert r
    cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
    | ok k u =>
      rintro ⟨⟨x, hx, hk⟩, hu⟩
      simp only [Out.bind, evalOp]
      by_cases ht : t.holds k = true
      · rw [ite_eq_left ht]
        cases hv : u.map ctx.self m k with
        | some v =>
          rw [hu.map _ _ List.not_mem_nil] at hv
          exact ⟨fun e => hG _ he.2 x hx ⟨k, hk, by cases e; exact hv⟩, hu⟩
        | none => exact ⟨nofun, hu⟩
      · rw [ite_eq_right ht]; trivial
    | ret => exact id
    | abort | stuck => exact fun _ => trivial
  · exact absurd he Bool.false_ne_true

theorem isSomeTrue_eval {h : Handler} {e : Expr} (he : e.isSomeTrue = true) (s : State) : eval h ctx env e s = .ok (.some (.bool true)) s := by
  unfold Expr.isSomeTrue at he
  split at he <;> first | rfl | exact absurd he Bool.false_ne_true

theorem looksUp_absent (hc : closed = true → ow = []) (hG : ∀ k ∈ G.keys, ∀ x, X x → ¬ k.Admits s0 x) (hN : N.Good s0 ctx env X) {o : Op} {es : List Expr}
    (he : looksUp w closed G ctx.self N o es = true) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env (.op o es) s).Reaches s0 .absent := by
  have entry {m : String} {t : Shape} {k : Value} {u : State} {x : Principal} (hm : .entry ctx.self m ∈ G.keys) (hx : X x) (hk : k.names x) (hu : ChangedOnly [] s0 u) :
      (evalOp ctx (.mapGet m t) [k] u).Reaches s0 .absent := by
    simp only [evalOp]
    split
    · split
      · rename_i v hv
        rw [hu.map _ _ List.not_mem_nil] at hv
        exact absurd ⟨k, hk, by rw [hv]; exact nofun⟩ (hG _ hm x hx)
      · exact ⟨.inl rfl, hu⟩
    · trivial
  unfold looksUp at he
  split at he
  · rename_i l a
    simp only [Bool.and_eq_true] at he
    obtain ⟨ha, he⟩ := he
    split at he
    · rename_i n hn
      have he := of_decide_eq_true he
      simp only [eval, evalArgs]
      rcases reads_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN hn hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> rw [e]
      · obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN ha s
        simp only [Out.bind, e]
        cases v <;> simp only [evalOp, evalPure, Value.items] <;> try trivial
        case list l =>
          rw [findIdx_none fun h => hG _ he x hx ⟨l, hv, h⟩]
          exact ⟨.inl rfl, hs⟩
        all_goals
          rw [findIdx_none (by simp)]
          exact ⟨.inl rfl, hs⟩
      · trivial
    · exact absurd he Bool.false_ne_true
  · rename_i m t a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    have r := mapKey_run (ow := ow) (d := d) hc hN he.1 hs
    simp only [eval, evalArgs]
    revert r
    cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
    | ok k u => rintro ⟨⟨x, hx, hk⟩, hu⟩; exact entry he.2 hx hk hu
    | ret => exact id
    | abort | stuck => exact fun _ => trivial
  · exact absurd he Bool.false_ne_true

theorem literals_eval {h : Handler} : ∀ {es : List Expr} {vs : List Value}, es.mapM (·.literal) = some vs → ∀ s, evalArgs h ctx env es s = .ok vs s
  | [], _, e, _ => by cases e; rfl
  | e :: es, vs, he, s => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨v, h1, us, h2, rfl⟩ := he
    cases e <;> cases h1
    rw [evalArgs, eval]; simp only [Out.bind, literals_eval h2 s]
theorem isFalseAt_run {h : Handler} {e : Expr} {f : String} (he : e.isFalseAt f = true) (s : State) :
    ∃ fs, eval h ctx env e s = .ok (.tuple fs) s ∧ lookup fs f = some (.bool false) := by
  unfold Expr.isFalseAt at he
  split at he
  · exact ⟨_, rfl, of_decide_eq_true he⟩
  · split at he
    · rename_i vs hv
      exact ⟨_, by rw [eval, literals_eval hv]; rfl, of_decide_eq_true he⟩
    · exact absurd he Bool.false_ne_true
  · exact absurd he Bool.false_ne_true

theorem isOff_no (hG : G.Blocks w ow closed X s0) {h : Handler} (hN : N.Good s0 ctx env X) {e : Expr} (he : isOff G ctx.self N e = true) {s : State}
    (hs : ChangedOnly [] s0 s) : (eval h ctx env e s).Reaches s0 .no := by
  unfold isOff at he
  split at he
  · rename_i n hn
    have ⟨x, hx⟩ := hG.any
    have := hG.keys _ (of_decide_eq_true he) x hx
    rcases reads_eval (h := h) hN hn hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> rw [e]
    · exact ⟨fun e => this (by rw [Key.Admits, hv, e]), hs⟩
    · trivial
  · exact absurd he Bool.false_ne_true

/-- An entry without `true` in the field. -/
theorem entryField_lacks (hG : G.Blocks w ow closed X s0) (hN : N.Good s0 ctx env X) {m f : String} {t : Shape} {a : Expr}
    (ha : a.isMapKey w closed ctx.self N = true) (hk : .entryField ctx.self m f ∈ G.keys) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env (.op (.mapGet m t) [a]) s).Reaches s0 (.lacks true f) := by
  have r := mapKey_run (d := d) hG.alone hN ha hs
  simp only [eval, evalArgs]
  revert r
  cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
  | ok k u =>
    rintro ⟨⟨x, hx, hn⟩, hu⟩
    simp only [Out.bind, evalOp]
    split
    · split
      · rename_i v hv
        rw [hu.map _ _ List.not_mem_nil] at hv
        refine ⟨fun e => ?_, hu⟩
        cases v <;> first | exact e | exact hG.keys _ hk x hx ⟨k, _, hn, hv, e⟩
      · exact ⟨Value.Refusal.not_trueAt (.inl rfl) _ _, hu⟩
    · trivial
  | ret => exact id
  | abort | stuck => exact fun _ => trivial

mutual
theorem stops_run (hG : G.Blocks w ow closed X s0) {sub : Claims} (hsub : sub.True w ow X s0) : ∀ (e : Expr) (k : Goal) (N : Names) (env)
    (s : State), N.Good s0 ctx env X → e.stops w closed G sub ctx.self k N = true → ChangedOnly [] s0 s →
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s).Reaches s0 k
  | .lit v, k, N, env, s, _, he, hs => by
    rw [Expr.stops] at he
    unfold Goal.lit at he
    split at he
    · exact ⟨nofun, hs⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
    · exact ⟨.inl rfl, hs⟩
    · exact ⟨Value.Refusal.not_trueAt (.inl rfl) _ _, hs⟩
    · exact absurd he Bool.false_ne_true
  | .var n, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he; exact isOff_no hG hN he hs
  | .ret e, k, N, env, s, _, he, hs => by
    simp only [Expr.stops, Bool.and_eq_true] at he
    obtain ⟨v, hv⟩ := isErr_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) (ctx := ctx) (env := env) he.2 s
    refine Out.Ends.reaches he.1 ?_
    rw [eval, hv]; exact .inr ⟨_, rfl⟩
  | .op o es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with (((⟨rfl, he⟩ | ⟨rfl, he⟩) | ⟨hk, he⟩) | ⟨hk, he⟩) | he
    · exact compares_no hG.keys hN he hs
    · exact isErr_reaches he s
    · rw [eval]; exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
    · exact .refused hk (looksUp_absent hG.alone hG.keys hN he hs)
    · exact opStops_run hG hsub o es k N env s hN he hs
  | .tryE e, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.and_eq_true] at he
    rw [eval]; exact (try_ends (stops_run hG hsub e .fails N env s hN he.2 hs)).reaches he.1
  | .unwrapE a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with ⟨hk, he | ⟨he, hb⟩⟩ | he
    rotate_right
    · split at he
      · rename_i f
        simp only [Bool.and_eq_true] at he
        have r := stops_run hG hsub a (.lacks true f) N env s hN he.2 hs
        rw [eval]
        revert r
        cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
        | ok v t =>
          rintro ⟨hv, ht⟩
          obtain ⟨u, hu⟩ := isErr_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) (ctx := ctx) (env := env) he.1 t
          simp only [Out.bind, hu]
          cases v <;> first | exact ⟨Value.not_trueAt_inner.1 hv, ht⟩ | exact ⟨Value.not_trueAt_inner.2 hv, ht⟩ | exact ⟨.inr ⟨_, rfl⟩, ht⟩ | trivial
        | ret => exact id
        | abort | stuck => exact fun _ => trivial
      · exact absurd he Bool.false_ne_true
    · rw [eval]; exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · refine Out.Ends.reaches hk ?_
      have r := stops_run hG hsub a .fails N env s hN he hs
      rw [eval]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
      | ok v t =>
        intro r
        obtain ⟨u, hu⟩ := isErr_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) (ctx := ctx) (env := env) hb t
        rcases r with rfl | ⟨e, rfl⟩ <;> (simp only [Out.bind, hu]; exact .inr ⟨_, rfl⟩)
      | ret v t => exact id
      | abort | stuck => exact fun _ => trivial
  | .let1 n a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, hb⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      refine .after r.1 r.2 fun v t hv ht => stops_run hG hsub b k _ _ t (hN.bind n (fun hw => ?_) (fun ho => ?_) fun m hm => ?_) hb ht
      · obtain ⟨x, hx, e⟩ := who_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN hw s
        rw [e] at hv; cases hv; exact ⟨x, hx, rfl⟩
      · have := key_eval (ow := ow) (d := d) hG.keys hN ho hs
        rw [hv] at this; exact this.1
      · rcases reads_eval (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) hN hm hs with ⟨u, h1, e⟩ | ⟨_, e⟩ <;> rw [e] at hv <;> cases hv
        exact h1
  | .seq a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, hb⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      exact .after r.1 r.2 fun v t _ ht => stops_run hG hsub b k _ _ t hN hb ht
  | .ite a b c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    rcases he with (⟨hk, he⟩ | ⟨ha, hc⟩) | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · exact .no (stops_run hG hsub a .no N env s hN ha hs) fun t ht => stops_run hG hsub c k N env t hN hc ht
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · split
        · exact stops_run hG hsub b k N env t hN hb ht
        · exact stops_run hG hsub c k N env t hN hc ht
      · cases k <;> trivial
  | .matchOpt a n b c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · exact stops_run hG hsub b k _ _ t (hN.bind (b := false) (o := false) (r := none) n nofun nofun nofun) hb ht
      · exact stops_run hG hsub c k N env t hN hc ht
      · cases k <;> trivial
  | .matchRes a n b m c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · exact stops_run hG hsub b k _ _ t (hN.bind (b := false) (o := false) (r := none) n nofun nofun nofun) hb ht
      · exact stops_run hG hsub c k _ _ t (hN.bind (b := false) (o := false) (r := none) m nofun nofun nofun) hc ht
      · cases k <;> trivial
  | .call f es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, he⟩
    · exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
    · have r := args_run (ow := ow) (d := d) hG.alone hN es s ha hs
      refine .after r.1 r.2.1 fun vs t hv ht => ?_
      rcases he with ⟨rfl, he⟩ | ⟨hk, he⟩
      · exact check_fails hG he (.inr rfl) hN hv ht
      · exact hsub k _ f N _ he hk d false ctx vs t (.inr rfl) hN.sender hN.caller (r.2.2 _ _ hv) ht
  | .callContract p f es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, he⟩
    · exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
    · have r := args_run (ow := ow) (d := d) hG.alone hN es s ha hs
      refine .after r.1 r.2.1 fun vs t hv ht => ?_
      rcases he with ⟨rfl, he⟩ | ⟨hk, he⟩
      · exact check_fails (inter := true) hG he (.inl rfl) hN hv ht
      · exact hsub k p f _ _ he hk d true ctx vs t (.inl rfl) hN.sender nofun (r.2.2 _ _ hv) ht
  | .tuple _ _, _, _, _, _, _, he, _ | .unwrapErrE _ _, _, _, _, _, _, he, _
  | .callTrait _ _ _ _, _, _, _, _, _, he, _ | .asContract _ _ _, _, _, _, _, _, he, _
  | .restrict _ _ _ _, _, _, _, _, _, he, _ | .asSelf _, _, _, _, _, _, he, _ | .fold _ _ _, _, _, _, _, _, he, _
  | .map _ _, _, _, _, _, _, he, _ | .filter _ _, _, _, _, _, _, he, _ => absurd he (by simp [Expr.stops])
theorem opStops_run (hG : G.Blocks w ow closed X s0) {sub : Claims} (hsub : sub.True w ow X s0) : ∀ (o : Op) (es : List Expr) (k : Goal) (N : Names)
    (env) (s : State), N.Good s0 ctx env X → opStops w closed G sub ctx.self k N o es = true → ChangedOnly [] s0 s →
    (eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env (.op o es) s).Reaches s0 k := by
  intro o es k N env s hN he hs
  unfold opStops at he
  split at he
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    have r := stops_run hG hsub e .absent N env s hN he hs
    simp only [eval, evalArgs]
    revert r
    cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
    | ok v t => rintro ⟨rfl | ⟨e, rfl⟩, ht⟩ <;> first | trivial | exact ⟨nofun, ht⟩
    | ret => exact id
    | abort | stuck => exact fun _ => trivial
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he; exact isOff_no hG hN he hs
  · rename_i m t a
    split at he
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact entryField_lacks hG hN he.1 he.2 hs
    · exact absurd he Bool.false_ne_true
  · rename_i f e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    have r := stops_run hG hsub e (.lacks true f) N env s hN he hs
    simp only [eval, evalArgs, Out.bind]
    revert r
    cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
    | ok v t =>
      rintro ⟨hv, ht⟩
      cases v with
      | none => exact ⟨nofun, ht⟩
      | tuple => exact absurd trivial hv
      | some v => cases v with
        | tuple fs =>
          simp only [evalOp]
          cases hf : lookup fs f with
          | none => trivial
          | some u => exact ⟨fun e => hv (by rw [Value.TrueAt, hf, e]), ht⟩
        | _ => trivial
      | _ => trivial
    | ret => exact id
    | abort | stuck => exact fun _ => trivial
  · rename_i e _
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he | he⟩ := he
    · have r := stops_run hG hsub e .absent N env s hN he hs
      simp only [eval, evalArgs, Out.bind]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t => rintro ⟨rfl | ⟨e, rfl⟩, ht⟩ <;> first | trivial | exact ⟨nofun, ht⟩
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
    · have r := readsFlag_run (ow := ow) (d := d) hG.alone hG.keys hN he hs
      simp only [eval, evalArgs, Out.bind]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t =>
        rintro ⟨hv, ht⟩
        cases v with
        | some v => exact ⟨fun e => hv (by rw [e]), ht⟩
        | none => exact ⟨nofun, ht⟩
        | _ => trivial
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
  · rename_i a b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
    · have r := readsFlag_run (ow := ow) (d := d) hG.alone hG.keys hN h2 hs
      simp only [eval, evalArgs, isSomeTrue_eval h1, Out.bind]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env b s with
      | ok v t => rintro ⟨hv, ht⟩; exact ⟨by simp [allEq, Ne.symm hv], ht⟩
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
    · have r := readsFlag_run (ow := ow) (d := d) hG.alone hG.keys hN h1 hs
      simp only [eval, evalArgs]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env a s with
      | ok v t => rintro ⟨hv, ht⟩; simp only [Out.bind, isSomeTrue_eval h2]; exact ⟨by simp [allEq, hv], ht⟩
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
  · rename_i a e _ _
    split at he
    · rename_i f
      rw [Bool.and_eq_true] at he
      obtain ⟨fs, hfs, hf⟩ := isFalseAt_run (h := ⟨callN (w ++ ow) d, (w ++ ow).fit⟩) (ctx := ctx) (env := env) he.1 s
      have r := stops_run hG hsub e (.lacks true f) N env s hN he.2 hs
      simp only [eval, evalArgs, hfs, Out.bind]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t =>
        rintro ⟨hv, ht⟩
        cases v with
        | none =>
          refine ⟨fun e => ?_, ht⟩
          rw [Value.TrueAt, hf] at e; cases e
        | some v =>
          exact ⟨fun e => hv (by cases v <;> exact e), ht⟩
        | _ => trivial
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
    · exact absurd he Bool.false_ne_true
  · rename_i f e
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨rfl, he⟩ | he
    · have r := stops_run hG hsub e (.lacks false f) N env s hN he hs
      simp only [eval, evalArgs]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t =>
        rintro ⟨hv, ht⟩
        simp only [Out.bind]
        cases v with
        | none => exact ⟨nofun, ht⟩
        | tuple fs =>
          simp only [evalOp]
          cases hf : lookup fs f with
          | none => trivial
          | some u => exact ⟨fun e => hv (by rw [Value.TrueAt, hf, e]), ht⟩
        | some v => cases v with
          | tuple fs =>
            simp only [evalOp]
            cases lookup fs f with
            | none => trivial
            | some u => exact ⟨nofun, ht⟩
          | _ => trivial
        | _ => trivial
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
    · refine .refused he.1 ?_
      have r := stops_run hG hsub e .absent N env s hN he.2 hs
      simp only [eval, evalArgs]
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t => rintro ⟨rfl | ⟨e, rfl⟩, ht⟩ <;> first | trivial | exact ⟨.inl rfl, ht⟩
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
  · rename_i e
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    simp only [eval, evalArgs]
    rcases he with (⟨hk, he⟩ | he) | he
    · have r := stops_run hG hsub e .fails N env s hN he hs
      refine Out.Ends.reaches hk ?_
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t => rintro (rfl | ⟨e, rfl⟩) <;> trivial
      | ret => exact id
      | abort | stuck => exact fun _ => trivial
    · have r := stops_run hG hsub e .absent N env s hN he hs
      revert r
      cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
      | ok v t => rintro ⟨rfl | ⟨e, rfl⟩, _⟩ <;> cases k <;> trivial
      | ret v t => intro r; cases k <;> first | exact r | exact r.1
      | abort | stuck => cases k <;> exact fun _ => trivial
    · split at he
      · rename_i f
        have r := stops_run hG hsub e (.lacks true f) N env s hN he hs
        revert r
        cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env e s with
        | ok v t =>
          rintro ⟨hv, ht⟩
          cases v <;> first | exact ⟨Value.not_trueAt_inner.1 hv, ht⟩ | exact ⟨Value.not_trueAt_inner.2 hv, ht⟩ | trivial
        | ret => exact id
        | abort | stuck => exact fun _ => trivial
      · exact absurd he Bool.false_ne_true
  · exact absurd he Bool.false_ne_true
theorem argsEnd_run (hG : G.Blocks w ow closed X s0) {sub : Claims} (hsub : sub.True w ow X s0) : ∀ (es : List Expr) (N : Names) (env) (s : State),
    N.Good s0 ctx env X → argsEnd w closed G sub ctx.self N es = true → ChangedOnly [] s0 s →
    (evalArgs ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ ctx env es s).Ends
  | [], _, _, _, _, he, _ => absurd he (by simp [argsEnd])
  | e :: es, N, env, s, hN, he, hs => by
    simp only [argsEnd, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [evalArgs]
    rcases he with he | ⟨ha, he⟩
    · exact .bind (stops_run hG hsub e .ends N env s hN he hs)
    · have r := onlyReads_run (ow := ow) (d := d) hG.alone ha env hs
      exact .bind' r.1 r.2 fun v t ht => .bind (argsEnd_run hG hsub es N env t hN he ht)
end

unseal callN in
theorem fnStops_true (hG : G.Blocks w ow closed X s0) : ∀ n, (fnStops w closed G n).True w ow X s0
  | 0 => fun _ _ _ _ _ h => absurd h Bool.false_ne_true
  | n + 1 => fun k p f N bs h hk d inter ctx args t hi h1 h2 hm ht => by
    cases d with
    | zero => cases k <;> trivial
    | succ d =>
      unfold fnStops at h
      show Out.Reaches s0 k (match (w ++ ow).find p f with | none => _ | some fd => _)
      cases hfd : w.find p f with
      | none => rw [hfd] at h; cases h
      | some fd =>
        simp only [hfd] at h
        simp only [find_append hfd]
        split
        · cases k <;> trivial
        · split
          · cases k <;> trivial
          · split
            case isFalse => cases k <;> first | trivial
            rename_i env henv _
            have hs : (callee inter ctx p).self = p := by
              unfold callee; split
              · rfl
              · exact hi.resolve_left ‹_›
            have hc : (callee inter ctx p).sender = ctx.sender := by unfold callee; split <;> rfl
            have r := stops_run (ctx := callee inter ctx p) (d := d) hG (fnStops_true hG n) fd.body k { N with vars := held fd.params bs, others := [], holds := [] } env t
              ⟨fun h => hc ▸ h1 h, h2, held_good henv hm, nofun, nofun⟩ (by rw [hs]; exact h) ht
            revert r
            cases eval ⟨callN (w ++ ow) d, (w ++ ow).fit⟩ (callee inter ctx p) env fd.body t with
            | ok v u | ret v u =>
              cases k with
              | ends => exact absurd rfl hk
              | no =>
                rintro ⟨hv, hu⟩
                cases fd.kind with
                | priv => first | exact ⟨hv, hu⟩ | exact ⟨hv.not_true, hu⟩
                | readOnly => first | exact ⟨hv, ht⟩ | exact ⟨hv.not_true, ht⟩
                | pub => cases v with
                  | ok => exact ⟨Value.noConfusion, hu⟩
                  | err => exact ⟨Value.noConfusion, ht⟩
                  | _ => trivial
              | absent =>
                rintro ⟨hv, hu⟩
                cases fd.kind with
                | priv => exact ⟨hv, hu⟩
                | readOnly => exact ⟨hv, ht⟩
                | pub => obtain rfl | ⟨e, rfl⟩ := hv <;> first | trivial | exact ⟨.inr ⟨_, rfl⟩, ht⟩
              | lacks opt f =>
                rintro ⟨hv, hu⟩
                cases fd.kind with
                | priv => first | exact ⟨hv, hu⟩ | exact ⟨hv.not_trueAt _ _, hu⟩
                | readOnly => first | exact ⟨hv, ht⟩ | exact ⟨hv.not_trueAt _ _, ht⟩
                | pub => cases v with
                  | ok => first | exact ⟨hv, hu⟩ | exact ⟨hv.not_trueAt _ _, hu⟩
                  | err => exact ⟨by cases opt <;> exact id, ht⟩
                  | _ => trivial
              | fails =>
                rintro (rfl | ⟨e, rfl⟩) <;> cases fd.kind <;> first | trivial | exact .inr ⟨_, rfl⟩ | exact .inl rfl
            | abort | stuck => cases k <;> exact fun _ => trivial
end

theorem onlyFor_fails {w o : World} {p : Principal} {f : String} {who : Who} {G : Guard} {closedWorld : Bool}
    (h : onlyFor w p f who G closedWorld = true) (ho : closedWorld = true → o = []) (d : Nat) (ctx : Ctx) (args : List Value) (s : State)
    (hG : G.Stops (w ++ o) (who.Is ctx.sender ctx.self) s) : (callN (w ++ o) d true ctx p f args s).Fails := by
  unfold onlyFor at h
  split at h
  · exact absurd h Bool.false_ne_true
  · simp only [Bool.and_eq_true] at h
    have any : ∃ x, who.Is ctx.sender ctx.self x := by cases who <;> first | exact ⟨_, rfl⟩ | exact ⟨_, .inl rfl⟩
    refine fnStops_true ⟨hG, any, ho⟩ 6 .fails p f _ _ h.2 (by decide) d true ctx args s (.inl rfl) (fun e => ?_) (fun e => ?_) trivial .refl <;>
      cases who <;> first | exact rfl | exact .inl rfl | exact .inr rfl | cases e

/-- **A function that passes `onlyFor` fails for every address that the guard doesn't let through**: every call returns an error or is
cut short, and so changes nothing. -/
theorem callN_onlyFor {w : World} {p : Principal} {f : String} {who : Who} {G : Guard} {closedWorld : Bool}
    (h : onlyFor w p f who G closedWorld = true) (d : Nat) (ctx : Ctx) (args : List Value) (s : State)
    (hG : G.Stops w (who.Is ctx.sender ctx.self) s) : (callN w d true ctx p f args s).Fails := by
  have := onlyFor_fails (o := []) h (fun _ => rfl) d ctx args s
  rw [List.append_nil] at this; exact this hG

/-- **So it does next to any other contracts `o`**, of which nothing is known. They can't get in between, since nothing but reads comes before the
check. A guard's `checks` have to refuse the address there too. -/
theorem callN_onlyFor_append {w : World} {p : Principal} {f : String} {who : Who} {G : Guard} (h : onlyFor w p f who G = true) (o : World)
    (d : Nat) (ctx : Ctx) (args : List Value) (s : State) (hG : G.Stops (w ++ o) (who.Is ctx.sender ctx.self) s) :
    (callN (w ++ o) d true ctx p f args s).Fails :=
  onlyFor_fails h nofun d ctx args s hG

/-- **A call of a function that passes `onlyFor` only succeeds if one of the keys lets the address through**, next to any other contracts `o`, of
which nothing is known. `sender` signed the transaction, and `caller` made the call. For `Who.either`, it is one of these two. -/
theorem contractCall_only_append {w o : World} {p : Principal} {f : String} {who : Who} {keys : List Key}
    (h : onlyFor w p f who { keys } = true) {d : Nat} {sender caller : Principal} {args : List Value} {s s' : State} {v : Value}
    (run : contractCall (w ++ o) d sender caller p f args s = .ok (.ok v) s') :
    ∃ k ∈ keys, ∃ x, who.Is sender caller x ∧ k.Admits s x := by
  refine Classical.byContradiction fun hn => ?_
  have := callN_onlyFor_append h o d ⟨sender, caller, caller⟩ args s ⟨fun k hk x hx e => hn ⟨k, hk, x, hx, e⟩, by simp⟩
  change (contractCall ..).Fails at this
  rw [run] at this
  rcases this with e | ⟨_, e⟩ <;> cases e

/-- `contractCall_only_append` without other contracts. -/
theorem contractCall_only {w : World} {p : Principal} {f : String} {who : Who} {keys : List Key}
    (h : onlyFor w p f who { keys } = true) {d : Nat} {sender caller : Principal} {args : List Value} {s s' : State} {v : Value}
    (run : contractCall w d sender caller p f args s = .ok (.ok v) s') :
    ∃ k ∈ keys, ∃ x, who.Is sender caller x ∧ k.Admits s x :=
  contractCall_only_append (o := []) h (by rw [List.append_nil]; exact run)

/-- **A call of a function that passes `changesOnly` changes only those cells.** -/
theorem contractCall_changesOnly {w : World} {p : Principal} {f : String} {cells : List Cell} (h : changesOnly w p f cells = true)
    {d : Nat} {sender caller : Principal} {args : List Value} {s s' : State} {v : Value}
    (run : contractCall w d sender caller p f args s = .ok v s') : ChangedOnly cells s s' := by
  have := callN_changesOnly h d ⟨sender, caller, caller⟩ args s
  change (contractCall ..).Keeps _ _ at this
  rwa [run] at this

/-- **A guarded function succeeds only for callers that `g` accepts.** If `g` refuses the caller, every call returns an error
or is cut short, and so changes nothing. -/
theorem callN_guarded' {w : World} {p : Principal} {f : String} {g : Fn} {closedWorld : Bool}
    (h : guardedBy w p f g closedWorld = true) (d : Nat) (ctx : Ctx)
    (args : List Value) (s : State) (hg : Refuses w g ctx.self s) : (callN w d true ctx p f args s).Fails :=
  callN_onlyFor h d ctx args s ⟨by simp, by rintro _ hq _ rfl; cases List.mem_singleton.mp hq; exact hg⟩

/-- **A guarded function succeeds only for callers that `g` accepts**, when it was checked without `closedWorld`. -/
theorem callN_guarded {w : World} {p : Principal} {f : String} {g : Fn} (h : guardedBy w p f g = true) (d : Nat) (ctx : Ctx)
    (args : List Value) (s : State) (hg : Refuses w g ctx.self s) : (callN w d true ctx p f args s).Fails :=
  callN_guarded' h d ctx args s hg

/-- A public function that fails changes nothing. -/
theorem Out.Fails.unchanged {w : World} {d : Nat} {inter : Bool} {ctx : Ctx} {p : Principal} {f : String} {args : List Value} {s : State}
    (h : ∀ fd, w.find p f = some fd → fd.kind = .pub) (hf : (callN w d inter ctx p f args s).Fails) :
    (callN w d inter ctx p f args s).Leaves (· = s) := by
  cases d with
  | zero => rw [callN_zero]; trivial
  | succ d =>
    revert hf
    rw [callN_succ]
    split
    · exact fun _ => trivial
    · rename_i fd hfd
      split
      · exact fun _ => trivial
      · split
        · exact fun _ => trivial
        · split
          case isFalse => exact fun _ => rfl
          rw [h fd hfd]
          generalize eval _ _ _ _ _ = r
          cases r with
          | ok v t | ret v t => cases v <;> first | exact fun _ => rfl | exact fun _ => trivial | (rintro (h | ⟨_, h⟩) <;> cases h)
          | abort e t => exact fun _ => rfl
          | stuck => exact fun _ => trivial

end Clarity
