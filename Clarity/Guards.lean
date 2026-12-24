import Clarity.Effects

/-!
# Who a function works for

Many functions begin by checking who called them:

    (asserts! (is-eq tx-sender (var-get owner)) ERR_NOT_OWNER)
    (try! (contract-call? .roles check-is-owner contract-caller))

`onlyFor w p f who guard` checks the source of `f` for this: on every path, `f` or a function it calls compares the address `who`,
which is `tx-sender` or `contract-caller`, with one of the guard's `keys`, or passes it to one of the guard's `checks`. If that fails,
the function returns an error, and nothing before it does more than read. The address is followed through `let`, arguments and calls.

If it says yes, `contractCall_only` proves that `f` only succeeds for an address that equals one of the keys. `callN_onlyFor` is the
general form, and `guardedBy` and `callN_guarded` are for a single check of `contract-caller`.
-/
namespace Clarity

/-- An error, or `none`: what `try!` stops at. -/
def Value.Refusal (v : Value) : Prop := v = .none ∨ ∃ e, v = .err e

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

/-- What an address is compared with. -/
inductive Key where
  /-- A data variable of a contract. A constant that depends on the state at deployment is one too, with `#` after its name. -/
  | var (contract : Principal) (name : String)
  /-- An address that is written out, or a constant. -/
  | address (p : Principal)
deriving DecidableEq

def Key.value (s : State) : Key → Option Value
  | .var p n => s.var p n
  | .address p => some (.principal p)

/-- What lets an address through: being equal to a key, or being accepted by a check, a function that gets it as its first argument. -/
structure Guard where
  keys : List Key := []
  checks : List Fn := []

/-- Which expressions are known to be the address in question. -/
structure Names where
  sender : Bool := false
  caller : Bool := false
  vars : List String := []

def Names.bind (N : Names) (n : String) (is : Bool) : Names := { N with vars := if is then n :: N.vars else N.vars.filter (· ≠ n) }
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
  /-- It is false, or an error or `none`, and has changed nothing. -/
  | no
  /-- It is an error or `none`, or ends the function with one. -/
  | fails
  /-- It has no value: it ends the function with an error or `none`. -/
  | ends
deriving DecidableEq

/-- Does a value that is written out reach the goal? -/
def Goal.lit : Goal → Value → Bool
  | .no, .bool false | .fails, .err _ | .fails, .none => true
  | _, _ => false

section
variable (w : World) (closed : Bool) (G : Guard)

/-- The expression changes nothing, and can end the function only with an error or `none`. -/
def Expr.onlyReads (self : Principal) (e : Expr) : Bool :=
  e.inside w closed [] (callInside w { cells := [], closedWorld := closed } 30) self [] && e.returnsErr

def Expr.isKey (self : Principal) : Expr → Bool
  | .op (.varGet n) [] => decide (.var self n ∈ G.keys)
  | .lit (.principal p) => decide (.address p ∈ G.keys)
  | _ => false

/-- The address is compared with a key. -/
def comparesKey (self : Principal) (N : Names) : Op → List Expr → Bool
  | .isEq, [a, b] => (a.isWho N && b.isKey G self) || (a.isKey G self && b.isWho N)
  | _, _ => false

/-- One of the guard's checks gets the address. -/
def isCheck (N : Names) (g : Fn) : List Expr → Bool
  | e :: _ => e.isWho N && decide (g ∈ G.checks)
  | [] => false

/-- What is claimed of a function: the goal, the function, what is known of the sender and the caller, and which arguments are the
address. -/
abbrev Claims := Goal → Principal → String → Names → List Bool → Bool

mutual
/-- The expression reaches the goal, for an address that the guard doesn't let through. `sub` says which functions do. -/
def Expr.stops (sub : Claims) (self : Principal) (k : Goal) (N : Names) : Expr → Bool
  | .lit v => k.lit v
  | .ret e => decide (k ≠ .no) && e.isErr
  | .op o es => (decide (k = .no) && comparesKey G self N o es) || (decide (k = .fails) && (Expr.op o es).isErr) ||
      (decide (k ≠ .no) && argsEnd sub self N es)
  | .tryE e => decide (k ≠ .no) && e.stops sub self .fails N
  | .unwrapE a b => decide (k ≠ .no) && (a.stops sub self .ends N || (a.stops sub self .fails N && b.isErr))
  | .let1 n a b => (decide (k ≠ .no) && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n (a.isWho N)))
  | .seq a b => (decide (k ≠ .no) && a.stops sub self .ends N) || (a.onlyReads w closed self && b.stops sub self k N)
  | .ite a b c => (decide (k ≠ .no) && a.stops sub self .ends N) || (a.stops sub self .no N && c.stops sub self k N) ||
      (a.onlyReads w closed self && b.stops sub self k N && c.stops sub self k N)
  | .matchOpt a n b c => (decide (k ≠ .no) && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n false) && c.stops sub self k N)
  | .matchRes a n b m c => (decide (k ≠ .no) && a.stops sub self .ends N) ||
      (a.onlyReads w closed self && b.stops sub self k (N.bind n false) && c.stops sub self k (N.bind m false))
  | .call f es => (decide (k ≠ .no) && argsEnd sub self N es) || (es.all (·.onlyReads w closed self) &&
      ((decide (k = .fails) && isCheck G N (self, f) es) || (decide (k ≠ .ends) && sub k self f N (es.map (·.isWho N)))))
  | .callContract p f es => (decide (k ≠ .no) && argsEnd sub self N es) || (es.all (·.onlyReads w closed self) &&
      ((decide (k = .fails) && isCheck G N (p, f) es) ||
        (decide (k ≠ .ends) && sub k p f { N with caller := false } (es.map (·.isWho N)))))
  | _ => false
/-- One of the arguments ends the function. -/
def argsEnd (sub : Claims) (self : Principal) (N : Names) : List Expr → Bool
  | [] => false
  | e :: es => e.stops sub self .ends N || (e.onlyReads w closed self && argsEnd sub self N es)
end

/-- The function reaches the goal, for an address that the guard doesn't let through. Calls are followed `n` deep. -/
def fnStops : (n : Nat) → Claims
  | 0, _, _, _, _, _ => false
  | n + 1, k, p, f, N, bs => match w.find p f with
    | some fd => fd.body.stops w closed G (fnStops n) p k { N with vars := held fd.params bs }
    | none => false
end

/-- The account that signed the transaction, `tx-sender`, or the one that made the call, `contract-caller`. -/
inductive Who where
  | sender | caller

/-- Function `f` of contract `p` only succeeds for an address that `G` lets through. The checks of `G` must only read. -/
def onlyFor (w : World) (p : Principal) (f : String) (who : Who) (G : Guard) (closedWorld : Bool := false) : Bool :=
  G.checks.all (fun g => changesOnly w g.1 g.2 [] closedWorld) && match w.find p f with
  | none => false
  | some fd => decide (fd.kind = .pub) &&
    fnStops w closedWorld G 6 .fails p f (match who with | .sender => { sender := true } | .caller => { caller := true }) []

/-- Function `f` of contract `p` cannot succeed unless `g`, which only reads, accepts its caller. -/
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

/-- `G` doesn't let this address through, in state `s`. -/
structure Guard.Stops (w : World) (G : Guard) (x : Principal) (s : State) : Prop where
  keys : ∀ k ∈ G.keys, k.value s ≠ some (.principal x)
  checks : ∀ g ∈ G.checks, Refuses w g x s := by simp

/-- What each goal says of a run that started in a state that agrees with `s0`. -/
def Out.Reaches (s0 : State) : Goal → Out Value → Prop
  | .no, .ok v t => (v = .bool false ∨ v.Refusal) ∧ ChangedOnly [] s0 t
  | .no, .ret v t => v.Refusal ∧ ChangedOnly [] s0 t
  | .no, _ => True
  | .fails, r => r.Fails
  | .ends, r => r.Ends

/-- The expressions that `N` names are the address `x`. -/
structure Names.Good (N : Names) (ctx : Ctx) (env : List (String × Value)) (x : Principal) : Prop where
  sender : N.sender = true → ctx.sender = x
  caller : N.caller = true → ctx.caller = x
  vars : ∀ n ∈ N.vars, lookup env n = some (.principal x)

/-- The arguments that the list marks are the address `x`. -/
def Marked (x : Principal) : List Bool → List Value → Prop
  | b :: bs, v :: vs => (b = true → v = .principal x) ∧ Marked x bs vs
  | _, _ => True

section
variable {w : World} {closed : Bool} {G : Guard} {d : Nat} {ctx : Ctx} {s0 : State} {x : Principal} {N : Names}
  {env : List (String × Value)}

theorem Names.Good.bind (h : N.Good ctx env x) (n : String) {b : Bool} {v : Value} (hb : b = true → v = .principal x) :
    (N.bind n b).Good ctx ((n, v) :: env) x := by
  refine ⟨h.sender, h.caller, fun m hm => ?_⟩
  simp only [Names.bind] at hm
  rw [lookup]
  split
  · subst_vars
    cases b with
    | true => rw [hb rfl]
    | false => simp at hm
  · rename_i hne
    refine h.vars m ?_
    cases b with
    | true => simpa [hne] using hm
    | false => exact (List.mem_filter.mp hm).1

theorem held_good : ∀ {ns : List String} {bs : List Bool} {vs : List Value} {env}, bindParams ns vs = some env → Marked x bs vs →
    ∀ n ∈ held ns bs, lookup env n = some (.principal x)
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
      | true => rw [hm.1 rfl]
      | false => simp at hn
    · rename_i hne
      refine ih n ?_
      cases b with
      | true => simpa [hne] using hn
      | false => exact (List.mem_filter.mp hn).1

theorem who_eval {h : Handler} (hN : N.Good ctx env x) {e : Expr} (he : e.isWho N = true) (s : State) :
    eval h ctx env e s = .ok (.principal x) s := by
  unfold Expr.isWho at he
  split at he
  · rw [eval, hN.vars _ (by simpa using he)]
  · rw [← hN.sender he]; rfl
  · rw [← hN.caller he]; rfl
  · exact absurd he Bool.false_ne_true

theorem key_eval {h : Handler} (hG : ∀ k ∈ G.keys, k.value s0 ≠ some (.principal x)) {e : Expr} (he : e.isKey G ctx.self = true)
    {s : State} (hs : ChangedOnly [] s0 s) :
    (∃ v, v ≠ .principal x ∧ eval h ctx env e s = .ok v s) ∨ ∃ r, eval h ctx env e s = .stuck r := by
  unfold Expr.isKey at he
  split at he
  · rename_i n
    have := hG _ (of_decide_eq_true he)
    simp only [Key.value, ← hs.var _ _ (List.not_mem_nil)] at this
    show (∃ v, _ ∧ (evalArgs h ctx env [] s).bind _ = _) ∨ ∃ r, (evalArgs h ctx env [] s).bind _ = _
    simp only [evalArgs, Out.bind, evalOp]
    cases hv : s.var ctx.self n with
    | none => exact .inr ⟨_, rfl⟩
    | some v => exact .inl ⟨v, fun e => this (by rw [hv, e]), rfl⟩
  · have := hG _ (of_decide_eq_true he)
    exact .inl ⟨_, fun e => this (by rw [Key.value, e]), rfl⟩
  · exact absurd he Bool.false_ne_true

theorem compares_no {h : Handler} (hG : ∀ k ∈ G.keys, k.value s0 ≠ some (.principal x)) (hN : N.Good ctx env x) {o : Op}
    {es : List Expr} (he : comparesKey G ctx.self N o es = true) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval h ctx env (.op o es) s).Reaches s0 .no := by
  unfold comparesKey at he
  split at he
  · rename_i a b
    simp only [Bool.or_eq_true, Bool.and_eq_true] at he
    rw [eval]
    simp only [evalArgs]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [who_eval hN h1]
      rcases key_eval (h := h) (env := env) hG h2 hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> simp only [Out.bind, e]
      · exact ⟨.inl (by simp [allEq, Ne.symm hv]), hs⟩
      · trivial
    · rcases key_eval (h := h) (env := env) hG h1 hs with ⟨v, hv, e⟩ | ⟨r, e⟩ <;> simp only [Out.bind, e]
      · rw [who_eval hN h2]
        exact ⟨.inl (by simp [allEq, hv]), hs⟩
      · trivial
  · exact absurd he Bool.false_ne_true

theorem onlyReads_run {e : Expr} (he : e.onlyReads w closed ctx.self = true) (env) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN w d, w.fit⟩ ctx env e s).ReturnsErr ∧ (eval ⟨callN w d, w.fit⟩ ctx env e s).Keeps [] s0 := by
  simp only [Expr.onlyReads, Bool.and_eq_true] at he
  exact ⟨eval_returnsErr (callN_closes w d) ctx env e s he.2, eval_leaves (.changedOnly []) (callN_leaves (l := { cells := [], closedWorld := closed }) (.changedOnly []) (fun _ _ h => absurd h (by simp)) 30 d) ctx
    ⟨by simp, by simp, by simp⟩ [] env (by intro n v h; simp [lookup] at h) e s he.1 hs⟩

/-- After something that only reads. -/
theorem Out.Reaches.after {α : Type} {k : Goal} {r : Out α} {f : α → State → Out Value} (hr : r.ReturnsErr) (hk : r.Keeps [] s0)
    (hf : ∀ a t, r = .ok a t → ChangedOnly [] s0 t → (f a t).Reaches s0 k) : (r.bind f).Reaches s0 k := by
  cases r with
  | ok a t => exact hf a t rfl hk
  | ret v t => cases k <;> first | exact ⟨hr, hk⟩ | exact hr
  | abort | stuck => cases k <;> trivial

/-- After something that ends the function. -/
theorem Out.Reaches.ended {α : Type} {k : Goal} {r : Out α} {f : α → State → Out Value} (hk : k ≠ .no) (hr : r.Ends) :
    (r.bind f).Reaches s0 k := by
  cases r <;> cases k <;> first | exact absurd rfl hk | exact hr.elim | exact hr | trivial

/-- After a condition that is false. -/
theorem Out.Reaches.no {k : Goal} {r : Out Value} {f g : State → Out Value} (hr : r.Reaches s0 .no)
    (hg : ∀ t, ChangedOnly [] s0 t → (g t).Reaches s0 k) :
    (r.bind fun v s => match v with
      | .bool b => if b = true then f s else g s
      | _ => .stuck (.illTyped "condition")).Reaches s0 k := by
  cases r with
  | ok v t =>
    obtain ⟨rfl | rfl | ⟨e, rfl⟩, ht⟩ := hr
    · exact hg t ht
    all_goals cases k <;> trivial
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

theorem Out.Ends.reaches {k : Goal} {r : Out Value} (hk : k ≠ .no) (h : r.Ends) : r.Reaches s0 k := by
  cases r <;> cases k <;> first | exact absurd rfl hk | exact h.elim | exact h | trivial

/-- Arguments that only read, and which of them are the address. -/
theorem args_run (hN : N.Good ctx env x) : ∀ (es : List Expr) (s : State), es.all (·.onlyReads w closed ctx.self) = true →
    ChangedOnly [] s0 s → (evalArgs ⟨callN w d, w.fit⟩ ctx env es s).ReturnsErr ∧ (evalArgs ⟨callN w d, w.fit⟩ ctx env es s).Keeps [] s0 ∧
      ∀ vs t, evalArgs ⟨callN w d, w.fit⟩ ctx env es s = .ok vs t → Marked x (es.map (·.isWho N)) vs
  | [], _, _, hs => ⟨trivial, hs, fun _ _ _ => trivial⟩
  | e :: es, s, he, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    have a := onlyReads_run (d := d) he.1 env hs
    have o (h : e.isWho N = true) := who_eval (h := ⟨callN w d, w.fit⟩) hN h s
    rw [evalArgs]
    revert a o; cases eval ⟨callN w d, w.fit⟩ ctx env e s with
    | ok v t =>
      intro a o
      have b := args_run hN es t he.2 a.2
      revert b
      simp only [Out.bind]
      cases evalArgs ⟨callN w d, w.fit⟩ ctx env es t with
      | ok vs u =>
        rintro ⟨b1, b2, b3⟩
        refine ⟨b1, b2, fun vs' u' h => ?_⟩
        cases h
        exact ⟨fun h => by have := o h; simp only [Out.ok.injEq] at this; exact this.1, b3 _ _ rfl⟩
      | ret | abort | stuck => exact fun b => ⟨b.1, b.2.1, fun _ _ h => by cases h⟩
    | ret | abort | stuck => exact fun a _ => ⟨a.1, a.2, fun _ _ h => by cases h⟩

/-- What `sub` claims is true. -/
def Claims.True (w : World) (x : Principal) (s0 : State) (sub : Claims) : Prop :=
  ∀ k p f N bs, sub k p f N bs = true → k ≠ .ends → ∀ d inter ctx args t, inter = true ∨ ctx.self = p →
    (N.sender = true → ctx.sender = x) → (N.caller = true → (callee inter ctx p).caller = x) → Marked x bs args → ChangedOnly [] s0 t →
    (callN w d inter ctx p f args t).Reaches s0 k

theorem check_fails (hG : G.Stops w x s0) {g : Fn} {inter : Bool} {es : List Expr} (hc : isCheck G N g es = true)
    (hi : inter = true ∨ ctx.self = g.1) {vs : List Value} {s t : State} (hN : N.Good ctx env x)
    (hv : evalArgs ⟨callN w d, w.fit⟩ ctx env es s = .ok vs t) (ht : ChangedOnly [] s0 t) :
    (callN w d inter ctx g.1 g.2 vs t).Fails := by
  unfold isCheck at hc
  split at hc
  · rename_i e es
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [evalArgs, who_eval hN hc.1] at hv
    simp only [Out.bind] at hv
    revert hv
    cases evalArgs ⟨callN w d, w.fit⟩ ctx env es s with
    | ok us u => intro hv; cases hv; exact hG.checks g hc.2 d inter ctx us _ hi ht
    | ret | abort | stuck => exact fun hv => by cases hv
  · exact absurd hc Bool.false_ne_true

theorem isErr_reaches {h : Handler} {e : Expr} (he : e.isErr = true) (s : State) : (eval h ctx env e s).Fails := by
  obtain ⟨v, hv⟩ := isErr_eval (h := h) (ctx := ctx) (env := env) he s
  rw [hv]; exact .inr ⟨_, rfl⟩

mutual
theorem stops_run (hG : G.Stops w x s0) {sub : Claims} (hsub : sub.True w x s0) : ∀ (e : Expr) (k : Goal) (N : Names) (env)
    (s : State), N.Good ctx env x → e.stops w closed G sub ctx.self k N = true → ChangedOnly [] s0 s →
    (eval ⟨callN w d, w.fit⟩ ctx env e s).Reaches s0 k
  | .lit v, k, N, env, s, _, he, hs => by
    rw [Expr.stops] at he
    unfold Goal.lit at he
    split at he
    · exact ⟨.inl rfl, hs⟩
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
    · exact absurd he Bool.false_ne_true
  | .ret e, k, N, env, s, _, he, hs => by
    simp only [Expr.stops, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨v, hv⟩ := isErr_eval (h := ⟨callN w d, w.fit⟩) (ctx := ctx) (env := env) he.2 s
    refine Out.Ends.reaches he.1 ?_
    rw [eval, hv]; exact .inr ⟨_, rfl⟩
  | .op o es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with (⟨rfl, he⟩ | ⟨rfl, he⟩) | ⟨hk, he⟩
    · exact compares_no hG.keys hN he hs
    · exact isErr_reaches he s
    · rw [eval]; exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
  | .tryE e, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]; exact (try_ends (stops_run hG hsub e .fails N env s hN he.2 hs)).reaches he.1
  | .unwrapE a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨hk, he | ⟨he, hb⟩⟩ := he
    · rw [eval]; exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · refine Out.Ends.reaches hk ?_
      have r := stops_run hG hsub a .fails N env s hN he hs
      rw [eval]
      revert r
      cases eval ⟨callN w d, w.fit⟩ ctx env a s with
      | ok v t =>
        intro r
        obtain ⟨u, hu⟩ := isErr_eval (h := ⟨callN w d, w.fit⟩) (ctx := ctx) (env := env) hb t
        rcases r with rfl | ⟨e, rfl⟩ <;> (simp only [Out.bind, hu]; exact .inr ⟨_, rfl⟩)
      | ret v t => exact id
      | abort | stuck => exact fun _ => trivial
  | .let1 n a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, hb⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (d := d) ha env hs
      refine .after r.1 r.2 fun v t hv ht => stops_run hG hsub b k _ _ t (hN.bind n fun hw => ?_) hb ht
      rw [who_eval hN hw] at hv; cases hv; rfl
  | .seq a b, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, hb⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (d := d) ha env hs
      exact .after r.1 r.2 fun v t _ ht => stops_run hG hsub b k _ _ t hN hb ht
  | .ite a b c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with (⟨hk, he⟩ | ⟨ha, hc⟩) | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · exact .no (stops_run hG hsub a .no N env s hN ha hs) fun t ht => stops_run hG hsub c k N env t hN hc ht
    · have r := onlyReads_run (d := d) ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · split
        · exact stops_run hG hsub b k N env t hN hb ht
        · exact stops_run hG hsub c k N env t hN hc ht
      · cases k <;> trivial
  | .matchOpt a n b c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (d := d) ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · exact stops_run hG hsub b k _ _ t (hN.bind (b := false) n nofun) hb ht
      · exact stops_run hG hsub c k N env t hN hc ht
      · cases k <;> trivial
  | .matchRes a n b m c, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨⟨ha, hb⟩, hc⟩
    · exact .ended hk (stops_run hG hsub a .ends N env s hN he hs)
    · have r := onlyReads_run (d := d) ha env hs
      refine .after r.1 r.2 fun v t _ ht => ?_
      split
      · exact stops_run hG hsub b k _ _ t (hN.bind (b := false) n nofun) hb ht
      · exact stops_run hG hsub c k _ _ t (hN.bind (b := false) m nofun) hc ht
      · cases k <;> trivial
  | .call f es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, he⟩
    · exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
    · have r := args_run (d := d) hN es s ha hs
      refine .after r.1 r.2.1 fun vs t hv ht => ?_
      rcases he with ⟨rfl, he⟩ | ⟨hk, he⟩
      · exact check_fails hG he (.inr rfl) hN hv ht
      · exact hsub k _ f N _ he hk d false ctx vs t (.inr rfl) hN.sender hN.caller (r.2.2 _ _ hv) ht
  | .callContract p f es, k, N, env, s, hN, he, hs => by
    simp only [Expr.stops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [eval]
    rcases he with ⟨hk, he⟩ | ⟨ha, he⟩
    · exact .ended hk (argsEnd_run hG hsub es N env s hN he hs)
    · have r := args_run (d := d) hN es s ha hs
      refine .after r.1 r.2.1 fun vs t hv ht => ?_
      rcases he with ⟨rfl, he⟩ | ⟨hk, he⟩
      · exact check_fails (inter := true) hG he (.inl rfl) hN hv ht
      · exact hsub k p f _ _ he hk d true ctx vs t (.inl rfl) hN.sender nofun (r.2.2 _ _ hv) ht
  | .var _, _, _, _, _, _, he, _ | .tuple _ _, _, _, _, _, _, he, _ | .unwrapErrE _ _, _, _, _, _, _, he, _
  | .callTrait _ _ _ _, _, _, _, _, _, he, _ | .asContract _ _ _, _, _, _, _, _, he, _
  | .restrict _ _ _ _, _, _, _, _, _, he, _ | .asSelf _, _, _, _, _, _, he, _ | .fold _ _ _, _, _, _, _, _, he, _
  | .map _ _, _, _, _, _, _, he, _ | .filter _ _, _, _, _, _, _, he, _ => absurd he (by simp [Expr.stops])
theorem argsEnd_run (hG : G.Stops w x s0) {sub : Claims} (hsub : sub.True w x s0) : ∀ (es : List Expr) (N : Names) (env) (s : State),
    N.Good ctx env x → argsEnd w closed G sub ctx.self N es = true → ChangedOnly [] s0 s →
    (evalArgs ⟨callN w d, w.fit⟩ ctx env es s).Ends
  | [], _, _, _, _, he, _ => absurd he (by simp [argsEnd])
  | e :: es, N, env, s, hN, he, hs => by
    simp only [argsEnd, Bool.or_eq_true, Bool.and_eq_true] at he
    rw [evalArgs]
    rcases he with he | ⟨ha, he⟩
    · exact .bind (stops_run hG hsub e .ends N env s hN he hs)
    · have r := onlyReads_run (d := d) ha env hs
      exact .bind' r.1 r.2 fun v t ht => .bind (argsEnd_run hG hsub es N env t hN he ht)
end

unseal callN in
theorem fnStops_true (hG : G.Stops w x s0) : ∀ n, (fnStops w closed G n).True w x s0
  | 0 => fun _ _ _ _ _ h => absurd h Bool.false_ne_true
  | n + 1 => fun k p f N bs h hk d inter ctx args t hi h1 h2 hm ht => by
    cases d with
    | zero => cases k <;> trivial
    | succ d =>
      unfold fnStops at h
      show Out.Reaches s0 k (match w.find p f with | none => _ | some fd => _)
      split
      · cases k <;> trivial
      · rename_i fd hfd
        simp only [hfd] at h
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
            have r := stops_run (ctx := callee inter ctx p) (d := d) hG (fnStops_true hG n) fd.body k { N with vars := held fd.params bs } env t
              ⟨fun h => hc.trans (h1 h), h2, held_good henv hm⟩ (by rw [hs]; exact h) ht
            revert r
            cases eval ⟨callN w d, w.fit⟩ (callee inter ctx p) env fd.body t with
            | ok v u | ret v u =>
              cases k with
              | ends => exact absurd rfl hk
              | no =>
                rintro ⟨hv, hu⟩
                cases fd.kind with
                | priv => first | exact ⟨hv, hu⟩ | exact ⟨.inr hv, hu⟩
                | readOnly => first | exact ⟨hv, ht⟩ | exact ⟨.inr hv, ht⟩
                | pub =>
                  first
                  | (obtain rfl | rfl | ⟨e, rfl⟩ := hv <;> first | trivial | exact ⟨.inr (.inr ⟨_, rfl⟩), ht⟩)
                  | (obtain rfl | ⟨e, rfl⟩ := hv <;> first | trivial | exact ⟨.inr (.inr ⟨_, rfl⟩), ht⟩)
              | fails =>
                rintro (rfl | ⟨e, rfl⟩) <;> cases fd.kind <;> first | trivial | exact .inr ⟨_, rfl⟩ | exact .inl rfl
            | abort | stuck => cases k <;> exact fun _ => trivial
end

/-- **A function that passes `onlyFor` fails for every address that the guard doesn't let through**: every call returns an error or is
cut short, and so changes nothing. -/
theorem callN_onlyFor {w : World} {p : Principal} {f : String} {who : Who} {G : Guard} {closedWorld : Bool}
    (h : onlyFor w p f who G closedWorld = true) (d : Nat) (ctx : Ctx) (args : List Value) (s : State)
    (hG : G.Stops w (match who with | .sender => ctx.sender | .caller => ctx.self) s) : (callN w d true ctx p f args s).Fails := by
  unfold onlyFor at h
  simp only [Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · exact absurd h Bool.false_ne_true
  · simp only [Bool.and_eq_true] at h
    cases who with
    | sender => exact fnStops_true hG 6 .fails p f _ _ h.2 (by decide) d true ctx args s (.inl rfl) (fun _ => rfl) nofun trivial .refl
    | caller => exact fnStops_true hG 6 .fails p f _ _ h.2 (by decide) d true ctx args s (.inl rfl) nofun (fun _ => rfl) trivial .refl

/-- **A call of a function that passes `onlyFor` only succeeds if the address equals one of the keys.** `sender` signed the
transaction, and `caller` made the call. -/
theorem contractCall_only {w : World} {p : Principal} {f : String} {who : Who} {keys : List Key}
    (h : onlyFor w p f who { keys } = true) {d : Nat} {sender caller : Principal} {args : List Value} {s s' : State} {v : Value}
    (run : contractCall w d sender caller p f args s = .ok (.ok v) s') :
    ∃ k ∈ keys, k.value s = some (.principal (match who with | .sender => sender | .caller => caller)) := by
  refine Classical.byContradiction fun hn => ?_
  have := callN_onlyFor h d ⟨sender, caller, caller⟩ args s ⟨fun k hk e => hn ⟨k, hk, by cases who <;> exact e⟩, by simp⟩
  change (contractCall ..).Fails at this
  rw [run] at this
  rcases this with e | ⟨_, e⟩ <;> cases e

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
  callN_onlyFor h d ctx args s ⟨by simp, by simpa using hg⟩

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
