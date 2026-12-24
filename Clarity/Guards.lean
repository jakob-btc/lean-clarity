import Clarity.Effects

/-!
# Who a function works for

Many functions begin by checking their caller: `(try! (contract-call? .roles check-is-owner contract-caller))`.
`guardedBy w p f g` checks the source of `f` for this: on every path, `f` or a private function it calls runs `g` on
`contract-caller` and stops if `g` returns an error, and nothing before that does more than read. If it says yes,
`callN_guarded` proves that `f` cannot succeed for a caller that `g` refuses.
-/
namespace Clarity

/-- An error, or `none`: what `try!` stops at. -/
def Value.Refusal (v : Value) : Prop := v = .none ∨ ∃ e, v = .err e

/-- The run did not succeed: it gave an error or `none`, or was cut short. -/
def Out.Fails : Out Value → Prop
  | .ok v _ | .ret v _ => v.Refusal
  | .abort _ _ | .stuck _ => True

/-- An error written as a constant. -/
def Expr.isErr : Expr → Bool
  | .lit (.err _) => true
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

section
variable (w : World) (closed : Bool) (g : Fn) (self : Principal)

/-- The expression changes nothing, and can end the function only with an error or `none`. -/
def Expr.onlyReads (e : Expr) : Bool :=
  e.inside w closed [] (callInside w { cells := [], closedWorld := closed } 30) self [] && e.returnsErr

/-- A call of `g` whose first argument is `contract-caller`. -/
def Expr.isGuard : Expr → Bool
  | .callContract p f (.op .contractCaller [] :: es) => decide ((p, f) = g) && es.all (·.onlyReads w closed self)
  | .call f (.op .contractCaller [] :: es) => decide ((self, f) = g) && es.all (·.onlyReads w closed self)
  | _ => false

mutual
/-- Unless `g` accepts the caller, the expression has no value: it ends the function. `sub` says which private functions fail then. -/
def Expr.ends (sub : String → Bool) : Expr → Bool
  | .tryE e => e.fails sub
  | .let1 _ a b | .seq a b => a.ends sub || (a.onlyReads w closed self && b.ends sub)
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.ends sub || (a.onlyReads w closed self && b.ends sub && c.ends sub)
  | _ => false
/-- Unless `g` accepts the caller, the expression ends the function or gives an error or `none`. -/
def Expr.fails (sub : String → Bool) : Expr → Bool
  | .callContract p f es => (Expr.callContract p f es).isGuard w closed g self
  | .call f es => (Expr.call f es).isGuard w closed g self || (sub f && es.all (·.onlyReads w closed self))
  | .tryE e => e.fails sub
  | .let1 _ a b | .seq a b => a.ends sub || (a.onlyReads w closed self && b.fails sub)
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.ends sub || (a.onlyReads w closed self && b.fails sub && c.fails sub)
  | _ => false
end

/-- The private function `f` fails unless `g` accepts the caller. Calls are followed `n` deep. -/
def privateFails : (n : Nat) → (f : String) → Bool
  | 0, _ => false
  | n + 1, f => match w.find self f with
    | some fd => decide (fd.kind = .priv) && fd.body.fails w closed g self (privateFails n)
    | none => false
end

/-- Function `f` of contract `p` cannot succeed unless `g`, which only reads, accepts its caller. -/
def guardedBy (w : World) (p : Principal) (f : String) (g : Fn) (closedWorld : Bool := false) : Bool :=
  match w.find p f with
  | none => false
  | some fd => decide (fd.kind = .pub) && changesOnly w g.1 g.2 [] closedWorld &&
    fd.body.fails w closedWorld g p (privateFails w closedWorld g p 5)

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
  cases e with
  | lit v => cases v with
    | err v => exact ⟨v, rfl⟩
    | _ => exact absurd he Bool.false_ne_true
  | _ => exact absurd he Bool.false_ne_true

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

section
variable {w : World} {closed : Bool} {g : Fn} {d : Nat} {ctx : Ctx} {s0 : State}

theorem onlyReads_run {e : Expr} (he : e.onlyReads w closed ctx.self = true) (env) {s : State} (hs : ChangedOnly [] s0 s) :
    (eval ⟨callN w d, w.fit⟩ ctx env e s).ReturnsErr ∧ (eval ⟨callN w d, w.fit⟩ ctx env e s).Keeps [] s0 := by
  simp only [Expr.onlyReads, Bool.and_eq_true] at he
  exact ⟨eval_returnsErr (callN_closes w d) ctx env e s he.2, eval_leaves (.changedOnly []) (callN_leaves (l := { cells := [], closedWorld := closed }) (.changedOnly []) (fun _ _ h => absurd h (by simp)) 30 d) ctx
    ⟨by simp, by simp, by simp⟩ [] env (by intro n v h; simp [lookup] at h) e s he.1 hs⟩

theorem argsRead (env) : ∀ (es : List Expr) (s : State), es.all (·.onlyReads w closed ctx.self) = true → ChangedOnly [] s0 s →
    (evalArgs ⟨callN w d, w.fit⟩ ctx env es s).ReturnsErr ∧ (evalArgs ⟨callN w d, w.fit⟩ ctx env es s).Keeps [] s0
  | [], _, _, hs => ⟨trivial, hs⟩
  | e :: es, s, he, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    have a := onlyReads_run (d := d) he.1 env hs
    rw [evalArgs]
    revert a; cases eval ⟨callN w d, w.fit⟩ ctx env e s with
    | ok v t =>
      intro a
      have b := argsRead env es t he.2 a.2
      revert b
      show _ → Out.ReturnsErr ((evalArgs ⟨callN w d, w.fit⟩ ctx env es t).bind _) ∧ Out.Keeps [] s0 ((evalArgs ⟨callN w d, w.fit⟩ ctx env es t).bind _)
      cases evalArgs ⟨callN w d, w.fit⟩ ctx env es t <;> exact id
    | ret | abort | stuck => exact id

theorem try_fails {x : Out Value} (hx : x.Fails) : (x.bind fun v s => match v with
    | .ok v => .ok v s
    | .some v => .ok v s
    | .err v => .ret (.err v) s
    | .none => .ret .none s
    | _ => .stuck (.illTyped "try!") : Out Value).Ends := by
  cases x with
  | ok v t => rcases hx with rfl | ⟨e, rfl⟩ <;> simp [Out.bind, Out.Ends, Value.Refusal]
  | ret v t => exact hx
  | abort | stuck => trivial

theorem Out.Ends.fails {x : Out Value} (h : x.Ends) : x.Fails := by cases x <;> first | exact h.elim | exact h
theorem Out.Fails.bind' {α : Type} {x : Out α} {f : α → State → Out Value} {s : State} (hx : x.ReturnsErr) (hk : x.Keeps [] s)
    (hf : ∀ a t, ChangedOnly [] s t → (f a t).Fails) : (x.bind f).Fails := by
  cases x <;> first | exact hf _ _ hk | exact hx

/-- `contract-caller` is the first argument of a guard. -/
theorem callerFirst (env) {es : List Expr} {s : State} (he : es.all (·.onlyReads w closed ctx.self) = true) (hs : ChangedOnly [] s0 s)
    {f : List Value → State → Out Value} (hf : ∀ rest t, ChangedOnly [] s0 t → (f (.principal ctx.caller :: rest) t).Fails) :
    ((evalArgs ⟨callN w d, w.fit⟩ ctx env (.op .contractCaller [] :: es) s).bind f).Fails := by
  have r := argsRead (d := d) env es s he hs
  rw [evalArgs]
  show (((evalArgs ⟨callN w d, w.fit⟩ ctx env es s).bind fun vs s => .ok (.principal ctx.caller :: vs) s).bind f).Fails
  revert r; cases evalArgs ⟨callN w d, w.fit⟩ ctx env es s with
  | ok vs t => exact fun r => hf vs t r.2
  | ret => exact fun r => r.1
  | abort | stuck => exact fun _ => trivial

theorem guard_fails (hg : Refuses w g ctx.caller s0) {e : Expr} (he : e.isGuard w closed g ctx.self = true) (env) {s : State}
    (hs : ChangedOnly [] s0 s) : (eval ⟨callN w d, w.fit⟩ ctx env e s).Fails := by
  unfold Expr.isGuard at he
  split at he
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    exact callerFirst env he hs fun rest t ht => hg d true ctx rest t (.inl rfl) ht
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    exact callerFirst env he hs fun rest t ht => hg d false ctx rest t (.inr rfl) ht
  · exact absurd he Bool.false_ne_true

/-- What `sub` claims is true of the private functions. -/
def SubFails (w : World) (ctx : Ctx) (s0 : State) (sub : String → Bool) : Prop :=
  ∀ f, sub f = true → ∀ d args t, ChangedOnly [] s0 t → (callN w d false ctx ctx.self f args t).Fails

mutual
theorem ends_run (hg : Refuses w g ctx.caller s0) {sub : String → Bool} (hsub : SubFails w ctx s0 sub) : ∀ (e : Expr) (env)
    (s : State), e.ends w closed g ctx.self sub = true → ChangedOnly [] s0 s → (eval ⟨callN w d, w.fit⟩ ctx env e s).Ends
  | .tryE e, env, s, he, hs => by
    rw [Expr.ends] at he
    exact try_fails (fails_run hg hsub e env s he hs)
  | .let1 n a b, env, s, he, hs | .seq a b, env, s, he, hs => by
    simp only [Expr.ends, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with he | he
    · exact (ends_run hg hsub a env s he hs).bind
    · have r := onlyReads_run (d := d) he.1 env hs
      exact .bind' r.1 r.2 fun v t ht => ends_run hg hsub b _ t he.2 ht
  | .ite a b c, env, s, he, hs | .matchOpt a _ b c, env, s, he, hs | .matchRes a _ b _ c, env, s, he, hs => by
    simp only [Expr.ends, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with he | he
    · exact (ends_run hg hsub a env s he hs).bind
    · have r := onlyReads_run (d := d) he.1.1 env hs
      refine .bind' r.1 r.2 fun v t ht => ?_
      (repeat' split) <;> first
        | trivial
        | exact ends_run hg hsub b _ t he.1.2 ht
        | exact ends_run hg hsub c _ t he.2 ht
  | .lit _, _, _, he, _ | .var _, _, _, he, _ | .ret _, _, _, he, _ | .op _ _, _, _, he, _
  | .tuple _ _, _, _, he, _ | .unwrapE _ _, _, _, he, _ | .unwrapErrE _ _, _, _, he, _ | .call _ _, _, _, he, _
  | .callContract _ _ _, _, _, he, _ | .callTrait _ _ _ _, _, _, he, _ | .asContract _ _ _, _, _, he, _
  | .restrict _ _ _ _, _, _, he, _ | .asSelf _, _, _, he, _ | .fold _ _ _, _, _, he, _ | .map _ _, _, _, he, _
  | .filter _ _, _, _, he, _ => absurd he (by simp [Expr.ends])
theorem fails_run (hg : Refuses w g ctx.caller s0) {sub : String → Bool} (hsub : SubFails w ctx s0 sub) : ∀ (e : Expr) (env)
    (s : State), e.fails w closed g ctx.self sub = true → ChangedOnly [] s0 s → (eval ⟨callN w d, w.fit⟩ ctx env e s).Fails
  | .callContract p f es, env, s, he, hs => by
    rw [Expr.fails] at he
    exact guard_fails hg he env hs
  | .call f es, env, s, he, hs => by
    simp only [Expr.fails, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with he | he
    · exact guard_fails hg he env hs
    · have r := argsRead (d := d) env es s he.2 hs
      exact .bind' r.1 r.2 fun vs t ht => hsub f he.1 d vs t ht
  | .tryE e, env, s, he, hs => by
    rw [Expr.fails] at he
    exact (try_fails (fails_run hg hsub e env s he hs)).fails
  | .let1 n a b, env, s, he, hs | .seq a b, env, s, he, hs => by
    simp only [Expr.fails, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with he | he
    · exact (ends_run hg hsub a env s he hs).bind.fails
    · have r := onlyReads_run (d := d) he.1 env hs
      exact .bind' r.1 r.2 fun v t ht => fails_run hg hsub b _ t he.2 ht
  | .ite a b c, env, s, he, hs | .matchOpt a _ b c, env, s, he, hs | .matchRes a _ b _ c, env, s, he, hs => by
    simp only [Expr.fails, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with he | he
    · exact (ends_run hg hsub a env s he hs).bind.fails
    · have r := onlyReads_run (d := d) he.1.1 env hs
      refine .bind' r.1 r.2 fun v t ht => ?_
      (repeat' split) <;> first
        | trivial
        | exact fails_run hg hsub b _ t he.1.2 ht
        | exact fails_run hg hsub c _ t he.2 ht
  | .lit _, _, _, he, _ | .var _, _, _, he, _ | .ret _, _, _, he, _ | .op _ _, _, _, he, _
  | .tuple _ _, _, _, he, _ | .unwrapE _ _, _, _, he, _ | .unwrapErrE _ _, _, _, he, _
  | .callTrait _ _ _ _, _, _, he, _ | .asContract _ _ _, _, _, he, _
  | .restrict _ _ _ _, _, _, he, _ | .asSelf _, _, _, he, _ | .fold _ _ _, _, _, he, _ | .map _ _, _, _, he, _
  | .filter _ _, _, _, he, _ => absurd he (by simp [Expr.fails])
end

unseal callN in
theorem privateFails_run (hg : Refuses w g ctx.caller s0) : ∀ n, SubFails w ctx s0 (privateFails w closed g ctx.self n)
  | 0 => fun f hf => absurd hf Bool.false_ne_true
  | n + 1 => fun f hf d args t ht => by
    cases d with
    | zero => trivial
    | succ d =>
      unfold privateFails at hf
      show Out.Fails (match w.find ctx.self f with | none => _ | some fd => _)
      split
      · trivial
      · rename_i fd hfd
        simp only [hfd, Bool.and_eq_true, decide_eq_true_eq] at hf
        split
        · trivial
        · split
          · trivial
          · split
            case isFalse => trivial
            rename_i env _ _
            have r : (eval ⟨callN w d, w.fit⟩ (callee false ctx ctx.self) env fd.body t).Fails :=
              fails_run hg (privateFails_run hg n) fd.body env t hf.2 ht
            revert r; rw [hf.1]
            cases eval ⟨callN w d, w.fit⟩ (callee false ctx ctx.self) env fd.body t <;> exact id
end

unseal callN in
/-- **A guarded function succeeds only for callers that `g` accepts.** If `g` refuses the caller, every call returns an error
or is cut short, and so changes nothing. -/
theorem callN_guarded' {w : World} {p : Principal} {f : String} {g : Fn} {closedWorld : Bool}
    (h : guardedBy w p f g closedWorld = true) (d : Nat) (ctx : Ctx)
    (args : List Value) (s : State) (hg : Refuses w g ctx.self s) : (callN w d true ctx p f args s).Fails := by
  cases d with
  | zero => trivial
  | succ d =>
    unfold guardedBy at h
    show Out.Fails (match w.find p f with | none => _ | some fd => _)
    split
    · trivial
    · rename_i fd hfd
      simp only [hfd, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk, _⟩, hb⟩ := h
      split
      · trivial
      · split
        · trivial
        · split
          case isFalse => trivial
          rename_i env _ _
          have r : (eval ⟨callN w d, w.fit⟩ (callee true ctx p) env fd.body s).Fails :=
            fails_run (ctx := callee true ctx p) hg (privateFails_run (ctx := callee true ctx p) hg 5) fd.body env s hb .refl
          revert r; rw [hk]
          cases eval ⟨callN w d, w.fit⟩ (callee true ctx p) env fd.body s with
          | ok v t | ret v t => rintro (rfl | ⟨e, rfl⟩) <;> first | trivial | exact .inr ⟨e, rfl⟩
          | abort | stuck => exact fun _ => trivial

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
