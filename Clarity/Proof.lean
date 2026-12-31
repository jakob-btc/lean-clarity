import Clarity.Eval
import Clarity.Attr

/-!
# Reasoning about runs

`Out.Sat Q` is the shape of every theorem: a finished run satisfies `Q`, an abort is allowed (the
transaction then changes nothing), and `stuck` is not. So one theorem covers both "if it succeeds,
then …" and "the model always has an answer".

`clar_run` executes a contract call symbolically, splitting on each condition it cannot decide.
-/
namespace Clarity

def Out.Sat (Q : Value → State → Prop) : Out Value → Prop
  | .ok v s => Q v s
  | .abort _ _ => True
  | .ret _ _ => False
  | .stuck _ => False

@[clar] theorem Out.sat_ok {Q v s} : (Out.ok v s).Sat Q = Q v s := rfl
@[clar] theorem Out.sat_abort {Q e s} : (Out.abort e s).Sat Q = True := rfl
@[clar] theorem Out.sat_ret {Q v s} : (Out.ret v s).Sat Q = False := rfl
@[clar] theorem Out.sat_stuck {Q w} : (Out.stuck w).Sat Q = False := rfl

/-- However a run ends, `P` holds of the state it leaves. -/
def Out.Leaves {α : Type} (P : State → Prop) : Out α → Prop
  | .ok _ s' | .ret _ s' | .abort _ s' => P s'
  | .stuck _ => True

section
variable {α : Type} (P : State → Prop)
@[clar] theorem Out.leaves_ok {v s} : (Out.ok v s : Out α).Leaves P = P s := rfl
@[clar] theorem Out.leaves_ret {v s} : (Out.ret v s : Out α).Leaves P = P s := rfl
@[clar] theorem Out.leaves_abort {e s} : (Out.abort e s : Out α).Leaves P = P s := rfl
@[clar] theorem Out.leaves_stuck {w} : (Out.stuck w : Out α).Leaves P = True := rfl
theorem leaves_congr {x y : Out α} (h : x = y) : x.Leaves P = y.Leaves P := by rw [h]
end

/-- What the check of a trait keeps. -/
theorem Fit.close_leaves {P : State → Prop} {r : Out Value} {s : State} (k : Fit) (hr : r.Leaves P) (hs : P s) : (k.close r s).Leaves P := by
  cases k with
  | declared => exact hr
  | differs => exact hs
  | unknown => trivial
  | fits t => cases r <;> first
    | exact hr
    | (show Out.Leaves P (if _ then _ else _); split <;> exact hr)

/-- Use a specification: name a call's outcome `x`, then learn what it can be. -/
theorem Out.Sat.use {Q : Value → State → Prop} {x y : Out Value} (hx : y = x) (h : y.Sat Q) :
    (∃ v s, x = .ok v s ∧ Q v s) ∨ ∃ e s, x = .abort e s := by
  subst hx
  cases y with
  | ok v s => exact .inl ⟨v, s, rfl, h⟩
  | abort e s => exact .inr ⟨e, s, rfl⟩
  | ret => exact h.elim
  | stuck => exact h.elim

theorem Out.Sat.imp {Q R : Value → State → Prop} {x : Out Value} (h : x.Sat Q) (hi : ∀ v s, Q v s → R v s) :
    x.Sat R := by
  cases x <;> first | exact hi _ _ h | exact h

/-- A transaction's final state, aborts included, from a specification that says "or an error". -/
theorem Out.Sat.result {A : State → Prop} {x : Out Value} {s : State} {good : Value}
    (h : x.Sat fun v s' => v = good ∧ A s' ∨ (∃ e, v = .err e) ∧ s' = s) :
    ((x.result s).1 = some good ∧ A (x.result s).2) ∨
      ((x.result s).1 = none ∨ ∃ e, (x.result s).1 = some (.err e)) ∧ (x.result s).2 = s := by
  cases x with
  | ok v t =>
    rcases h with ⟨rfl, h⟩ | ⟨⟨e, rfl⟩, rfl⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨.inr ⟨e, rfl⟩, rfl⟩
  | abort e t => exact .inr ⟨.inl rfl, rfl⟩
  | ret => exact h.elim
  | stuck => exact h.elim

section
variable {α β : Type} (f : α → State → Out β)
@[clar] theorem bind_ok (a : α) (s) : (Out.ok a s).bind f = f a s := rfl
@[clar] theorem bind_ret (v s) : (Out.ret v s : Out α).bind f = .ret v s := rfl
@[clar] theorem bind_abort (e s) : (Out.abort e s : Out α).bind f = .abort e s := rfl
@[clar] theorem bind_stuck (w) : (Out.stuck w : Out α).bind f = .stuck w := rfl
end

theorem bind_congr_first {α β : Type} {x y : Out α} (f : α → State → Out β) (h : x = y) :
    x.bind f = y.bind f := by rw [h]
theorem ite_congr_cond {α : Type} {c d : Prop} [Decidable c] [Decidable d] (a b : α)
    (h : c = d) : (if c then a else b) = (if d then a else b) := by subst h; congr
theorem sat_congr {Q} {x y : Out Value} (h : x = y) : x.Sat Q = y.Sat Q := by rw [h]

/-! ## Order of simplification

The simplifier would normally work on every subterm, including steps the run has not reached. These
procedures make it follow the run: the first step before the rest, a condition before its branches. -/
section
open Lean Meta Simp

def isOut (e : Lean.Expr) : Bool :=
  [``Out.ok, ``Out.ret, ``Out.abort, ``Out.stuck].any e.isAppOf

/-- Simplify, and drop the metadata that matching leaves around a result, which would hide it. -/
def simpRun (e : Lean.Expr) : SimpM Result := do
  let r ← simp e
  return { r with expr := r.expr.consumeMData }

/-- The proof in `r` that `e = r.expr`, with exactly that statement as its type. -/
def proofOf (e : Lean.Expr) (r : Result) : MetaM Lean.Expr := do
  mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr)

theorem ite_bind {α β : Type} {c : Prop} [Decidable c] (a b : Out α) (f : α → State → Out β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by split <;> rfl

/-- `x.bind f`: simplify `x`; look at `f` only once `x` has a result. With `inIte`, go on in both sides of an `if`. -/
def bindStep (inIte : Bool) (e : Lean.Expr) : SimpM Step := do
  let e := (← instantiateMVars e).consumeMData
  let_expr Out.bind _ β x f := e | return .continue
  let r ← simpRun x
  let proof? ← r.proof?.mapM fun _ => do mkAppM ``bind_congr_first #[f, ← proofOf x r]
  let args := r.expr.getAppArgs
  let then_ (rhs step : Lean.Expr) : SimpM Result := do
    return { expr := rhs, proof? := ← match proof? with
      | none => pure step
      | some h => mkEqTrans h step }
  let done (thm : Name) (rhs : Lean.Expr) : SimpM Result := do
    then_ rhs (← mkAppOptM thm (#[none, some β, some f] ++ args[1:].toArray.map some))
  if r.expr.isAppOf ``Out.ok then
    return .visit (← done ``bind_ok (mkApp2 f args[1]! args[2]!).headBeta)
  for (c, thm) in [(``Out.ret, ``bind_ret), (``Out.abort, ``bind_abort), (``Out.stuck, ``bind_stuck)] do
    if r.expr.isAppOf c then
      return .done (← done thm (mkAppN r.expr.getAppFn (args.set! 0 β)))
  if inIte && r.expr.isAppOfArity ``ite 5 then
    let (c, inst, a, b) := (args[1]!, args[2]!, args[3]!, args[4]!)
    let side (x : Lean.Expr) := mkAppN e.getAppFn (e.getAppArgs.set! 2 x)
    return .visit (← then_ (← mkAppOptM ``ite #[none, c, inst, side a, side b]) (← mkAppOptM ``ite_bind #[none, none, c, inst, a, b, f]))
  return .done { expr := mkAppN e.getAppFn (e.getAppArgs.set! 2 r.expr), proof? }

/-- `reduceCtorEq`, but not for numbers. For `x * 100000000 / y + 1 = 0` its proof makes the kernel unfold the product, which takes all the
memory there is. `Nat.reduceEqDiff` decides these with a lemma. -/
simproc_decl ctorEq (_ = _) := fun e => do
  if e.isAppOfArity ``Eq 3 && e.getAppArgs[0]!.consumeMData.isConstOf ``Nat then return .continue
  reduceCtorEq e

simproc_decl runBind (Out.bind _ _) := bindStep false
simproc_decl runBindIte (Out.bind _ _) := bindStep true

/-- `if c then … else …` between runs: decide `c`, or leave both branches alone. -/
simproc_decl runIte (ite _ _ _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr ite α c inst a b := e | return .continue
  unless α.isAppOf ``Out do return .continue
  let r ← simp c
  if r.expr.isTrue then
    return .visit { expr := a, proof? := ← mkAppOptM ``ite_eq_left_of_eq_true #[α, c, inst, a, b, ← proofOf c r] }
  if r.expr.isFalse then
    return .visit { expr := b, proof? := ← mkAppOptM ``ite_eq_right_of_eq_false #[α, c, inst, a, b, ← proofOf c r] }
  if r.expr == c then return .done { expr := e }
  let h ← proofOf c r
  let new ← mkAppOptM ``ite #[α, r.expr, none, a, b]
  let h ← mkAppOptM ``ite_congr_cond #[α, c, r.expr, inst, none, a, b, h]
  return .done { expr := new, proof? := h }

/-- Leave a call to a `clar_stop` function alone. -/
simproc_decl runStop (callN _ _ _ _ _ _ _ _) := fun e => do
  let some (Lean.Expr.lit (.strVal f)) := e.getAppArgs[5]? | return .continue
  let some p := e.getAppArgs[4]? | return .continue
  let_expr Principal.contract _ c := (← withDefault (whnf p)) | return .continue
  let Lean.Expr.lit (.strVal c) := c | return .continue
  if (clarStop.getState (← getEnv)).contains s!"{c}.{f}" then return .done { expr := e }
  return .continue

/-- Whether a known contract of a known world fits a trait. The result is computed, and the kernel checks it. -/
simproc_decl runFit (World.fit _ _ _ _) := fun e => do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasExprMVar then return .continue
  let k ← match (unsafe evalExpr Fit (mkConst ``Fit) e) with | m => m
  return .done { expr := toExpr k, proof? := ← mkExpectedTypeHint (← mkEqRefl (toExpr k)) (← mkEq e (toExpr k)) }

/-- Whether `evalOp` waits for more to be known of its arguments: `v > 5` can't go on while nobody knows that `v` is a number. -/
def waits (e : Lean.Expr) : MetaM Bool := do
  let table (e : Lean.Expr) (o : Name) : MetaM (Option Lean.Expr) := do
    let some r ← delta? e | return none
    let r := r.headBeta
    let r := match ← reduceMatcher? r with | .reduced r => r.headBeta | _ => r
    let some m ← matchMatcherApp? r | return none
    if m.discrs.size > 0 && (← whnfR (← inferType m.discrs[0]!)).isConstOf o then return some m.discrs[0]!
    return none
  if (← table e ``Op).isSome then return true
  -- the built-ins that don't look at the state have a table of their own
  let_expr evalOp _ o args _ := e | return false
  let_expr Op.pure p := (← whnfR o) | return false
  return (← table (mkApp2 (mkConst ``evalPure) p args) ``PureOp).isSome

/-- Leave an operation alone that waits. Unfolded, it would be the whole table of operations, with a case for each. -/
simproc_decl runOp (evalOp _ _ _ _) := fun e => do
  if ← waits (← instantiateMVars e).consumeMData then return .done { expr := e }
  return .continue

/-- `x.Sat Q`: run `x`, then state `Q` of its result without simplifying it. -/
simproc_decl runSat (Out.Sat _ _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr Out.Sat Q x := e | return .continue
  let r ← simpRun x
  let proof? ← r.proof?.mapM fun _ => do mkAppOptM ``sat_congr #[Q, none, none, ← proofOf x r]
  let args := r.expr.getAppArgs
  let done (thm : Name) (rhs : Lean.Expr) : SimpM Step := do
    let step ← mkAppOptM thm (#[some Q] ++ args[1:].toArray.map some)
    return .done { expr := rhs, proof? := ← match proof? with
      | none => pure step
      | some h => mkEqTrans h step }
  if r.expr.isAppOf ``Out.ok then return ← done ``Out.sat_ok (mkApp2 Q args[1]! args[2]!).headBeta
  if r.expr.isAppOf ``Out.abort then return ← done ``Out.sat_abort (mkConst ``True)
  if r.expr.isAppOf ``Out.ret then return ← done ``Out.sat_ret (mkConst ``False)
  if r.expr.isAppOf ``Out.stuck then
    trace[clarity.stuck] "the model has no answer: {args[1]!}"
    return ← done ``Out.sat_stuck (mkConst ``False)
  return .done { expr := mkApp2 e.getAppFn Q r.expr, proof? }

/-- `x.Leaves P`: run `x`, then state `P` of the state it leaves without simplifying it. -/
simproc_decl runLeaves (Out.Leaves _ _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr Out.Leaves α P x := e | return .continue
  let r ← simpRun x
  let proof? ← r.proof?.mapM fun _ => do mkAppOptM ``leaves_congr #[α, P, none, none, ← proofOf x r]
  let args := r.expr.getAppArgs
  for (c, thm) in [(``Out.ok, ``Out.leaves_ok), (``Out.ret, ``Out.leaves_ret), (``Out.abort, ``Out.leaves_abort),
      (``Out.stuck, ``Out.leaves_stuck)] do
    if r.expr.isAppOf c then
      let step ← mkAppOptM thm (#[some α, some P] ++ args[1:].toArray.map some)
      let rhs := if c == ``Out.stuck then mkConst ``True else (mkApp P args[2]!).headBeta
      return .done { expr := rhs, proof? := ← match proof? with
        | none => pure step
        | some h => mkEqTrans h step }
  return .done { expr := mkApp3 e.getAppFn α P r.expr, proof? }
end

@[clar] theorem callN_zero (w inter ctx p f args s) : callN w 0 inter ctx p f args s = .stuck .depth := by
  with_unfolding_all rfl
@[clar low] theorem callN_succ (w d inter ctx p f args s) :
    callN w (d + 1) inter ctx p f args s =
      match w.find p f with
      | none => .stuck (.illTyped "no such function")
      | some fd =>
        if inter = true ∧ fd.kind = .priv then .stuck (.illTyped "private function") else
        match bindParams fd.params args with
        | none => .stuck (.illTyped "argument count")
        | some env =>
          if takes fd.types args = true then closeCall fd.kind s (eval ⟨callN w d, w.fit⟩ (callee inter ctx p) env fd.body s)
          else .abort .check s := by with_unfolding_all rfl

/-- A call from another contract runs like one from inside, with the caller set. -/
theorem callN_ext (w d ctx p f args s) (h : ∀ fd, w.find p f = some fd → fd.kind ≠ .priv) :
    callN w (d + 1) true ctx p f args s = callN w (d + 1) false ⟨ctx.sender, ctx.self, p⟩ p f args s := by
  rw [callN_succ, callN_succ]
  cases hf : w.find p f with
  | none => rfl
  | some fd => simp [h fd hf, callee]

/-- A public function that returns an error changes nothing. -/
theorem callN_err {w d inter ctx p f args s e s'} (h : ∀ fd, w.find p f = some fd → fd.kind = .pub)
    (hx : callN w (d + 1) inter ctx p f args s = .ok (.err e) s') : s' = s := by
  rw [callN_succ] at hx
  cases hf : w.find p f with
  | none => simp [hf] at hx
  | some fd =>
    simp only [hf, h fd hf, reduceCtorEq, and_false, ite_false] at hx
    split at hx
    · cases hx
    · split at hx
      case isFalse => cases hx
      revert hx
      generalize eval _ _ _ _ _ = r
      cases r with
      | ok v t => cases v <;> simp [closeCall, finish] <;> intros <;> simp_all
      | ret v t => cases v <;> simp [closeCall, finish] <;> intros <;> simp_all
      | abort => simp [closeCall]
      | stuck => simp [closeCall]

/-- A public function that aborts changes nothing. -/
theorem callN_abort {w d inter ctx p f args s e s'} (h : ∀ fd, w.find p f = some fd → fd.kind = .pub)
    (hx : callN w d inter ctx p f args s = .abort e s') : s' = s := by
  cases d with
  | zero => rw [callN_zero] at hx; cases hx
  | succ d =>
    rw [callN_succ] at hx
    cases hf : w.find p f with
    | none => simp [hf] at hx
    | some fd =>
      simp only [hf, h fd hf, reduceCtorEq, and_false, ite_false] at hx
      split at hx
      · cases hx
      · split at hx
        case isFalse => cases hx; rfl
        revert hx
        generalize eval _ _ _ _ _ = r
        cases r with
        | ok v t | ret v t => cases v <;> simp [closeCall, finish]
        | abort => simp [closeCall]; intros; simp_all
        | stuck => simp [closeCall]

/-- What a specification of a public function says about the state it leaves, aborts included. -/
theorem Out.Sat.leaves {w d inter ctx p f args s} {Q : Value → State → Prop} {P : State → Prop}
    (h : (callN w d inter ctx p f args s).Sat Q) (hk : ∀ fd, w.find p f = some fd → fd.kind = .pub) (hq : ∀ v s', Q v s' → P s')
    (hs : P s) : (callN w d inter ctx p f args s).Leaves P := by
  cases hx : callN w d inter ctx p f args s with
  | ok v t => rw [hx] at h; exact hq _ _ h
  | ret v t => rw [hx] at h; exact h.elim
  | abort e t => exact callN_abort hk hx ▸ hs
  | stuck => trivial


@[clar] theorem closeCall_ok (k s v s') : closeCall k s (.ok v s') = finish k s v s' := rfl
@[clar] theorem closeCall_ret (k s v s') : closeCall k s (.ret v s') = finish k s v s' := rfl
@[clar] theorem closeCall_abort (k s e s') :
    closeCall k s (.abort e s') = .abort e (if k = .priv then s' else s) := rfl
@[clar] theorem closeCall_stuck (k s w) : closeCall k s (.stuck w) = .stuck w := rfl

attribute [clar] eval evalArgs foldVals mapVals filterVals evalOp arith step arithInt stepInt fits before allEq finish bindParams takes
  lookup transact mkFields insertField mergeFields evalPure overCap
  Shape.holds Shape.holdsAll Shape.holdsFields
  List.length_cons List.length_nil
  mkAllowances hasAll exceeded firstViolation violation covers movedTotal nftViolation nftAllowed nftOutside
  stxViolation stxExceeded stxTotal minOpt

/-! Sequences whose items are not all known. -/
attribute [clar] rows join bitwise hashWith hashInput Value.items Value.holds Value.ofItems Value.ofOption
  List.mem_cons List.not_mem_nil List.map_cons List.map_nil List.map_map Function.comp_def List.zipWith_cons_cons List.zipWith_nil_left List.zipWith_nil_right

@[clar] theorem callee_true (ctx c) : callee true ctx c = { sender := ctx.sender, caller := ctx.self, self := c } := rfl
@[clar] theorem callee_false (ctx c) : callee false ctx c = ctx := rfl

@[clar] theorem closeAsContract_ok (o as s v s') : closeAsContract o as s (.ok v s') =
    if hasAll as = true then .ok (.ok v) (s'.addMoved s) else
    match exceeded o as s' with
    | some i => .ok (.err (.uint i)) s
    | none => .ok (.ok v) (s'.addMoved s) := rfl
@[clar] theorem closeAsContract_ret (o as s v s') : closeAsContract o as s (.ret v s') =
    if hasAll as = true then .ret v (s'.addMoved s) else
    match exceeded o as s' with
    | some i => .ok (.err (.uint i)) s
    | none => .ret v (s'.addMoved s) := rfl
@[clar] theorem closeAsContract_abort (o as s e s') : closeAsContract o as s (.abort e s') =
    if hasAll as = true then .abort e (s'.addMoved s) else
    match exceeded o as s' with
    | some i => .ok (.err (.uint i)) s
    | none => .abort e (s'.addMoved s) := rfl
@[clar] theorem Fit.close_declared (r s) : Fit.close r s .declared = r := rfl
@[clar] theorem Fit.close_fits (r s t) : Fit.close r s (.fits t) = r.bind fun v s => if t.holds v = true then .ok v s else .abort .check s := rfl
@[clar] theorem Fit.close_differs (r s) : Fit.close r s .differs = .abort .check s := rfl
@[clar] theorem Fit.close_unknown (r s) : Fit.close r s .unknown = .stuck (.illTyped "a call through a trait needs the contract called, and unless that has `impl-trait`, the one that defines the trait") := rfl

@[clar] theorem closeAsContract_stuck (o as s w) : closeAsContract o as s (.stuck w) = .stuck w := rfl

/-! ## Reading a state after a write -/
namespace State
variable (s u : State) (c c' p p' : Principal) (n n' t t' : String) (v k k' i i' : Value) (ov : Option Value) (o : Option Principal) (a : Nat)

@[clar] theorem var_setVar : (s.setVar c n v).var c' n' = if c' = c ∧ n' = n then some v else s.var c' n' := rfl
@[clar] theorem map_setMap : (s.setMap c n k ov).map c' n' k' =
    if c' = c ∧ n' = n ∧ k' = k then ov else s.map c' n' k' := rfl
@[clar] theorem ft_setFt : (s.setFt c t p a).ft c' t' p' = if c' = c ∧ t' = t ∧ p' = p then a else s.ft c' t' p' := rfl
@[clar] theorem supply_setSupply : (s.setSupply c t a).supply c' t' = if c' = c ∧ t' = t then a else s.supply c' t' := rfl
@[clar] theorem nft_setNft : (s.setNft c t i o).nft c' t' i' = if c' = c ∧ t' = t ∧ i' = i then o else s.nft c' t' i' := rfl
@[clar] theorem stx_setStx : (s.setStx p a).stx p' = if p' = p then a else s.stx p' := rfl
@[clar] theorem moved_move : (s.move p c t a).moved = (p, c, t, a) :: s.moved := rfl
@[clar] theorem nftMoved_moveNft : (s.moveNft p c t i).nftMoved = (p, c, t, i) :: s.nftMoved := rfl
@[clar] theorem stxMoved_moveStx : (s.moveStx p a).stxMoved = (p, a) :: s.stxMoved := rfl
@[clar] theorem moved_clear : s.clearMoved.moved = [] ∧ s.clearMoved.nftMoved = [] ∧ s.clearMoved.stxMoved = [] := ⟨rfl, rfl, rfl⟩
@[clar] theorem moved_add : (s.addMoved u).moved = s.moved ++ u.moved ∧ (s.addMoved u).nftMoved = s.nftMoved ++ u.nftMoved ∧
    (s.addMoved u).stxMoved = s.stxMoved ++ u.stxMoved := ⟨rfl, rfl, rfl⟩

/-! What each write leaves alone. -/
@[clar] theorem setVar_frame :
    (s.setVar c n v).map = s.map ∧ (s.setVar c n v).ft = s.ft ∧ (s.setVar c n v).supply = s.supply ∧
    (s.setVar c n v).nft = s.nft ∧ (s.setVar c n v).stx = s.stx ∧ (s.setVar c n v).moved = s.moved ∧
    (s.setVar c n v).nftMoved = s.nftMoved ∧ (s.setVar c n v).stxMoved = s.stxMoved ∧ (s.setVar c n v).time = s.time ∧
    (s.setVar c n v).height = s.height ∧ (s.setVar c n v).burnHeight = s.burnHeight ∧
    (s.setVar c n v).tenureHeight = s.tenureHeight ∧
    (s.setVar c n v).chain = s.chain ∧ (s.setVar c n v).stxSupply = s.stxSupply := by
  simp only [setVar, and_self]
@[clar] theorem setMap_frame :
    (s.setMap c n k ov).var = s.var ∧ (s.setMap c n k ov).ft = s.ft ∧ (s.setMap c n k ov).supply = s.supply ∧
    (s.setMap c n k ov).nft = s.nft ∧ (s.setMap c n k ov).stx = s.stx ∧ (s.setMap c n k ov).moved = s.moved ∧
    (s.setMap c n k ov).nftMoved = s.nftMoved ∧ (s.setMap c n k ov).stxMoved = s.stxMoved ∧
    (s.setMap c n k ov).time = s.time ∧ (s.setMap c n k ov).height = s.height ∧
    (s.setMap c n k ov).burnHeight = s.burnHeight ∧ (s.setMap c n k ov).tenureHeight = s.tenureHeight ∧
    (s.setMap c n k ov).chain = s.chain ∧ (s.setMap c n k ov).stxSupply = s.stxSupply := by
  simp only [setMap, and_self]
@[clar] theorem setFt_frame :
    (s.setFt c t p a).var = s.var ∧ (s.setFt c t p a).map = s.map ∧ (s.setFt c t p a).supply = s.supply ∧
    (s.setFt c t p a).nft = s.nft ∧ (s.setFt c t p a).stx = s.stx ∧ (s.setFt c t p a).moved = s.moved ∧
    (s.setFt c t p a).nftMoved = s.nftMoved ∧ (s.setFt c t p a).stxMoved = s.stxMoved ∧ (s.setFt c t p a).time = s.time ∧
    (s.setFt c t p a).height = s.height ∧ (s.setFt c t p a).burnHeight = s.burnHeight ∧
    (s.setFt c t p a).tenureHeight = s.tenureHeight ∧
    (s.setFt c t p a).chain = s.chain ∧ (s.setFt c t p a).stxSupply = s.stxSupply := by
  simp only [setFt, and_self]
@[clar] theorem setSupply_frame :
    (s.setSupply c t a).var = s.var ∧ (s.setSupply c t a).map = s.map ∧ (s.setSupply c t a).ft = s.ft ∧
    (s.setSupply c t a).nft = s.nft ∧ (s.setSupply c t a).stx = s.stx ∧ (s.setSupply c t a).moved = s.moved ∧
    (s.setSupply c t a).nftMoved = s.nftMoved ∧ (s.setSupply c t a).stxMoved = s.stxMoved ∧
    (s.setSupply c t a).time = s.time ∧ (s.setSupply c t a).height = s.height ∧
    (s.setSupply c t a).burnHeight = s.burnHeight ∧ (s.setSupply c t a).tenureHeight = s.tenureHeight ∧
    (s.setSupply c t a).chain = s.chain ∧ (s.setSupply c t a).stxSupply = s.stxSupply := by
  simp only [setSupply, and_self]
@[clar] theorem setNft_frame :
    (s.setNft c t i o).var = s.var ∧ (s.setNft c t i o).map = s.map ∧ (s.setNft c t i o).ft = s.ft ∧
    (s.setNft c t i o).supply = s.supply ∧ (s.setNft c t i o).stx = s.stx ∧ (s.setNft c t i o).moved = s.moved ∧
    (s.setNft c t i o).nftMoved = s.nftMoved ∧ (s.setNft c t i o).stxMoved = s.stxMoved ∧ (s.setNft c t i o).time = s.time ∧
    (s.setNft c t i o).height = s.height ∧ (s.setNft c t i o).burnHeight = s.burnHeight ∧
    (s.setNft c t i o).tenureHeight = s.tenureHeight ∧
    (s.setNft c t i o).chain = s.chain ∧ (s.setNft c t i o).stxSupply = s.stxSupply := by
  simp only [setNft, and_self]
@[clar] theorem stxSupply_set : (s.setStxSupply a).stxSupply = a := rfl
@[clar] theorem setStxSupply_frame :
    (s.setStxSupply a).var = s.var ∧ (s.setStxSupply a).map = s.map ∧ (s.setStxSupply a).ft = s.ft ∧
    (s.setStxSupply a).supply = s.supply ∧ (s.setStxSupply a).nft = s.nft ∧ (s.setStxSupply a).stx = s.stx ∧
    (s.setStxSupply a).moved = s.moved ∧ (s.setStxSupply a).nftMoved = s.nftMoved ∧
    (s.setStxSupply a).stxMoved = s.stxMoved ∧ (s.setStxSupply a).time = s.time ∧ (s.setStxSupply a).height = s.height ∧
    (s.setStxSupply a).burnHeight = s.burnHeight ∧ (s.setStxSupply a).tenureHeight = s.tenureHeight ∧
    (s.setStxSupply a).chain = s.chain := by
  simp only [setStxSupply, and_self]
@[clar] theorem setStx_frame :
    (s.setStx p a).var = s.var ∧ (s.setStx p a).map = s.map ∧ (s.setStx p a).ft = s.ft ∧ (s.setStx p a).supply = s.supply ∧
    (s.setStx p a).nft = s.nft ∧ (s.setStx p a).moved = s.moved ∧ (s.setStx p a).nftMoved = s.nftMoved ∧
    (s.setStx p a).stxMoved = s.stxMoved ∧ (s.setStx p a).time = s.time ∧ (s.setStx p a).height = s.height ∧
    (s.setStx p a).burnHeight = s.burnHeight ∧ (s.setStx p a).tenureHeight = s.tenureHeight ∧
    (s.setStx p a).chain = s.chain ∧ (s.setStx p a).stxSupply = s.stxSupply := by
  simp only [setStx, and_self]
@[clar] theorem move_frame :
    (s.move p c t a).var = s.var ∧ (s.move p c t a).map = s.map ∧ (s.move p c t a).ft = s.ft ∧
    (s.move p c t a).supply = s.supply ∧ (s.move p c t a).nft = s.nft ∧ (s.move p c t a).stx = s.stx ∧
    (s.move p c t a).nftMoved = s.nftMoved ∧ (s.move p c t a).stxMoved = s.stxMoved ∧ (s.move p c t a).time = s.time ∧
    (s.move p c t a).height = s.height ∧ (s.move p c t a).burnHeight = s.burnHeight ∧
    (s.move p c t a).tenureHeight = s.tenureHeight ∧
    (s.move p c t a).chain = s.chain ∧ (s.move p c t a).stxSupply = s.stxSupply := by
  simp only [move, and_self]
@[clar] theorem moveNft_frame :
    (s.moveNft p c t i).var = s.var ∧ (s.moveNft p c t i).map = s.map ∧ (s.moveNft p c t i).ft = s.ft ∧
    (s.moveNft p c t i).supply = s.supply ∧ (s.moveNft p c t i).nft = s.nft ∧ (s.moveNft p c t i).stx = s.stx ∧
    (s.moveNft p c t i).moved = s.moved ∧ (s.moveNft p c t i).stxMoved = s.stxMoved ∧ (s.moveNft p c t i).time = s.time ∧
    (s.moveNft p c t i).height = s.height ∧ (s.moveNft p c t i).burnHeight = s.burnHeight ∧
    (s.moveNft p c t i).tenureHeight = s.tenureHeight ∧
    (s.moveNft p c t i).chain = s.chain ∧ (s.moveNft p c t i).stxSupply = s.stxSupply := by
  simp only [moveNft, and_self]
@[clar] theorem moveStx_frame :
    (s.moveStx p a).var = s.var ∧ (s.moveStx p a).map = s.map ∧ (s.moveStx p a).ft = s.ft ∧
    (s.moveStx p a).supply = s.supply ∧ (s.moveStx p a).nft = s.nft ∧ (s.moveStx p a).stx = s.stx ∧
    (s.moveStx p a).moved = s.moved ∧ (s.moveStx p a).nftMoved = s.nftMoved ∧ (s.moveStx p a).time = s.time ∧
    (s.moveStx p a).height = s.height ∧ (s.moveStx p a).burnHeight = s.burnHeight ∧
    (s.moveStx p a).tenureHeight = s.tenureHeight ∧
    (s.moveStx p a).chain = s.chain ∧ (s.moveStx p a).stxSupply = s.stxSupply := by
  simp only [moveStx, and_self]
@[clar] theorem log_frame :
    (s.log v).var = s.var ∧ (s.log v).map = s.map ∧ (s.log v).ft = s.ft ∧ (s.log v).supply = s.supply ∧
    (s.log v).nft = s.nft ∧ (s.log v).stx = s.stx ∧ (s.log v).moved = s.moved ∧ (s.log v).nftMoved = s.nftMoved ∧
    (s.log v).stxMoved = s.stxMoved ∧ (s.log v).time = s.time ∧ (s.log v).height = s.height ∧
    (s.log v).burnHeight = s.burnHeight ∧ (s.log v).tenureHeight = s.tenureHeight ∧
    (s.log v).chain = s.chain ∧ (s.log v).stxSupply = s.stxSupply := by
  simp only [log, and_self]
@[clar] theorem clearMoved_frame :
    (s.clearMoved).var = s.var ∧ (s.clearMoved).map = s.map ∧ (s.clearMoved).ft = s.ft ∧ (s.clearMoved).supply = s.supply ∧
    (s.clearMoved).nft = s.nft ∧ (s.clearMoved).stx = s.stx ∧ (s.clearMoved).time = s.time ∧
    (s.clearMoved).height = s.height ∧ (s.clearMoved).burnHeight = s.burnHeight ∧
    (s.clearMoved).tenureHeight = s.tenureHeight ∧ (s.clearMoved).chain = s.chain ∧ (s.clearMoved).stxSupply = s.stxSupply := by
  simp only [clearMoved, and_self]
@[clar] theorem addMoved_frame :
    (s.addMoved u).var = s.var ∧ (s.addMoved u).map = s.map ∧ (s.addMoved u).ft = s.ft ∧ (s.addMoved u).supply = s.supply ∧
    (s.addMoved u).nft = s.nft ∧ (s.addMoved u).stx = s.stx ∧ (s.addMoved u).time = s.time ∧
    (s.addMoved u).height = s.height ∧ (s.addMoved u).burnHeight = s.burnHeight ∧
    (s.addMoved u).tenureHeight = s.tenureHeight ∧ (s.addMoved u).chain = s.chain ∧ (s.addMoved u).stxSupply = s.stxSupply := by
  simp only [addMoved, and_self]
end State

/-- At the start of an `as-contract?` or a transaction nothing has moved yet. -/
@[clar] theorem tooMuchMoved_clear (s : State) (o c : Principal) (t : String) (a : Nat) :
    tooMuchMoved s.clearMoved o c t a = decide (maxUint < a) := by simp [tooMuchMoved, State.clearMoved, movedTotal]

-- Rules about literals, booleans and constructors that the run needs.
attribute [clar] ite_true ite_false
  and_true true_and and_false false_and or_true true_or or_false false_or not_true_eq_false not_false_eq_true
  Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.or_true Bool.true_or Bool.or_false Bool.false_or
  Bool.not_true Bool.not_false decide_true decide_false decide_eq_true_eq Bool.not_eq_true' decide_eq_false_iff_not
  Bool.true_eq_false Bool.false_eq_true Principal.contract.injEq Principal.standard.injEq Value.principal.injEq
  Value.uint.injEq Value.int.injEq Value.buff.injEq Value.ascii.injEq Value.bool.injEq Value.ok.injEq Value.err.injEq Option.map_some Option.map_none
  List.nil_append List.cons_append Bool.and_eq_true Bool.or_eq_true eq_self

syntax "clar_step" ("[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? : tactic
macro_rules
  | `(tactic| clar_step) => `(tactic| simp -dsimp -implicitDefEqProofs only [clar_spec, clar, clar_find, ↓runStop, ↓runSat, ↓runLeaves, ↓runBind, ↓runIte, ↓runFit, ↓runOp, ctorEq, String.reduceEq, String.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte])
  | `(tactic| clar_step [$ls,*]) => `(tactic| simp -dsimp -implicitDefEqProofs only [clar_spec, clar, clar_find, ↓runStop, ↓runSat, ↓runLeaves, ↓runBind, ↓runIte, ↓runFit, ↓runOp, ctorEq, String.reduceEq, String.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, $ls,*])

/-- For a call with arguments that the theorem says nothing about. The VM checks their types first, so either the call aborts, or
they have their declared types, which `h` then says: that a `uint` is `.uint n` for some `n`, and so on. `obtain` takes `h` apart. -/
macro "clar_args " h:ident : tactic => `(tactic| (
  split
  rotate_left
  · first | (clar_step; done) | (simp only [Out.leaves_abort]; assumption) | assumption
  rename_i $h:ident
  try simp -implicitDefEqProofs only [clar_typed] at $h:ident
  try clar_step))

/-- Succeeds while a run is unfinished: the goal is `x.Sat Q` or `x.Leaves P`. -/
elab "clar_open" : tactic => do
  let goal := (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)).consumeMData
  unless goal.isAppOf ``Out.Sat || goal.isAppOf ``Out.Leaves do
    throwError "the run has finished"

/-- Succeeds if the next thing the run needs is a call to `f`: `clar_calls "transfer"`. -/
elab "clar_calls " f:str : tactic => do
  let goal ← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)
  let isCall (e : Lean.Expr) : Bool :=
    e.isAppOfArity ``callN 8 && e.getAppArgs[5]!.consumeMData == .lit (.strVal f.getString)
  unless (goal.find? isCall).isSome do throwError "no call to {f.getString}"

/-- Fails if the run waits at an operation, and says for what. -/
elab "clar_waits" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal := (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)).consumeMData
  unless goal.isAppOf ``Out.Sat || goal.isAppOf ``Out.Leaves do return
  let found ← IO.mkRef (none : Option Lean.Expr)
  goal.forEach fun e => do
    if (← found.get).isNone && e.isAppOfArity ``evalOp 4 && !e.hasLooseBVars then if ← waits e then found.set (some e)
  let some e ← found.get | return
  let args := e.getAppArgs[2]!
  let mut known : Array Lean.MessageData := #[]
  for d in ← Lean.getLCtx do
    if let some (_, a, b) := (← Lean.instantiateMVars d.type).eq? then
      if args.hasAnyFVar fun v => b.containsFVar v && !a.containsFVar v then known := known.push m!"\n  {d.type}"
  throwError "the run can't go on at {e.getAppArgs[1]!} with {args}, since the type of a value there isn't known{if known.isEmpty then m!"" else m!". What is known of it:{Lean.MessageData.joinSep known.toList m!""}"}\n\
    Say what it is, for instance with `h : s.var contract \"name\" = some (.uint n)`, and use that: `clar_run [h]`"

/-- Run to the end, splitting on every condition that is still open. Fails if a value's type would have to be known. -/
syntax "clar_run" (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? : tactic
macro_rules
  | `(tactic| clar_run) => `(tactic| ((try clar_step); repeat' (clar_open; split <;> try clar_step [*])) <;> clar_waits)
  | `(tactic| clar_run [$ls,*]) =>
    `(tactic| ((try clar_step [$ls,*]); repeat' (clar_open; split <;> try clar_step [$ls,*, *])) <;> clar_waits)

/-- Fails the build if a theorem has a gap or relies on anything beyond Lean's three standard axioms. -/
elab "check_axioms " t:ident : command => do
  let n ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo t)
  unless (← Lean.getEnv).find? n matches some (.thmInfo _) do throwError "{n} isn't a theorem, so nothing is proved"
  for a in ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end Clarity
