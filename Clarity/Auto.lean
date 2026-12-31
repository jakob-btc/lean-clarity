import Clarity.Test
import Clarity.Load

/-!
# Proofs without help

The tactics for the proofs that `clarity prove --proof` writes. `clarity_formula` turns a property into a formula about what storage holds.
`clar_keep` runs a function and leaves, for each way that it can end, what is to be shown of the storage. `clar_leaf` tries to show it.
-/
namespace Clarity

namespace Out
theorem yes_ok (v s) : (Out.ok v s).Yes = (v = .bool true) := by simp [Yes]
theorem yes_ret (v s) : (Out.ret v s : Out Value).Yes = False := by simp [Yes]
theorem yes_abort (e s) : (Out.abort e s : Out Value).Yes = False := by simp [Yes]
theorem yes_stuck (w) : (Out.stuck w : Out Value).Yes = False := by simp [Yes]
theorem yes_ite {c : Prop} [Decidable c] (a b : Out Value) : (if c then a else b).Yes = ((c → a.Yes) ∧ (¬c → b.Yes)) := by
  split <;> simp [*]
theorem yes_congr {x y : Out Value} (h : x = y) : x.Yes = y.Yes := by rw [h]
section
variable {α : Type} (P : State → Prop)
theorem then_ok (v s) : (Out.ok v s : Out α).Then P = P s := rfl
theorem then_ret (v s) : (Out.ret v s : Out α).Then P = P s := rfl
theorem then_abort (e s) : (Out.abort e s : Out α).Then P = True := rfl
theorem then_stuck (w) : (Out.stuck w : Out α).Then P = True := rfl
theorem then_congr {x y : Out α} (h : x = y) : x.Then P = y.Then P := by rw [h]
theorem then_ite {c : Prop} [Decidable c] {a b : Out α} (ha : c → a.Then P) (hb : ¬c → b.Then P) : (if c then a else b).Then P := by
  split <;> first | exact ha ‹_› | exact hb ‹_›
end
end Out

theorem openCall_run (W h inter ctx p f args s) : openCall W h inter ctx p f args s = match W.find p f with
    | none => .stuck (.illTyped "no such function")
    | some fd =>
      if inter = true ∧ fd.kind = .priv then .stuck (.illTyped "private function") else
      match bindParams fd.params args with
      | none => .stuck (.illTyped "argument count")
      | some env =>
        if takes fd.types args = true then closeCall fd.kind s (eval ⟨h, W.fit⟩ (callee inter ctx p) env fd.body s)
        else .abort .check s := rfl
@[clar_auto] theorem within_own (W ids base n ctx p f args s) :
    within W ids base (n + 1) false ctx p f args s = openCall W (within W ids base n) false ctx p f args s := by simp [within]
@[clar_auto] theorem within_other (W ids base n ctx p f args s) :
    within W ids base (n + 1) true ctx p f args s = if p ∈ ids then openCall W (within W ids base n) true ctx p f args s else base true ctx p f args s := by
  by_cases h : p ∈ ids <;> simp [within, h]

theorem foldVals_all {h : Caller} {ctx : Ctx} {f : String} {P : State → Prop} (hf : ∀ vs s, P s → (h false ctx ctx.self f vs s).Then P) : ∀ (vs : List Value) (a : Value) (s : State),
    P s → (foldVals h ctx f vs a s).Then P
  | [], _, _, hs => hs
  | _ :: vs, _, _, hs => (hf _ _ hs).step fun a t ht => foldVals_all hf vs a t ht
theorem mapVals_all {h : Caller} {ctx : Ctx} {f : String} {P : State → Prop} (hf : ∀ vs s, P s → (h false ctx ctx.self f vs s).Then P) : ∀ (rows : List (List Value)) (s : State),
    P s → (mapVals h ctx f rows s).Then P
  | [], _, hs => hs
  | _ :: rows, _, hs => (hf _ _ hs).step fun _ t ht => (mapVals_all hf rows t ht).step fun _ _ hu => hu
theorem filterVals_all {h : Caller} {ctx : Ctx} {f : String} {P : State → Prop} (hf : ∀ vs s, P s → (h false ctx ctx.self f vs s).Then P) : ∀ (vs : List Value) (s : State),
    P s → (filterVals h ctx f vs s).Then P
  | [], _, hs => hs
  | _ :: vs, _, hs => (hf _ _ hs).step fun _ t ht => by
      split
      · exact (filterVals_all hf vs t ht).step fun _ _ hu => hu
      · trivial

section
open Lean Meta Simp

/-! ## Reading terms -/

partial def principal? (e : Lean.Expr) : Option Principal := match e.consumeMData.getAppFnArgs with
  | (``Principal.contract, #[c, n]) => match c.nat?, n.consumeMData with | some c, .lit (.strVal n) => some (.contract c n) | _, _ => none
  | (``Principal.standard, #[c]) => c.nat?.map .standard
  | _ => none
def string? (e : Lean.Expr) : Option String := match e.consumeMData with | .lit (.strVal n) => some n | _ => none

unsafe def worldOf' (w : Lean.Expr) : MetaM (Option World) := do
  let .const n _ := w.consumeMData | return none
  return some (← evalConst World n)
@[implemented_by worldOf'] opaque worldOf (w : Lean.Expr) : MetaM (Option World)

/-- The constant for a function of a world made by `clarity_world`, and the function. -/
def fnOf (w : Lean.Expr) (p : Principal) (f : String) : MetaM (Option (Lean.Expr × FnDef)) := do
  let some world ← worldOf w | return none
  let .const n _ := w.consumeMData | return none
  let some i := world.findIdx? (·.id = p) | return none
  let some v := (← getConstInfo n).value? | return none
  let mut l := v
  for _ in [0:i] do l := l.appArg!
  let .const c _ := l.appFn!.appArg! | return none
  let some fd := world.find p f | return none
  return some (.const (c.getPrefix ++ Name.mkSimple f) [], fd)

/-- `w ++ o`, or `w` alone. -/
def ours (w : Lean.Expr) : Lean.Expr × Option Lean.Expr := match w.consumeMData.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, w, o]) => (w, some o)
  | _ => (w, none)

/-- What a variable or map is declared as. -/
simproc_decl runTypes (World.varType _ _ _) := fun e => do
  let_expr World.varType w c n := (← instantiateMVars e).consumeMData | return .continue
  let (some p, some m, some world) := (principal? c, string? n, ← worldOf w) | return .continue
  let rhs := toExpr (world.varType p m)
  return .done { expr := rhs, proof? := ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq e rhs) }
simproc_decl runMapTypes (World.mapType _ _ _) := fun e => do
  let_expr World.mapType w c n := (← instantiateMVars e).consumeMData | return .continue
  let (some p, some m, some world) := (principal? c, string? n, ← worldOf w) | return .continue
  let rhs := toExpr (world.mapType p m)
  return .done { expr := rhs, proof? := ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq e rhs) }
simproc_decl runNftTypes (World.nftType _ _ _) := fun e => do
  let_expr World.nftType w c n := (← instantiateMVars e).consumeMData | return .continue
  let (some p, some m, some world) := (principal? c, string? n, ← worldOf w) | return .continue
  let rhs := toExpr (world.nftType p m)
  return .done { expr := rhs, proof? := ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq e rhs) }

def typed? (s : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  unless s.isFVar do return none
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``World.Typed 2 && t.appArg! == s then return some (t.appFn!.appArg!, d.toExpr)
  return none

/-! ## Rules for the simplifier -/

/-- A function of `w`. The kernel checks that it is the one. -/
simproc_decl runFind (World.find _ _ _) := fun e => do
  let_expr World.find w p f := (← instantiateMVars e).consumeMData | return .continue
  let (some q, some g) := (principal? p, string? f) | return .continue
  let (w, o?) := ours w
  let some world ← worldOf w | return .continue
  let done (rhs : Lean.Expr) : SimpM Step := do
    let h ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (mkApp3 (mkConst ``World.find) w p f) rhs)
    match o? with
    | none => return .visit { expr := rhs, proof? := h }
    | some o => if rhs.isAppOf ``Option.some then return .visit { expr := rhs, proof? := ← mkAppOptM ``find_append #[none, o, none, none, none, h] } else
      let hm ← mkDecideProof (← mkAppM ``Membership.mem #[mkApp (mkConst ``World.ids) w, p])
      return .visit { expr := rhs, proof? := ← mkEqTrans (← mkAppOptM ``find_ours #[none, o, none, f, hm]) h }
  match ← fnOf w q g with
  | some (c, _) => done (← mkAppM ``Option.some #[c])
  | none => if world.any (·.id = q) then done (← mkAppOptM ``Option.none #[mkConst ``FnDef]) else return .continue

/-- A call, once it is known which contract is called. -/
simproc_decl runOpenCall (openCall _ _ _ _ _ _ _ _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let args := e.getAppArgs
  if (principal? args[4]!).isNone then return .continue
  let h := mkAppN (mkConst ``openCall_run) args
  let some (_, _, rhs) := (← inferType h).eq? | return .continue
  return .visit { expr := rhs, proof? := h }

theorem mem_ids {w : World} {l : List Principal} (h : w.ids = l) (p : Principal) : (p ∈ w.ids) = (p ∈ l) := by rw [h]
attribute [clar_auto] List.mem_cons List.not_mem_nil or_false

/-- Is this one of our contracts? If the address isn't known, it may be each. -/
simproc_decl runIds (_ ∈ World.ids _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr Membership.mem _ _ _ ids p := e | return .continue
  let some world ← worldOf ids.appArg! | return .continue
  let some q := principal? p |
    let l := toExpr (world.map (·.id))
    let h ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq ids l)
    let h ← mkAppM ``mem_ids #[h, p]
    let some (_, _, rhs) := (← inferType h).eq? | return .continue
    return .visit { expr := rhs, proof? := h }
  if world.any (·.id = q) then return .done { expr := mkConst ``True, proof? := ← mkEqTrue (← mkDecideProof e) }
  else return .done { expr := mkConst ``False, proof? := ← mkEqFalse (← mkDecideProof (mkNot e)) }

/-- What a data variable holds, in parts. -/
simproc_decl readVar (State.var _ _ _) := fun e => do
  let_expr State.var s c n := (← instantiateMVars e).consumeMData | return .continue
  let some (w, h) ← typed? s | return .continue
  let (some p, some m) := (principal? (← whnfR c), string? n) | return .continue
  let some t := (← worldOf w).bind (·.varType p m) | return .continue
  let t := toExpr t
  let ht ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[t])) (← mkEq (mkApp3 (mkConst ``World.varType) w c n) (← mkAppM ``Option.some #[t]))
  let h ← mkAppM ``World.Typed.read_var #[h, ht]
  let some (_, _, rhs) := (← inferType h).eq? | return .continue
  return .visit { expr := rhs, proof? := h }

/-- An entry of a map, in parts. -/
simproc_decl readMap (State.map _ _ _ _) := fun e => do
  let_expr State.map s c n k := (← instantiateMVars e).consumeMData | return .continue
  let some (w, h) ← typed? s | return .continue
  let (some p, some m) := (principal? (← whnfR c), string? n) | return .continue
  let some t := (← worldOf w).bind (·.mapType p m) | return .continue
  let t := toExpr t
  let ht ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[t])) (← mkEq (mkApp3 (mkConst ``World.mapType) w c n) (← mkAppM ``Option.some #[t]))
  let h ← mkAppM ``World.Typed.read_map #[h, ht, k]
  let some (_, _, rhs) := (← inferType h).eq? | return .continue
  return .visit { expr := rhs, proof? := h }

simproc_decl readNft (State.nft _ _ _ _) := fun e => do
  let_expr State.nft s c n k := (← instantiateMVars e).consumeMData | return .continue
  unless s.isFVar do return .continue
  let h := mkApp4 (mkConst ``State.read_nft) s c n k
  let some (_, _, rhs) := (← inferType h).eq? | return .continue
  return .visit { expr := rhs, proof? := h }

def floats : List Name := [``settle, ``Out.ended, ``Out.tried, ``Out.passed, ``Option.all, ``evalOp, ``evalPure, ``finish, ``closeCall, ``closeAsContract, ``Fit.close, ``Shape.holds, ``Shape.holdsFields, ``Value.items, ``Value.nat, ``Value.num, ``Value.flag,
  ``Value.who, ``Value.bytes, ``Value.text, ``Value.elems, ``Value.has, ``Value.fine, ``Value.inner, ``Value.part, ``Option.isSome, ``Option.getD]

/-- An `if` in the elements of a list. -/
partial def iteIn (e : Lean.Expr) : Option Lean.Expr :=
  if e.isAppOfArity ``ite 5 then some e else
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => (if a.isAppOfArity ``ite 5 then some a else none) <|> iteIn l
  | _ => none

/-- What looks at an `if` goes into its sides. -/
simproc_decl floatIte (_) := fun e => do
  let e := e.consumeMData
  let .const n _ := e.getAppFn | return .continue
  let args := e.getAppArgs
  let range ← if floats.contains n then pure (some (0, args.size)) else match ← getMatcherInfo? n with
    | some i => if args.size < i.arity then pure none else pure (some (i.getFirstDiscrPos, i.getFirstDiscrPos + i.numDiscrs))
    | none => pure none
  let some (a, b) := range | return .continue
  for i in [a:b] do
    if let some t := iteIn args[i]!.consumeMData then
      let_expr ite α c inst x y := t | continue
      let f ← withLocalDeclD `x α fun v => mkLambdaFVars #[v] (mkAppN e.getAppFn (args.set! i (args[i]!.replace fun u => if u == t then some v else none)))
      let h ← mkAppOptM ``apply_ite #[none, none, f, c, inst, x, y]
      let rhs ← mkAppOptM ``ite #[none, c, inst, (mkApp f x).headBeta, (mkApp f y).headBeta]
      return .visit { expr := rhs, proof? := ← mkExpectedTypeHint h (← mkEq e rhs) }
  return .continue

simproc_decl runYes (Out.Yes _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr Out.Yes x := e | return .continue
  let r ← simpRun x
  let proof? ← r.proof?.mapM fun _ => do mkAppOptM ``Out.yes_congr #[none, none, ← proofOf x r]
  let args := r.expr.getAppArgs
  let done (thm : Name) (given : Array Lean.Expr) : SimpM Result := do
    let step ← mkAppOptM thm (given.map some)
    let some (_, _, rhs) := (← inferType step).eq? | throwError "not an equation"
    return { expr := rhs, proof? := ← match proof? with
      | none => pure step
      | some h => mkEqTrans h step }
  for (c, thm) in [(``Out.ok, ``Out.yes_ok), (``Out.ret, ``Out.yes_ret), (``Out.abort, ``Out.yes_abort), (``Out.stuck, ``Out.yes_stuck)] do
    if r.expr.isAppOf c then
      if c == ``Out.stuck then trace[clarity.stuck] "the model has no answer: {args[1]!}"
      return .visit (← done thm args[1:].toArray)
  if r.expr.isAppOfArity ``ite 5 then return .visit (← done ``Out.yes_ite args[1:].toArray)
  return .done { expr := mkApp e.getAppFn r.expr, proof? }

/-- Where a run is `stuck` and the VM changes nothing either, or where it can't get to. In the second line, a value is of the wrong kind. The VM
checks the types of all contracts, but here another one may claim a trait with `impl-trait` and return something else. -/
def noGap : List String := ["no such function", "private function", "argument count", "public function result", "passed", "the call aborts, which ends the test",
  "try!", "unwrap!", "unwrap-err!", "match", "condition", "arithmetic on a non-uint", "arithmetic on a non-int"]

/-- `Out.Then` says nothing about a run for which the model has no answer. That has to be said once. -/
def warnGap (why : Lean.Expr) : MetaM Unit := do
  let_expr Stuck.illTyped what := why.consumeMData | return
  if let some what := string? what then
    -- the last is so only if a contract is missing. The one with the trait has to be on the chain, and a call to one that isn't there aborts
    if noGap.contains what || what.startsWith "a call through a trait needs the contract called" then return
  let said := MessageData.tagged `clarity.gap m!"the model can't follow one way through this function ({what}), so nothing is shown for it, and the VM may go on there. \
    See \"What a statement leaves open\" in docs/guide.md"
  unless (← getThe Core.State).messages.toList.any (·.data.hasTag (· == `clarity.gap)) do logWarning said

/-- `x.Then P`: run `x` up to the next open condition. -/
simproc_decl runThen (Out.Then _ _) := fun e => do
  let e := (← instantiateMVars e).consumeMData
  let_expr Out.Then α P x := e | return .continue
  let r ← simpRun x
  let proof? ← r.proof?.mapM fun _ => do mkAppOptM ``Out.then_congr #[α, P, none, none, ← proofOf x r]
  let args := r.expr.getAppArgs
  for (c, thm) in [(``Out.ok, ``Out.then_ok), (``Out.ret, ``Out.then_ret), (``Out.abort, ``Out.then_abort), (``Out.stuck, ``Out.then_stuck)] do
    if r.expr.isAppOf c then
      if c == ``Out.stuck then warnGap args[1]!
      let step ← mkAppOptM thm (#[some α, some P] ++ args[1:].toArray.map some)
      let rhs := if c == ``Out.stuck || c == ``Out.abort then mkConst ``True else (mkApp P args[2]!).headBeta
      return .done { expr := rhs, proof? := ← match proof? with
        | none => pure step
        | some h => mkEqTrans h step }
  return .done { expr := mkApp3 e.getAppFn α P r.expr, proof? }
end

@[clar_auto] theorem settle_ok (s a t) : settle s (.ok a t) = .ok a t := rfl
@[clar_auto] theorem settle_abort (s e t) : settle s (.abort e t) = .abort e s := rfl
@[clar_auto] theorem settle_ret (s v t) : settle s (.ret v t) = .ret v s := rfl
@[clar_auto] theorem settle_stuck (s x) : settle s (.stuck x) = .stuck x := rfl
attribute [clar_auto] runDeploy runInit principalCode Option.all_some Option.all_none
attribute [clar_auto] Shape.expand Shape.fields Shape.each Shape.holds Shape.holdsFields forArgs Option.isSome_some Option.isSome_none Option.getD_some Option.getD_none
  Value.tuple.injEq Value.some.injEq Value.list.injEq Value.utf8.injEq List.cons.injEq Prod.mk.injEq and_self implies_true ne_eq not_true_eq_false Nat.add_sub_cancel Nat.add_zero Nat.zero_add

theorem flip_eq {α : Sort u} (a b : α) : (a = b) = (b = a) := propext eq_comm
open Lean Meta Simp in
/-- `5 = x`, the other way round. As it stands it would be used to replace each `5` by `x`. -/
simproc_decl flipEq (_ = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  if a.hasFVar || a.hasMVar || a.hasLooseBVars || !b.hasFVar then return .continue
  let h ← mkAppM ``flip_eq #[a, b]
  let some (_, _, rhs) := (← inferType h).eq? | return .continue
  return .visit { expr := rhs, proof? := h }

syntax "clar_auto" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| clar_auto) => `(tactic| clar_auto [])
  | `(tactic| clar_auto [$ls,*]) => `(tactic| simp -dsimp -implicitDefEqProofs only [clar, flipEq, clar_auto, clar_find, ↓runThen, ↓runYes, ↓runBindIte, ↓runIte, ↓runFit, runFind, runIds, runOpenCall,
      readVar, readMap, readNft, floatIte, ctorEq, String.reduceEq, String.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, $ls,*])
/-- The same, where what one part of a formula says is known in the next. -/
macro "clar_auto_formula" : tactic => `(tactic| simp +contextual -dsimp -implicitDefEqProofs only [clar, flipEq, clar_auto, clar_find, ↓runThen, ↓runYes, ↓runBindIte, ↓runIte, ↓runFit, runFind, runIds, runOpenCall,
      readVar, readMap, readNft, floatIte, ctorEq, String.reduceEq, String.reduceLT, Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, forall_const, clar_logic])

/-- `clar_run`, where `W.Typed s` is known: what is read has its declared type, so nothing has to be said about each variable and map. A variable is
then `s.varOf c "name"`, and an entry `s.mapOf c "name" key` if `s.hasMap c "name" key`. -/
syntax "clar_run_typed" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| clar_run_typed) => `(tactic| clar_run [readVar, readMap, readNft, floatIte, Shape.expand, Shape.fields, Shape.each])
  | `(tactic| clar_run_typed [$ls,*]) => `(tactic| clar_run [readVar, readMap, readNft, floatIte, Shape.expand, Shape.fields, Shape.each, $ls,*])

/-! ## Properties as formulas -/

instance : Nonempty Principal := ⟨.standard 0⟩
instance : Nonempty (Out Value) := ⟨.stuck .depth⟩
theorem then_and (a b : Prop) : ((b → a) ∧ b) = (a ∧ b) := by simp only [eq_iff_iff]; exact ⟨fun h => ⟨h.1 h.2, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩
theorem and_then (a b : Prop) : (b ∧ (b → a)) = (b ∧ a) := by simp only [eq_iff_iff]; exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
attribute [clar_logic] decide_eq_true_eq decide_eq_false_iff_not Bool.and_eq_true Bool.or_eq_true Bool.not_eq_true' Nat.not_lt Nat.not_le
  Classical.not_not and_true true_and and_false false_and or_true true_or or_false false_or implies_true imp_false false_imp_iff not_true_eq_false not_false_eq_true

/-- What a read-only function that takes no other contract says: `true` for all arguments, whoever asks. -/
def Says (W : World) (p : Principal) (fd : FnDef) (s : State) (depth : Nat) : Prop := ∀ sender caller : Principal,
  forArgs fd.params fd.types fun env => (closeCall fd.kind s (eval ⟨callN W depth, W.fit⟩ ⟨sender, caller, p⟩ env fd.body s)).Yes

/-- Then every call to it returns `true`. -/
theorem Says.call {W : World} {p : Principal} {f : String} {fd : FnDef} {s : State} {depth : Nat} (h : Says W p fd s depth) (hf : W.find p f = some fd) (hk : fd.kind = .readOnly) (ctx : Ctx)
    {args : List Value} (hn : fd.params.length = args.length) (ht : takes fd.types args = true) : callN W (depth + 1) true ctx p f args s = .ok (.bool true) s := by
  have : ∃ env, bindParams fd.params args = some env := by
    clear ht
    generalize fd.params = ps at hn
    induction ps generalizing args with
    | nil => cases args <;> simp_all [bindParams]
    | cons p ps ih => cases args with
      | nil => cases hn
      | cons a as => obtain ⟨env, h⟩ := ih (by simpa using hn); exact ⟨(p, a) :: env, by simp [bindParams, h]⟩
  obtain ⟨env, hb⟩ := this
  obtain ⟨t, h⟩ := forArgs_use (h ctx.sender ctx.self) hb ht
  rw [callN_succ, hf]
  simp only [hk, reduceCtorEq, and_false, ite_false, hb, ht, ite_true, callee_true] at h ⊢
  rw [h]
  revert h; generalize eval _ _ _ _ _ = r
  cases r <;> simp [closeCall, finish] <;> intros <;> simp_all

open Lean Meta Elab Command in
/-- `clarity_formula P := world "SP….name" "invariant-…"` defines `P s`, what the property says of the storage of `s`, and proves `P.says`: if
that is so, the property holds in `s`. For a private function `test-…`, it is `P sender caller s t`: the test passes if `any-call` turns `s` into `t`. -/
elab "clarity_formula " x:ident " := " w:ident id:str f:str : command => liftTermElabM do
  let w ← realizeGlobalConstNoOverloadWithInfo w
  let p ← match Parse.contractId id.getString with | .ok p => pure p | .error e => throwErrorAt id e
  let some (c, fd) ← fnOf (mkConst w) p f.getString | throwErrorAt f "no such function"
  let name := (← getCurrNamespace) ++ x.getId
  let state := mkConst ``State
  let typed (s : Lean.Expr) := mkApp2 (mkConst ``World.Typed) (mkConst w) s
  -- `vars` are what the formula is about, and `known` the rest
  let define (vars known : Array Lean.Expr) (says : Lean.Expr) : Term.TermElabM Unit := do
    withLocalDeclD `Q (← mkArrow (mkSort .zero) (mkSort .zero)) fun q => do
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkApp q says)
      let [left] ← Tactic.run goal.mvarId! (do Tactic.evalTactic (← `(tactic| (unfold $(mkIdent says.getAppFn.constName!); clar_auto_formula; (try simp -implicitDefEqProofs only [flipEq, then_and, and_then, Nat.zero_le, forall_and, imp_and, forall_const, clar_logic]))))) | throwErrorAt x "the property isn't followed"
      let e := (← instantiateMVars (← left.getType)).consumeMData.appArg!
      let e := e.replace fun | .mdata _ e => some e | _ => none
      if (← instantiateMVars e).hasAnyFVar fun v => !vars.any (·.fvarId! == v) then throwErrorAt x "the property isn't followed to its end: {e}"
      addAndCompile <| .defnDecl { name, levelParams := [], type := ← mkForallFVars vars (mkSort .zero), value := ← mkLambdaFVars vars e, hints := .abbrev, safety := .safe }
      enableRealizationsForConst name
      withLocalDeclD `hq (mkApp q e) fun hq => do
        left.assign hq
        let pf ← mkLambdaFVars #[q, hq] (← instantiateMVars goal)
        let toSays ← withLocalDeclD `x (mkSort .zero) fun x => do mkLambdaFVars #[x] (← mkArrow e x)
        let same ← withLocalDeclD `h e fun h => mkLambdaFVars #[h] h
        withLocalDeclD `holds (mkAppN (mkConst name) vars) fun holds => do
          let value ← mkLambdaFVars (known ++ #[holds]) (mkApp (mkAppN pf #[toSays, same]).headBeta holds)
          let type ← mkForallFVars (known ++ #[holds]) says
          addDecl <| .thmDecl { name := name ++ `says, levelParams := [], type, value }
  withLocalDeclD `o (mkConst ``World) fun o => withLocalDeclD `d (mkConst ``Nat) fun d => withLocalDeclD `s state fun s => withLocalDeclD `h (typed s) fun h => do
    let W ← mkAppM ``HAppend.hAppend #[mkConst w, o]
    let depth ← mkAppM ``HAdd.hAdd #[d, mkNatLit 12]
    if fd.kind = .readOnly then define #[s] #[o, s, h, d] (← mkAppM ``Says #[W, toExpr p, c, s, depth]) else
    unless fd.kind = .priv do throwErrorAt f "a property is a read-only function, and a test is a private one"
    withLocalDeclD `sender (mkConst ``Principal) fun sender => withLocalDeclD `caller (mkConst ``Principal) fun caller =>
      withLocalDeclD `t state fun t => withLocalDeclD `h' (typed t) fun h' => do
        define #[sender, caller, s, t] #[o, sender, caller, s, t, h, h', d] (← mkAppM ``Relates #[W, mkApp (mkConst ``World.ids) (mkConst w), toExpr p, c, sender, caller, s, t, depth])

/-! ## Running a function -/


namespace Auto
open Lean Meta Elab Tactic

/-- The step that a run waits for. -/
partial def next (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Out.bind, #[_, _, x, _]) => next x
  | (``closeCall, #[_, _, x]) => next x
  | (``closeAsContract, #[_, _, _, x]) => next x
  | (``settle, #[_, x]) => next x
  | (``Out.ended, #[x]) | (``Out.tried, #[x]) => next x
  | _ => e

/-- Something of an unknown type that is looked at. -/
def unknown? (e : Lean.Expr) : MetaM (Option FVarId) := do
  unless e.getAppFn.isConst do return none
  let found (a : Lean.Expr) : MetaM (Option FVarId) := do
    for v in (collectFVars {} a).fvarIds do
      let t := (← instantiateMVars (← v.getType)).consumeMData
      if t.isConstOf ``Value || t.isConstOf ``Fit then return some v
    return none
  for a in looked (← getMatcherInfo? e.getAppFn.constName!) e do if let some v ← found a then return some v
  return none
where looked (i? : Option MatcherInfo) (e : Lean.Expr) : Array Lean.Expr := match i? with
  | some i => e.getAppArgs[i.getFirstDiscrPos : i.getFirstDiscrPos + i.numDiscrs]
  | none => e.getAppArgs

/-- What a run looks at and that has no form yet, like a field that isn't known to be there. -/
partial def open? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for a in unknown?.looked (← getMatcherInfo? e.getAppFn.constName!) e do if let some x ← within a then return some x
  return none
where within (a : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let a := a.consumeMData
  if a.hasLooseBVars || a.isLambda then return none
  let t := (← instantiateMVars (← inferType a)).consumeMData
  if a.isApp && !(← isConstructorApp a) && (t.isConstOf ``Value || t.isAppOf ``Option) then return some a
  if (← isConstructorApp a) then for b in a.getAppArgs do if let some x ← within b then return some x
  return none

structure Leaf where
  goal : MVarId
  known : Array Name

/-- Is `e` run in a public function? An abort in a test itself has to be seen. -/
partial def ends (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Out.ended, _) => true
  | (``Out.bind, #[_, _, x, _]) | (``closeCall, #[_, _, x]) | (``closeAsContract, #[_, _, _, x]) | (``settle, #[_, x]) | (``Out.tried, #[x]) => ends x
  | _ => false

/-- What calls to others keep, from `keep`. -/
def kept? : MetaM (Option Lean.Expr) := do
  let some d := (← getLCtx).findFromUserName? `keep | return none
  let t := (← instantiateMVars d.type).consumeMData
  return if t.isAppOfArity ``CallsKeep 3 then some t.appFn!.appArg! else none

abbrev RunM := StateRefT (Nat × Array Leaf) TacticM

def fresh (n : String) : RunM Name := do
  let k := (← get).1
  modify fun s => (s.1 + 1, s.2)
  return Name.mkSimple s!"{n}{k}"

def on (g : MVarId) (t : TacticM Unit) : RunM (List MVarId) := liftM (Tactic.run g t : TermElabM (List MVarId))

/-- A case for each side of an "or". -/
partial def sides (g : MVarId) (v : FVarId) : MetaM (List MVarId) := g.withContext do
  unless (← instantiateMVars (← v.getType)).consumeMData.isAppOfArity ``Or 2 do return [g]
  let n ← v.getUserName
  let mut out := []
  for s in ← g.cases v #[⟨true, [n]⟩, ⟨true, [n]⟩] do out := out ++ (← sides s.mvarId s.fields[0]!.fvarId!)
  return out

/-- Names of what is known of `Holds` on the way. -/
partial def go (g : MVarId) (known : Array Name) (fuel : Nat := 2000) : RunM Unit := do
  if fuel = 0 then throwError "too many steps: {known.size}"
  let rules ← known.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let [g] ← on g (do evalTactic (← `(tactic| try clar_auto [$rules,*]))) | return
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let_expr Out.Then _ P x := t |
      modify fun s => (s.1, s.2.push ⟨g, known⟩)
      return
    if x.isAppOfArity ``ite 5 then
      let [a, b] ← g.apply (mkConst ``Out.then_ite) | throwError "ite"
      for g in [a, b] do
        let n ← fresh "c"
        let (v, g) ← g.intro n
        for g in ← sides g v do go g (known.push n) (fuel - 1)
      return
    let e := next x
    -- an `if` further inside
    let mut settled : Array Lean.Expr := #[]
    for d in ← getLCtx do
      let t := (← instantiateMVars d.type).consumeMData
      settled := settled.push (if t.isAppOfArity ``Not 1 then t.appArg! else t)
    let whole := e.find? fun u => u.isAppOfArity ``ite 5 && !u.hasLooseBVars && !settled.contains (u.getArg! 1)
    let call (e : Lean.Expr) : Bool := match e.getAppFnArgs with
      | (``callN, #[_, d, _, _, _, _, _, _]) => d.isFVar
      | _ => false
    let isCall := call e || (match e.getAppFnArgs with | (``Fit.close, #[r, _, _]) => call r | _ => false)
    if let (``Fit.close, #[_, _, k]) := e.getAppFnArgs then if !isCall && !k.isFVar then
      -- what the VM says of the contract, if it isn't known
      let (vs, g) ← g.generalize #[{ expr := k, xName? := some (← fresh "fit") }]
      for s in ← g.cases vs[0]! do go s.mvarId known (fuel - 1)
      return
    let isLoop := e.isAppOf ``foldVals || e.isAppOf ``mapVals || e.isAppOf ``filterVals
    if isCall || isLoop then
      -- a test keeps nothing itself, but calls to others do
      let test := x.isAppOf ``Out.tried
      if test && !ends x then throwError "a loop in the test itself"
      let kept? ← if test then kept? else pure (some P)
      let some P := kept? | throwError "what others keep isn't known"
      let kept ← mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``Out.Then #[none, P, e])
      let args := e.getAppArgs
      if isCall then
        let gs ← on kept.mvarId! (do evalTactic (← `(tactic| first | refine $(mkIdent `keep) _ _ _ _ _ ?_ ?_ | refine Out.Then.close_fit _ ($(mkIdent `keep) _ _ _ _ _ ?_ ?_) | refine $(mkIdent `keep) _ _ _ _ _ ?_ ?_ ?_ | refine Out.Then.close_fit _ ($(mkIdent `keep) _ _ _ _ _ ?_ ?_ ?_))))
        for g in gs do g.withContext do
          let t := (← instantiateMVars (← g.getType)).consumeMData
          if t.isAppOf ``Holds then modify fun s => (s.1, s.2.push ⟨g, known⟩) else
            let left ← on g (do evalTactic (← `(tactic| first | assumption | exact List.not_mem_nil | exact trivial | decide +kernel | ((try dsimp only [callee]); first | assumption | decide +kernel | exact $(mkIdent `apart) _ (by decide +kernel)))))
            unless left.isEmpty do throwError "who acts isn't known: {t}"
      else
        let thm := if e.isAppOf ``foldVals then ``foldVals_all else if e.isAppOf ``mapVals then ``mapVals_all else ``filterVals_all
        let [each, start] ← on kept.mvarId! (do evalTactic (← if thm == ``foldVals_all then `(tactic| refine $(mkIdent thm) ?_ _ _ _ ?_) else `(tactic| refine $(mkIdent thm) ?_ _ _ ?_)))
          | throwError "loop: {args.size}"
        modify fun s => (s.1, s.2.push ⟨start, known⟩)
        let (vs, t, h, ht) := (← fresh "vs", ← fresh "t", ← fresh "h", ← fresh "typed")
        let [each] ← on each (do evalTactic (← `(tactic| (intro $(mkIdent vs) $(mkIdent t) $(mkIdent h); have $(mkIdent ht) := ($(mkIdent h)).typed; have $(mkIdent (h.appendBefore "holds")) := ($(mkIdent h)).holds; rw [within_own])))) | throwError "loop"
        enter each known (fuel - 1)
      let (r, h) := (← fresh "r", ← fresh "h")
      let g ← g.assert h (← inferType kept) kept
      let (hv, g) ← g.intro h
      let (_, _, g) ← g.withContext do g.generalizeHyp #[{ expr := e, xName? := some r }] #[hv]
      let gs ← on g (do evalTactic (← `(tactic| (cases $(mkIdent r):ident <;> try trivial))))
      for g in gs do
        let gs ← on g (do evalTactic (← `(tactic| (
          -- nothing is known of a call that aborts
          try simp only [Out.then_ok, Out.then_ret] at $(mkIdent h):ident
          try (have $(mkIdent (Name.mkSimple s!"typed{h}")) := ($(mkIdent h)).typed
               have $(mkIdent (Name.mkSimple s!"holds{h}")) := ($(mkIdent h)).holds)))))
        for g in gs do go g known (fuel - 1)
      return
    if let some i := whole then
      let c := i.getArg! 1
      let n ← fresh "c"
      let (a, b) ← g.byCases c n
      for g in [a.mvarId, b.mvarId] do go g (known.push n) (fuel - 1)
      return
    if let some v ← unknown? e then
      let gs ← g.cases v
      for g in gs do go g.mvarId known (fuel - 1)
      return
    if e.getAppFn.isConst then if let some a ← open? e then
      let (_, vs, g) ← g.generalizeHyp #[{ expr := a, xName? := some (← fresh "x"), hName? := some (← fresh "eq") }]
      for g in ← g.cases vs[0]! do go g.mvarId known (fuel - 1)
      return
    throwError "the run stops at {e}"
where
  /-- Take the arguments of a call to `f` apart, then run it. -/
  enter (g : MVarId) (known : Array Name) (fuel : Nat) : RunM Unit := g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let_expr Out.Then _ _ x := t | throwError "no call"
    let test := x.consumeMData.isAppOf ``Out.tried
    let x := if test then x.consumeMData.appArg! else x
    let_expr openCall W _ _ _ p f _ _ := x.consumeMData | throwError "no call: {x}"
    let p ← instantiateMVars (← whnfR p)
    let (some q, some n) := (principal? p, string? f) | throwError "no call to a known function: {p}"
    let (w, _) := ours W
    let some (c, fd) ← fnOf w q n | throwError "no function {n}"
    let found ← mkAppM ``Option.some #[c]
    let found ← mkExpectedTypeHint (← mkEqRefl found) (← mkEq (mkApp3 (mkConst ``World.find) w p f) found)
    let gs ← if test then on g (do evalTactic (← `(tactic| (refine openCall_tried (fd := $(← Term.exprToSyntax c)) (find_append $(← Term.exprToSyntax found)) $(mkIdent `types) ?_; simp -implicitDefEqProofs only [$(mkIdent c.constName!):ident, forArgs, Shape.each])))) else
      on g (do evalTactic (← `(tactic| (refine openCall_then (fd := $(← Term.exprToSyntax c)) (find_append $(← Term.exprToSyntax found)) ?_; simp -implicitDefEqProofs only [$(mkIdent c.constName!):ident, forArgs, Shape.each]))))
    let [g] := gs | throwError "enter"
    let mut g := g
    for x in fd.params do
      let (_, g') ← g.intro (← fresh (x.replace "-" "_"))
      g := g'
      if (← instantiateMVars (← g.getType)).consumeMData.isArrow then g := (← g.intro (← fresh "fits")).2
    go g known fuel
end Auto

open Lean Meta Elab Tactic in
/-- For a goal `(openCall … f …).Then (Holds w I)`, with `keep` for the calls to others: run `f`. What is left is `Holds w I` for each state in which
it can end or call others. Any other `(…).Then P` is run as it stands. -/
syntax "clar_keep" : tactic
open Lean Meta Elab Tactic in
@[inherit_doc tacticClar_keep]
elab "clar_keep_with" "[" known:ident,* "]" : tactic => do
  let known := known.getElems.map (·.getId)
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let call (e : Lean.Expr) := e.consumeMData.isAppOf ``openCall
  let isCall := t.isAppOfArity ``Out.Then 3 && (call t.appArg! || t.appArg!.consumeMData.isAppOf ``Out.tried && call t.appArg!.consumeMData.appArg!)
  let ((), (_, leaves)) ← (if isCall then Auto.go.enter g known 2000 else Auto.go g known 2000).run (0, #[])
  replaceMainGoal (leaves.map (·.goal)).toList

macro_rules | `(tactic| clar_keep) => `(tactic| clar_keep_with [])

/-! ## Showing what is left -/

theorem two_balances {s : State} (h : Balanced s) (c : Principal) (t : String) {a b : Principal} (hab : a ≠ b) : s.ft c t a + s.ft c t b ≤ s.supply c t := h.two c t hab
grind_pattern two_balances => Balanced s, s.ft c t a, s.ft c t b
theorem one_balance {s : State} (h : Balanced s) (c : Principal) (t : String) (a : Principal) : s.ft c t a ≤ s.supply c t := by simpa using h.ft c t [a] (by simp)
grind_pattern one_balance => Balanced s, s.ft c t a
theorem most_supply {s : State} (h : Balanced s) (c : Principal) (t : String) : s.supply c t ≤ maxUint := h.supply c t
grind_pattern most_supply => Balanced s, s.supply c t
theorem max_eq : maxUint = 340282366920938463463374607431768211455 := rfl
namespace Products
/-! For products and quotients, which `grind` knows little of. -/
theorem mul_bound {a b K L : Nat} (h : a ≤ K) (h' : b ≤ L) : a * b ≤ K * L := Nat.mul_le_mul h h'
scoped grind_pattern mul_bound => a * b, a ≤ K, b ≤ L
theorem div_mono {a b k : Nat} (h : a ≤ b) : a / k ≤ b / k := Nat.div_le_div_right h
scoped grind_pattern div_mono => a / k, b / k
theorem div_self {a k : Nat} : a / k ≤ a := Nat.div_le_self a k
scoped grind_pattern div_self => a / k
theorem div_pos {a k : Nat} (h : k ≤ a) (h' : 0 < k) : 0 < a / k := Nat.div_pos h h'
scoped grind_pattern div_pos => a / k
theorem mul_left {a b k : Nat} (h : a ≤ b) : a * k ≤ b * k := Nat.mul_le_mul_right k h
scoped grind_pattern mul_left => a * k, b * k
theorem mul_right {a b k : Nat} (h : a ≤ b) : k * a ≤ k * b := Nat.mul_le_mul_left k h
scoped grind_pattern mul_right => k * a, k * b
theorem lt_div {a k : Nat} (h : 0 < k) : a < k * (a / k) + k := Nat.lt_mul_div_succ a h
scoped grind_pattern lt_div => a / k
theorem div_le {a k : Nat} : k * (a / k) ≤ a := Nat.mul_div_le a k
scoped grind_pattern div_le => a / k
end Products
open Lean Meta Elab Tactic in
/-- What is known of all keys, for those at hand: each "for all" is also put down for the variables of its types. -/
elab "clar_at_hand" : tactic => liftMetaTactic fun g => g.withContext do
  let mut vars : Array (Lean.Expr × Lean.Expr) := #[]
  for d in ← getLCtx do unless d.isImplementationDetail do vars := vars.push (d.toExpr, (← instantiateMVars d.type).consumeMData)
  let out ← IO.mkRef (#[] : Array (Lean.Expr × Lean.Expr))
  let rec put (pf t : Lean.Expr) (whole : Bool) (fuel : Nat) : MetaM Unit := match fuel with
    | 0 => pure ()
    | fuel + 1 => do
      let t := t.consumeMData
      if let some (a, b) := t.and? then
        put (mkApp3 (mkConst ``And.left) a b pf) a whole fuel; put (mkApp3 (mkConst ``And.right) a b pf) b whole fuel
      else if let .forallE _ d b _ := t then
        if b.hasLooseBVars && !(← isProp d) then
          for (v, u) in vars do if u == d then put (mkApp pf v) (b.instantiate1 v) false fuel
        else unless whole do out.modify (·.push (t, pf))
      else unless whole do out.modify (·.push (t, pf))
  for (v, t) in vars do if ← isProp t then put v t true 40
  let all := (← out.get).extract 0 80
  let mut g := g
  for (t, pf) in all do g ← g.assert (← mkFreshUserName `at_hand) t pf
  return [(← g.introNP all.size).2]

/-- `grind`, then again with what is known of products and of the keys at hand. -/
macro "clar_close" : tactic => `(tactic| (have most := max_eq; first | decide +kernel | grind | (open Clarity.Products in grind) |
  ((repeat' apply And.intro) <;> (intros; clar_at_hand; first | decide +kernel | grind +splitImp | (open Clarity.Products in grind +splitImp)))))

open Lean Elab Tactic in
/-- `grind`, which says what it was to show. -/
elab "clar_grind" : tactic => do
  let g ← getMainGoal
  try evalTactic (← `(tactic| clar_close)) catch _ => throwError "not shown:\n{g}"

section
open Lean Meta
/-- The declared types of what is read in the goal, as facts. -/
def readFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut facts : Array (Lean.Expr × Lean.Expr) := #[]
  let t ← instantiateMVars (← g.getType)
  let found ← IO.mkRef (#[] : Array Lean.Expr)
  t.forEach fun e => do if (e.isAppOfArity ``State.varOf 3 || e.isAppOfArity ``State.mapOf 4) && !e.hasLooseBVars && !(← found.get).contains e then found.modify (·.push e)
  for e in ← found.get do
    let args := e.getAppArgs
    let some (w, h) ← typed? args[0]! | continue
    let (some p, some n, some world) := (principal? (← whnfR args[1]!), string? args[2]!, ← worldOf w) | continue
    let given (f : Name) (rhs : Lean.Expr) : MetaM Lean.Expr := do mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (mkApp3 (mkConst f) w args[1]! args[2]!) rhs)
    let pf ← if e.isAppOf ``State.varOf then
        let some t := world.varType p n | continue
        mkAppM ``World.Typed.fact_var #[h, ← given ``World.varType (toExpr (some t))]
      else
        let some t := world.mapType p n | continue
        mkAppM ``World.Typed.fact_map #[h, ← given ``World.mapType (toExpr (some t)), args[3]!]
    facts := facts.push (← inferType pf, pf)
  let mut g := g
  for (t, pf) in facts do g ← g.assert (← mkFreshUserName `fact) t pf
  return (← g.introNP facts.size).2

/-- Take the writes off, one after the other. What is left is that each writes a value of the declared type. -/
partial def typedGoals (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let_expr World.Typed w s := (← instantiateMVars (← g.getType)).consumeMData | throwError "typedGoals"
  let s := s.consumeMData
  let args := s.getAppArgs
  if s.isAppOfArity ``ite 5 then
    let l ← g.apply (← mkConstWithFreshMVarLevels ``iteInduction)
    let mut out := []
    for g in l do let (_, g) ← g.intro1; out := out ++ (← typedGoals (← g.change (← instantiateMVars (← g.getType)).headBeta))
    return out
  if s.isFVar then g.assumption; return []
  let some world ← worldOf w | throwError "no world"
  let some fromType := args[0]? | throwError "a state that isn't known: {s}"
  let typed (thm f : Name) (t : Principal → String → Option (Lean.Expr × Array Lean.Expr)) : MetaM (List MVarId) := do
    let (some p, some n) := (principal? (← whnfR args[1]!), string? args[2]!) | throwError "what is written isn't known"
    let some (t, ts) := t p n | throwError "no such variable or map: {n}"
    let rhs ← mkAppM ``Option.some #[t]
    let ht ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (mkApp3 (mkConst f) w args[1]! args[2]!) rhs)
    let before ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``World.Typed) w fromType)
    let gs ← g.apply (mkAppN (mkConst thm) (#[w, fromType, before] ++ args[1:].toArray ++ ts ++ #[ht]))
    return gs.filter (· != before.mvarId!) ++ (← typedGoals before.mvarId!)
  match s.getAppFn.constName? with
  | some ``State.setVar => typed ``World.Typed.setVar' ``World.varType fun p n => (world.varType p n).map fun t => (toExpr t, #[toExpr t])
  | some ``State.setMap => typed ``World.Typed.setMap' ``World.mapType fun p n => (world.mapType p n).map fun (t, u) => (toExpr (t, u), #[toExpr t, toExpr u])
  | some ``State.setNft => typed ``World.Typed.setNft' ``World.nftType fun p n => (world.nftType p n).map fun t => (toExpr t, #[toExpr t])
  | _ =>
    let some i ← args.findIdxM? fun a => return (← inferType a).isConstOf ``State | throwError "a state that isn't known: {s}"
    let before ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``World.Typed) w args[i]!)
    -- for any amounts: otherwise the kernel compares the balances too, and counts a number like 100000000 down
    let keeps ← forallTelescope (← inferType s.getAppFn) fun xs _ => do
      withLocalDeclD `h (mkApp2 (mkConst ``World.Typed) w xs[i]!) fun h => do
        let same (f : Name) := do mkEqRefl (mkApp (mkConst f) xs[i]!)
        mkLambdaFVars (xs.push h) (← mkAppOptM ``World.Typed.congr #[w, xs[i]!, mkAppN s.getAppFn xs, h, ← same ``State.var, ← same ``State.map, ← same ``State.nft])
    g.assign (mkAppN keeps (args.push before))
    typedGoals before.mvarId!

end

open Lean Elab Tactic Meta in
/-- For `w.Typed s`: what was written has its declared types. -/
elab "clar_types" : tactic => do
  let gs ← typedGoals (← getMainGoal)
  let mut out := #[]
  for g in gs do
    setGoals [g]
    evalTactic (← `(tactic| (intros; (try simp -implicitDefEqProofs only [Option.some.injEq, ctorEq, Nat.reduceEqDiff] at *); (try subst_vars))))
    for g in ← getUnsolvedGoals do
      setGoals [← readFacts g]
      evalTactic (← `(tactic| (
        try simp -implicitDefEqProofs only [Shape.holds, Shape.holdsFields, clar_auto, clar_logic, floatIte, ite_true, ite_false, ctorEq, Nat.reduceEqDiff, decide_true, Bool.and_true, Bool.true_and] at *
        try clar_grind)))
      out := out ++ (← getUnsolvedGoals)
  unless out.isEmpty do throwError "not shown to have its declared type:\n{goalsToMessageData out.toList}"
  setGoals []

open Lean Elab Tactic Meta in
/-- For `I s`, where `I` is made of the formulas `ps`: show each of them. What is known of the same formula often is enough, so that is tried first.
For a rule `R s t`, which compares two states, `ps` are other definitions that it uses. -/
elab "clar_show" i:ident "[" ps:ident,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let iName ← realizeGlobalConstNoOverloadWithInfo i
  let us ← ps.getElems.mapM fun p => `(Lean.Parser.Tactic.simpLemma| $p:ident)
  if (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.getAppNumArgs > 1 then
    let g ← getMainGoal
    let all := us.push (← `(Lean.Parser.Tactic.simpLemma| $i:ident))
    evalTactic (← `(tactic| simp -implicitDefEqProofs only [$all,*] at *))
    -- the last step can close the goal
    evalTactic (← `(tactic| try simp -implicitDefEqProofs only [clar, clar_state, clar_auto, clar_find, clar_logic, flipEq, floatIte, false_and, ite_true, ite_false, ctorEq, Nat.reduceEqDiff, String.reduceEq,
      Value.uint.injEq, Value.int.injEq, Value.bool.injEq, Value.principal.injEq, $ls,*] at *))
    for left in ← getUnsolvedGoals do
      setGoals [left]
      try evalTactic (← `(tactic| first | clar_close | (split <;> first | clar_close | (simp_all -implicitDefEqProofs [-reduceCtorEq, ctorEq, clar, clar_state, clar_auto]; done) | (simp_all -implicitDefEqProofs [-reduceCtorEq, ctorEq, clar, clar_state, clar_auto]; clar_close))))
      catch _ => throwError "not shown: {iName}\n{left}"
    unless ← g.isAssigned do throwError "not shown: {iName}"
    setGoals []
    return
  let holes ← us.mapM fun _ => `(?_)
  evalTactic (← if us.size = 1 then `(tactic| unfold $i) else `(tactic| (unfold $i; refine ⟨$holes,*⟩)))
  for (g, k) in (← getUnsolvedGoals).zipIdx do
    let name ← realizeGlobalConstNoOverload ps.getElems[k]!
    -- what is known: of the same formula, and of all
    let (own, all) ← g.withContext do
      let copy := (← mkFreshExprSyntheticOpaqueMVar (← g.getType)).mvarId!
      let mut own := copy
      let mut old := #[]
      for d in ← getLCtx do
        let t := (← instantiateMVars d.type).consumeMData
        unless t.isAppOfArity iName 1 do continue
        let mut pf := d.toExpr
        for _ in [0:k] do pf ← mkAppM ``And.right #[pf]
        if k + 1 < us.size then pf ← mkAppM ``And.left #[pf]
        own ← own.assert (← mkFreshUserName `own) (mkApp (mkConst name) t.appArg!) pf
        old := old.push d.fvarId
      let n := old.size
      let (_, o) ← own.introNP n
      own ← o.tryClearMany old
      return ((copy, own), g)
    let run (g : MVarId) (t : TSyntax `tactic) : TacticM Bool := do
      let saved ← saveState
      try
        let l ← Tactic.run g (evalTactic t) |>.run' {} {}
        if l.isEmpty then return true
        saved.restore; return false
      catch _ => saved.restore; return false
    let simps ← `(tactic| (
      simp -implicitDefEqProofs only [$us,*, clar, clar_state, clar_auto, clar_find, clar_logic, flipEq, runIds, floatIte, Option.all_some, Option.all_none, ite_true, ite_false, ctorEq, Nat.reduceEqDiff, String.reduceEq, Value.uint.injEq,
        Value.int.injEq, Value.bool.injEq, Value.principal.injEq, $ls,*]
      try simp -implicitDefEqProofs only [$us,*] at *
      try assumption))
    let mut done := false
    if us.size > 1 then
      if ← run own.2 (← `(tactic| ($simps; try clar_close))) then g.assign (← instantiateMVars (mkMVar own.1)); done := true
    unless done do if ← run all (← `(tactic| ((try simp -implicitDefEqProofs only [$i:ident] at *); $simps; try clar_close))) then done := true
    unless done do
      let saved ← saveState
      let left ← try Tactic.run all (evalTactic (← `(tactic| ((try simp -implicitDefEqProofs only [$i:ident] at *); $simps)))) |>.run' {} {} catch _ => pure [all]
      let said ← addMessageContext m!"not shown: {name}\n{goalsToMessageData left}"
      let said ← (all.withContext (addMessageContextFull said) : MetaM MessageData)
      saved.restore
      logError said
      admitGoal g
  setGoals []

/-- For `P s`, which follows from what is always so, and from the others. -/
macro "clar_derived" i:ident p:ident "[" ps:ident,* "]" : tactic => do
  let us ← (ps.getElems.push i).mapM fun p => `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(tactic| (
    intro s typed balanced holds
    unfold $p
    try simp -implicitDefEqProofs only [$us,*] at holds
    clar_grind))

/-- For `Holds w I s`. -/
macro "clar_leaf" i:ident "[" ps:ident,* "]" : tactic => `(tactic| first | assumption | (refine ⟨by clar_types, ?_⟩; clar_show $i [$ps,*] []))

open Lean Elab Tactic Meta in
/-- `clar_leaf` for every goal. Many ways through a function end alike, so a proof is used again where all that it needs is there. -/
elab "clar_leaves" i:ident "[" ps:ident,* "]" : tactic => do
  let mut shown : Array (Lean.Expr × Lean.Expr × Array FVarId) := #[]
  for g in ← getUnsolvedGoals do
    let t ← instantiateMVars (← g.getType)
    let ctx := (← g.getDecl).lctx
    if let some (_, pf, _) := shown.find? fun (u, _, vs) => u == t && vs.all ctx.contains then g.assign pf else
      setGoals [g]
      evalTactic (← `(tactic| clar_leaf $i [$ps,*]))
      let pf ← instantiateMVars (mkMVar g)
      unless pf.hasExprMVar || pf.hasSorry do shown := shown.push (t, pf, (collectFVars {} pf).fvarIds)
  setGoals []

/-- A test that compares two states passes if nothing has changed. -/
macro "clar_same" p:ident "[" ps:ident,* "]" : tactic => do
  let us ← ps.getElems.mapM fun p => `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(tactic| (simp -implicitDefEqProofs only [$us,*] at *; unfold $p; first | clar_close | (simp -implicitDefEqProofs only [clar_logic, clar_auto]; done) | (simp_all -implicitDefEqProofs [-reduceCtorEq, ctorEq]; done)))

/-- For each end of a test at which it fails: what is known on the way rules that out. Before a call to others, `Holds w I s`. -/
macro "clar_test" i:ident "[" ps:ident,* "]" : tactic => do
  let us ← (ps.getElems.push i).mapM fun p => `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(tactic| first
    | clar_leaf $i [$ps,*]
    | exact ⟨by clar_types, rfl⟩
    | (exfalso
       try simp -implicitDefEqProofs only [$us,*] at *
       try simp -implicitDefEqProofs only [clar, clar_state, clar_auto, clar_find, clar_logic, flipEq, runIds, floatIte, false_and, ite_true, ite_false, ctorEq, Nat.reduceEqDiff, String.reduceEq,
         Value.uint.injEq, Value.int.injEq, Value.bool.injEq, Value.principal.injEq] at *
       try clar_close
       done))

/-! ## The other steps -/

section
variable {cells : List Cell} {s t : State} {c : Principal} {n : String}
theorem Same.varOf (h : Same cells s t) (hc : .var c n ∈ cells) : t.varOf c n = s.varOf c n := by simp [State.varOf, h.var c n hc]
theorem Same.hasMap (h : Same cells s t) (hc : .map c n ∈ cells) (k) : t.hasMap c n k = s.hasMap c n k := by simp [State.hasMap, h.map c n hc]
theorem Same.mapOf (h : Same cells s t) (hc : .map c n ∈ cells) (k) : t.mapOf c n k = s.mapOf c n k := by simp [State.mapOf, h.map c n hc]
theorem Same.hasNft (h : Same cells s t) (hc : .nft c n ∈ cells) (k) : t.hasNft c n k = s.hasNft c n k := by simp [State.hasNft, h.nft c n hc]
theorem Same.nftOf (h : Same cells s t) (hc : .nft c n ∈ cells) (k) : t.nftOf c n k = s.nftOf c n k := by simp [State.nftOf, h.nft c n hc]
theorem Later.parts (h : Later s t) : t.varOf = s.varOf ∧ t.hasMap = s.hasMap ∧ t.mapOf = s.mapOf ∧ t.hasNft = s.hasNft ∧ t.nftOf = s.nftOf := by
  obtain ⟨h1, h2, _, _, h3⟩ := h.storage
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext <;> simp only [State.varOf, State.hasMap, State.mapOf, State.hasNft, State.nftOf, h1, h2, h3]
variable {w : World}
theorem Blank.hasMap (h : Blank w s) (hc : c ∈ w.ids) (k) : s.hasMap c n k = false := by simp [State.hasMap, h.map c hc]
theorem Blank.hasNft (h : Blank w s) (hc : c ∈ w.ids) (k) : s.hasNft c n k = false := by simp [State.hasNft, h.nft c hc]
theorem Blank.ft_ (h : Blank w s) (hc : c ∈ w.ids) (p) : s.ft c n p = 0 := h.ft c hc n p
theorem Blank.supply_ (h : Blank w s) (hc : c ∈ w.ids) : s.supply c n = 0 := h.supply c hc n
theorem Blank.map_ (h : Blank w s) (hc : c ∈ w.ids) (k) : s.map c n k = none := h.map c hc n k
theorem Blank.nft_ (h : Blank w s) (hc : c ∈ w.ids) (k) : s.nft c n k = none := h.nft c hc n k
end

/-- It is enough to look at the `loud` functions. -/
theorem Steps.of {w : World} {depth : Nat} {who : Principal → Prop} {I : State → Prop} {quiet : List Fn} (loud : List Fn)
    (h : (w.all fun c => c.fns.all fun x => decide (x.2.kind ≠ .pub) || decide ((c.id, x.1) ∈ quiet) || decide ((c.id, x.1) ∈ loud)) = true)
    (hs : ∀ (o : World) (D : Nat), CallsKeep who (Holds w I) (callN (w ++ o) D) → ∀ f ∈ loud, ∀ ctx args s, who ctx.sender → Holds w I s →
      (openCall (w ++ o) (within (w ++ o) w.ids (callN (w ++ o) D) depth) true ctx f.1 f.2 args s).Then (Holds w I)) : Steps w depth who I quiet := by
  intro o D keep c hc x hx hk hq
  have := List.all_eq_true.1 (List.all_eq_true.1 h c hc) x hx
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact absurd hk h
  · exact absurd h hq
  · exact hs o D keep _ h

/-- As `Steps.of`, where no call comes from an account in `out`. -/
theorem StepsWithout.of {out : List Principal} {w : World} {depth : Nat} {who : Principal → Prop} {I : State → Prop} {quiet : List Fn} (loud : List Fn)
    (h : (w.all fun c => c.fns.all fun x => decide (x.2.kind ≠ .pub) || decide ((c.id, x.1) ∈ quiet) || decide ((c.id, x.1) ∈ loud)) = true)
    (hs : ∀ (o : World) (D : Nat), (∀ p ∈ w.ids, p ∉ out) → CallsKeepWithout out who (Holds w I) (callN (w ++ o) D) → ∀ f ∈ loud, ∀ ctx args s, ctx.self ∉ out →
      who ctx.sender → Holds w I s → (openCall (w ++ o) (within (w ++ o) w.ids (callN (w ++ o) D) depth) true ctx f.1 f.2 args s).Then (Holds w I)) :
    StepsWithout out w depth who I quiet := by
  intro o D apart keep c hc x hx hk hq
  have := List.all_eq_true.1 (List.all_eq_true.1 h c hc) x hx
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact absurd hk h
  · exact absurd h hq
  · exact hs o D apart keep _ h

macro "clar_about" i:ident "[" ps:ident,* "]" : tactic => do
  let us ← (ps.getElems.push i).mapM fun p => `(Lean.Parser.Tactic.simpLemma| $p:ident)
  `(tactic| (
    refine ⟨by decide +kernel, fun s t h hI => ?_⟩
    simp -implicitDefEqProofs only [$us,*] at hI ⊢
    simp (disch := decide +kernel) only [Same.varOf h, Same.hasMap h, Same.mapOf h, Same.hasNft h, Same.nftOf h, Same.ft h, Same.supply h, h.block.1, h.block.2.1, h.block.2.2.1, h.block.2.2.2.1, h.block.2.2.2.2]
    exact hI))

macro "clar_later" i:ident "[" ps:ident,* "]" : tactic => `(tactic| (
  intro s t typed l holds
  have h1 := l.time; have h2 := l.height; have h3 := l.burnHeight; have h4 := l.tenureHeight
  clar_show $i [$ps,*] [l.parts.1, l.parts.2.1, l.parts.2.2.1, l.parts.2.2.2.1, l.parts.2.2.2.2, l.storage.2.2.1, l.storage.2.2.2.1]))

open Lean Elab Tactic Meta in
/-- For `(World.deployAll (w ++ o) d w s).Then I`: the contracts `cs` of `w` are deployed, one after the other. -/
elab "clar_deployed" i:ident "[" ps:ident,* "]" w:ident : tactic => do
  evalTactic (← `(tactic| (intro d s blank; refine Out.Then.upto (deployAll_upto $w _ d 12 s) ?_)))
  let g ← getMainGoal
  g.withContext do
    let some world ← worldOf (mkConst (← realizeGlobalConstNoOverload w)) | throwErrorAt w "no such world"
    let_expr Out.Then α P x := (← instantiateMVars (← g.getType)).consumeMData | throwError "clar_deployed"
    let_expr runDeploy W h _ s := x.consumeMData | throwError "clar_deployed"
    let cs := toExpr (world.map fun c => (c.id, c.decls.vars, c.init))
    replaceMainGoal [← g.change (checkDefEq := false) (mkApp3 (← instantiateMVars (← g.getType)).consumeMData.getAppFn α P (mkApp4 (mkConst ``runDeploy) W h cs s))]
  evalTactic (← `(tactic| (
    have blank_map := fun c n k (hc : c ∈ World.ids $w) => Blank.map_ (n := n) blank hc k
    have blank_nft := fun c n k (hc : c ∈ World.ids $w) => Blank.nft_ (n := n) blank hc k
    have blank_ft := fun c n k (hc : c ∈ World.ids $w) => Blank.ft_ (n := n) blank hc k
    have blank_supply := fun c n (hc : c ∈ World.ids $w) => Blank.supply_ (n := n) blank hc
    clar_keep_with [blank_map, blank_nft, blank_ft, blank_supply]
    all_goals clar_show $i [$ps,*] [Blank.hasMap blank, Blank.hasNft blank, Blank.ft_ blank, Blank.supply_ blank, Blank.map_ blank, Blank.nft_ blank, State.varOf])))

end Clarity
