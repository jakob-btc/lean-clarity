import Clarity.Parts

/-!
# Properties about calls

A private function `test-…` says what a call may do: it may look at the state, make calls, and look again. It fails if it returns an error, or if
its own code aborts. If a public function that it calls aborts, then the test ends there and hasn't failed, since nothing has changed.
`any-call` in it stands for any call that whoever runs the test could have made instead.
-/
namespace Clarity

/-- An abort in a public function ends the test. Nothing is said of what would come after it. -/
def Out.ended : Out Value → Out Value
  | .abort _ _ => .stuck (.illTyped "the call aborts, which ends the test")
  | x => x

/-- The calls in a test, down to `n` deep: `base` runs the public functions and all contracts but `ids`, and `any` is what `any-call` does. -/
def testing (W : World) (ids : List Principal) (base : Caller) (any : Ctx → State → Out Value) : Nat → Caller
  | 0 => fun _ _ _ _ _ _ => .stuck .depth
  | n + 1 => fun inter ctx p f args s =>
    if p ∈ ids then match W.find p f with
      | none => .stuck (.illTyped "no such function")
      | some fd =>
        if fd.kind = .pub then (base inter ctx p f args s).ended else
        if inter = false ∧ f = "any-call" then any ctx s else openCall W (testing W ids base any n) inter ctx p f args s
    else (base inter ctx p f args s).ended

/-- `any-call` as a call of `f`, by whoever runs the test. -/
def anyCall (W : World) (D : Nat) (p : Principal) (f : String) (args : List Value) : Ctx → State → Out Value := fun ctx s =>
  match callN W D true ⟨ctx.sender, ctx.caller, ctx.caller⟩ p f args s with
  | .ok _ t | .ret _ t => .ok (.bool true) t
  | .abort _ _ => .stuck (.illTyped "the call aborts, which ends the test")
  | .stuck w => .stuck w
/-- `any-call` as it is written, which does nothing. -/
def noCall : Ctx → State → Out Value := fun _ s => .ok (.bool true) s

/-- Running the test `f` of `p`, with calls at most `D` deep. -/
def runTest (W : World) (ids : List Principal) (D : Nat) (any : Ctx → State → Out Value) (sender caller p : Principal) (f : String) (args : List Value) (s : State) : Out Value :=
  openCall W (testing W ids (callN W D) any D) false ⟨sender, caller, p⟩ p f args s

/-- The test returned no error, and its own code didn't abort. That is also so where the model has no answer, such as for too small a `D`. -/
def Out.Passes : Out Value → Prop
  | .ok (.ok _) _ | .ret (.ok _) _ | .stuck _ => True
  | _ => False

/-- What is left of a run that fails, and nothing of one that passes. -/
def Out.tried : Out Value → Out Unit
  | .ok (.ok _) _ | .ret (.ok _) _ => .stuck (.illTyped "passed")
  | .stuck w => .stuck w
  | .ok _ s | .ret _ s | .abort _ s => .ok () s

theorem Out.passes_of_tried {x : Out Value} (h : x.tried.Then fun _ => False) : x.Passes := by
  unfold Out.tried at h; split at h <;> first | trivial | exact h.elim
theorem Out.passes_iff {x : Out Value} : x.Passes ↔ x.tried.Then fun _ => False := ⟨fun h => by unfold Out.Passes at h; split at h <;> first | trivial | exact h.elim, passes_of_tried⟩

namespace Out
@[clar_auto] theorem ended_ok (v s) : (Out.ok v s).ended = .ok v s := rfl
@[clar_auto] theorem ended_ret (v s) : (Out.ret v s).ended = .ret v s := rfl
@[clar_auto] theorem ended_abort (e s) : (Out.abort e s).ended = .stuck (.illTyped "the call aborts, which ends the test") := rfl
@[clar_auto] theorem ended_stuck (w) : (Out.stuck w).ended = .stuck w := rfl
@[clar_auto] theorem tried_ok (v s) : (Out.ok (.ok v) s).tried = .stuck (.illTyped "passed") := rfl
@[clar_auto] theorem tried_err (v s) : (Out.ok (.err v) s).tried = .ok () s := rfl
@[clar_auto] theorem tried_abort (e s) : (Out.abort e s).tried = .ok () s := rfl
@[clar_auto] theorem tried_stuck (w) : (Out.stuck w).tried = .stuck w := rfl

theorem Upto.ended {x y : Out Value} (h : x.Upto y) : x.ended.Upto y.ended := by
  rcases h with ⟨w, rfl⟩ | rfl
  · exact .stuck
  · exact .rfl
theorem Upto.trans {α : Type} {x y z : Out α} (h : x.Upto y) (k : y.Upto z) : x.Upto z := by
  rcases h with ⟨w, rfl⟩ | rfl
  · exact .stuck
  · exact k
theorem Passes.upto {x y : Out Value} (h : x.Upto y) (hy : y.Passes) : x.Passes := by
  rcases h with ⟨w, rfl⟩ | rfl
  · trivial
  · exact hy
end Out

@[clar_auto] theorem testing_run (W ids base any n inter ctx p f args s) : testing W ids base any (n + 1) inter ctx p f args s =
    if p ∈ ids then match W.find p f with
      | none => .stuck (.illTyped "no such function")
      | some fd =>
        if fd.kind = .pub then (base inter ctx p f args s).ended else
        if inter = false ∧ f = "any-call" then any ctx s else openCall W (testing W ids base any n) inter ctx p f args s
    else (base inter ctx p f args s).ended := rfl
@[clar_auto] theorem noCall_run (ctx s) : noCall ctx s = .ok (.bool true) s := rfl

theorem testing_upto {W : World} {ids : List Principal} {h g : Caller} {any any' : Ctx → State → Out Value} (hh : ∀ i c p f vs s, (h i c p f vs s).Upto (g i c p f vs s))
    (ha : ∀ c s, (any c s).Upto (any' c s)) : ∀ (n k : Nat) i c p f vs s, (testing W ids h any n i c p f vs s).Upto (testing W ids g any' (n + k) i c p f vs s)
  | 0, _, _, _, _, _, _, _ => .stuck
  | n + 1, k, i, c, p, f, vs, s => by
    rw [show n + 1 + k = (n + k) + 1 by omega]; unfold testing
    split
    · split
      · exact .rfl
      · split
        · exact (hh ..).ended
        · split
          · exact ha ..
          · exact openCall_upto (testing_upto hh ha n k) ..
    · exact (hh ..).ended

/-- It is enough to run the test with the contracts of `w` open. -/
theorem runTest_passes {W : World} {ids : List Principal} {D n m : Nat} {any : Ctx → State → Out Value} {sender caller p : Principal} {f : String} {args : List Value} {s : State}
    (h : ((openCall W (testing W ids (within W ids (callN W D) n) any (D + m)) false ⟨sender, caller, p⟩ p f args s).tried).Then fun _ => False) :
    (runTest W ids D any sender caller p f args s).Passes :=
  .upto (openCall_upto (testing_upto (within_upto W ids D n D (Nat.le_refl _)) (fun _ _ => .rfl) D m) ..) (Out.passes_of_tried h)

theorem openCall_tried {W : World} {h : Caller} {ctx : Ctx} {p : Principal} {f : String} {args : List Value} {s : State} {fd : FnDef}
    (hf : W.find p f = some fd) (types : takes fd.types args = true)
    (hk : forArgs fd.params fd.types fun env => ((closeCall fd.kind s (eval ⟨h, W.fit⟩ ctx env fd.body s)).tried).Then fun _ => False) :
    ((openCall W h false ctx p f args s).tried).Then fun _ => False := by
  unfold openCall; rw [hf]; dsimp only
  rw [ite_eq_right (by simp)]
  cases hb : bindParams fd.params args with
  | none => trivial
  | some env => dsimp only; rw [types]; exact forArgs_use hk hb types

/-! ## Any call -/

/-- The run returns `true`. -/
def Out.Yes (x : Out Value) : Prop := ∃ s, x = .ok (.bool true) s

/-- `true` for a run that passes. -/
def Out.passed : Out Value → Out Value
  | .ok (.ok _) s | .ret (.ok _) s => .ok (.bool true) s
  | .ok _ s | .ret _ s | .abort _ s => .ok (.bool false) s
  | .stuck w => .stuck w
theorem Out.passes_of_passed {x : Out Value} (h : x.passed.Yes) : x.Passes := by
  obtain ⟨s, h⟩ := h; unfold Out.passed at h; split at h <;> first | trivial | cases h
namespace Out
@[clar_auto] theorem passed_ok (v s) : (Out.ok (.ok v) s).passed = .ok (.bool true) s := rfl
@[clar_auto] theorem passed_err (v s) : (Out.ok (.err v) s).passed = .ok (.bool false) s := rfl
@[clar_auto] theorem passed_abort (e s) : (Out.abort e s).passed = .ok (.bool false) s := rfl
@[clar_auto] theorem passed_stuck (w) : (Out.stuck w).passed = .stuck w := rfl
end Out

open Classical in
/-- `any-call` turns `s` into `t`, if whoever runs the test calls it, and the test has written nothing before. Of any other use nothing is known: that is `rest`. -/
noncomputable def turns (sender caller : Principal) (s t : State) (rest : Ctx → State → Out Value) : Ctx → State → Out Value := fun ctx u =>
  if ctx.sender = sender ∧ ctx.caller = caller ∧ u = s then .ok (.bool true) t else rest ctx u
@[clar_auto] theorem turns_run (sender caller p s t rest) : turns sender caller s t rest ⟨sender, caller, p⟩ s = .ok (.bool true) t := by simp [turns]

/-- The test `fd` of `p` passes if `any-call` turns `s` into `t`, for all arguments. -/
def Relates (W : World) (ids : List Principal) (p : Principal) (fd : FnDef) (sender caller : Principal) (s t : State) (depth : Nat) : Prop :=
  ∀ (base : Caller) (rest : Ctx → State → Out Value), forArgs fd.params fd.types fun env =>
    (closeCall fd.kind s (eval ⟨testing W ids base (turns sender caller s t rest) depth, W.fit⟩ ⟨sender, caller, p⟩ env fd.body s)).passed.Yes

/-- Then the test passes with a call that does so. -/
theorem Relates.passes {W : World} {ids : List Principal} {p : Principal} {f : String} {fd : FnDef} {sender caller : Principal} {s : State} {D m : Nat} {R : State → Prop}
    (hf : W.find p f = some fd) (says : ∀ t, R t → Relates W ids p fd sender caller s t (D + m)) (start : R s) {q : Principal} {g : String} {as : List Value}
    (h : (callN W D true ⟨sender, caller, caller⟩ q g as s).Then R) {args : List Value} (types : takes fd.types args = true) :
    (runTest W ids D (anyCall W D q g as) sender caller p f args s).Passes := by
  have : ∃ t, R t ∧ ∀ c u, (anyCall W D q g as c u).Upto (turns sender caller s t (anyCall W D q g as) c u) := by
    revert h; cases hr : callN W D true ⟨sender, caller, caller⟩ q g as s <;> intro h
    case ok _ t | ret _ t => exact ⟨t, h, fun c u => by
      unfold turns; split
      · obtain ⟨_, _, _⟩ := c; rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; simp only [anyCall, hr]; exact .rfl
      · exact .rfl⟩
    all_goals exact ⟨s, start, fun c u => by
      unfold turns; split
      · obtain ⟨_, _, _⟩ := c; rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; simp only [anyCall, hr]; exact .stuck
      · exact .rfl⟩
  obtain ⟨t, ht, hu⟩ := this
  refine .upto (openCall_upto (testing_upto (fun _ _ _ _ _ _ => .rfl) hu D m) ..) ?_
  have := says t ht (callN W D) (anyCall W D q g as)
  unfold openCall; rw [hf]; dsimp only
  rw [ite_eq_right (by simp)]
  cases hb : bindParams fd.params args with
  | none => trivial
  | some env => dsimp only; rw [types]; exact Out.passes_of_passed (forArgs_use this hb types)

/-- **One call from outside**, if none of `w` calls others: `loud` functions keep `J`, and the `silent` ones write only these cells, which `J` isn't about. -/
theorem callN_once {w o : World} {cells : List Cell} {J : State → Prop} {depth D : Nat} (hJ : About w cells J) (silent : List (Fn × List Cell)) (loud : List Fn)
    (hl : (w.all fun c => c.fns.all fun x => decide (x.2.kind ≠ .pub) || silent.any (fun f => decide (f.1 = (c.id, x.1))) || decide ((c.id, x.1) ∈ loud)) = true)
    (hq : (silent.all fun f => changesOnly w f.1.1 f.1.2 f.2 && cells.all fun c => decide (c ∉ f.2)) = true) {ctx : Ctx} {s : State}
    (step : ∀ f ∈ loud, ∀ args, (openCall (w ++ o) (within (w ++ o) w.ids (callN (w ++ o) D) depth) true ctx f.1 f.2 args s).Then (Holds w J))
    (hs : Holds w J s) {q : Principal} (ours : q ∈ w.ids) (g : String) (args : List Value) (typed : (callN (w ++ o) D true ctx q g args s).Then w.Typed) :
    (callN (w ++ o) D true ctx q g args s).Then (Holds w J) := by
  cases D with
  | zero => rw [callN_zero]; trivial
  | succ D =>
    cases hf : w.find q g with
    | none => rw [callN_open]; unfold openCall; rw [find_ours ours, hf]; trivial
    | some fd =>
      obtain ⟨c, hc, rfl, hx⟩ := find_some hf
      cases hk : fd.kind with
      | priv => rw [callN_open]; unfold openCall; rw [find_ours ours, hf]; simp [hk, Out.Then]
      | readOnly =>
        rw [callN_open]; unfold openCall; rw [find_ours ours, hf]
        dsimp only
        repeat' first | trivial | split
        rw [hk]; generalize eval _ _ _ _ _ = r
        cases r <;> first | exact hs | trivial
      | pub =>
        have := List.all_eq_true.1 (List.all_eq_true.1 hl c hc) _ (lookup_mem hx)
        simp only [hk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, ne_eq, not_true_eq_false, false_or] at this
        rcases this with ⟨f, hm, he⟩ | h
        · have := List.all_eq_true.1 hq _ hm
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, he] at this
          have k := callN_changesOnly_append this.1 o (D + 1) ctx args s
          generalize callN (w ++ o) (D + 1) true ctx c.id g args s = r at k typed
          cases r <;> first | exact ⟨typed, hJ.same _ _ (ChangedOnly.same k this.2) hs.holds⟩ | trivial
        · rw [callN_open]
          exact .upto (openCall_upto (within_upto (w ++ o) w.ids (D + 1) depth D (by omega)) ..) (step _ h args)

end Clarity
