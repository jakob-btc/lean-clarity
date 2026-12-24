import Examples.Contracts

/-!
# Only the owner can set the fee

`guardedBy` reads this off the source, so the same two lines work however long the function is.
-/
namespace Examples
open Clarity

abbrev owned := Owned.contract.id

/-- `check-is-owner` returns an error for anyone but the owner. -/
theorem refuses {s : State} {who : Principal} (h : s.var owned "owner" ≠ some (.principal who)) :
    Refuses world (owned, "check-is-owner") who s := by
  intro d inter ctx rest t hi ht
  rw [← ht.var _ _ (by simp)] at h
  have hs : (callee inter ctx owned).self = owned := by
    unfold callee; split
    · rfl
    · exact hi.resolve_left ‹_›
  cases rest with
  | cons =>
    simp only [clar_find, owned] at *
    rcases d with _ | d <;> clar_step [hs] <;> trivial
  | nil =>
    cases o : t.var owned "owner" with
    | none =>
      simp only [clar_find, owned] at *
      rcases d with _ | d <;> clar_step [hs, o] <;> trivial
    | some v =>
      have : ¬ Value.principal who = v := fun e => h (by rw [o, e])
      simp only [clar_find, owned] at *
      rcases d with _ | d <;> clar_step [hs, o, this] <;> first | trivial | exact .inr ⟨_, rfl⟩

/-- **Only the owner can set the fee, and that is all it changes.** -/
theorem set_fee (d : Nat) (sender caller : Principal) (args : List Value) (s s' : State) (v : Value)
    (run : contractCall world d sender caller owned "set-fee" args s = .ok (.ok v) s') :
    s.var owned "owner" = some (.principal caller) ∧ ChangedOnly [.var owned "fee"] s s' := by
  constructor
  · refine Classical.byContradiction fun h => ?_
    have := callN_guarded (w := world) (p := owned) (f := "set-fee") (by decide +kernel) d ⟨sender, caller, caller⟩ args s (refuses h)
    change (contractCall ..).Fails at this
    rw [run] at this
    rcases this with e | ⟨_, e⟩ <;> cases e
  · have := callN_changesOnly (w := world) (p := owned) (f := "set-fee") (cells := [.var owned "fee"]) (by decide +kernel) d
      ⟨sender, caller, caller⟩ args s
    change (contractCall ..).Keeps _ _ at this
    rw [run] at this
    exact this

check_axioms set_fee
end Examples
