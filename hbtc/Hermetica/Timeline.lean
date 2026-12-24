import Hermetica.Access

/-!
# What can happen over time

A `Timeline` from one state to another is any number of calls, by anyone, and of things that happen outside these contracts, while the
clock only moves forward. `Rules` say what a theorem assumes on top of that. The default is nothing.
-/
namespace Hermetica
open Clarity

/-- To show what a call leaves, some more depth can be assumed. -/
theorem deeper {P : State → Prop} (n : Nat) {d : Nat} {inter : Bool} {ctx : Ctx} {p : Principal} {f : String} {args : List Value} {s : State}
    (h : (callN hbtc (d + n) inter ctx p f args s).Leaves P) : (callN hbtc d inter ctx p f args s).Leaves P := by
  by_cases k : ∃ r, callN hbtc d inter ctx p f args s = .stuck r
  · obtain ⟨r, k⟩ := k; rw [k]; trivial
  · rwa [callN_deeper (Nat.le_add_right d n) fun r e => k ⟨r, e⟩] at h

/-- The nine contracts that the access table covers. -/
def ours : List Principal := [controller, accounts, hq, reserve, reserveFund, token, vault, blacklist, feeCollector]

/-- What can change without a call to these contracts: anything but their own storage and hBTC, which only their own code can change. The
VM keeps the declared types everywhere. -/
structure Elsewhere (s t : State) : Prop where
  var : ∀ c ∈ ours, t.var c = s.var c
  map : ∀ c ∈ ours, t.map c = s.map c
  ft : t.ft token = s.ft token
  supply : t.supply token = s.supply token
  time : s.time ≤ t.time
  typed : Typed t

structure Rules where
  /-- Holds in every state on the way. -/
  states : State → Prop := fun _ => True
  /-- Holds of every call: the state before it, the transaction's sender, the caller and the function. -/
  calls : State → Principal → Principal → Fn → Prop := fun _ _ _ _ => True
  /-- Holds of everything that happens elsewhere: the states before and after. -/
  outside : State → State → Prop := fun _ _ => True

inductive Timeline (R : Rules) (s : State) : State → Prop
  | start : R.states s → Timeline R s s
  | call {t t' : State} {d : Nat} {sender caller : Principal} {r : Row} {f : String} {args : List Value} : Timeline R s t → r ∈ table →
      f ∈ r.fns → R.calls t sender caller (r.contract, f) →
      ((contractCall hbtc (d + 12) sender caller r.contract f args t).result t).2 = t' → R.states t' → Timeline R s t'
  | elsewhere {t t' : State} : Timeline R s t → Elsewhere t t' → R.outside t t' → R.states t' → Timeline R s t'

namespace Timeline
variable {R : Rules} {s t : State}

theorem typed (h0 : Typed s) (h : Timeline R s t) : Typed t := by
  induction h with
  | start => exact h0
  | elsewhere _ e => exact e.typed
  | call _ _ _ _ hr _ ih => subst hr; exact (ih.call ..).result ih

/-- The rules hold in the last state too. -/
theorem holds (h : Timeline R s t) : R.states t := by cases h <;> assumption

theorem time {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) : ((contractCall hbtc d sender caller r.contract f args s).result s).2.time = s.time :=
  Out.Leaves.result (P := fun t => t.time = s.time) ((access hr hf d sender caller args s h).1.imp fun _ k => k.block.1) rfl

theorem clock (h0 : Typed s) (h : Timeline R s t) : s.time ≤ t.time := by
  induction h with
  | start => exact Nat.le_refl _
  | elsewhere _ e _ _ ih => exact Nat.le_trans ih e.time
  | call before hr hf _ e _ ih => subst e; rw [time hr hf _ _ _ _ _ (before.typed h0)]; exact ih
end Timeline

end Hermetica
