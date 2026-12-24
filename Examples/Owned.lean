import Examples.Contracts

/-!
# Only the owner can set the fee

Both halves are read off the source, so the same two lines work however long the function is.
-/
namespace Examples
open Clarity

abbrev owned := Owned.contract.id

/-- **Only the owner can set the fee, and that is all it changes.** -/
theorem set_fee (d : Nat) (sender caller : Principal) (args : List Value) (s s' : State) (v : Value)
    (run : contractCall world d sender caller owned "set-fee" args s = .ok (.ok v) s') :
    s.var owned "owner" = some (.principal caller) ∧ ChangedOnly [.var owned "fee"] s s' :=
  ⟨by simpa [Key.Admits, Who.Is] using contractCall_only (who := .caller) (keys := [.var owned "owner"]) (by decide +kernel) run,
    contractCall_changesOnly (by decide +kernel) run⟩

check_axioms set_fee
end Examples
