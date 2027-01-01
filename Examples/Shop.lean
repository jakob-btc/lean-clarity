import Clarity

/-!
# Example: a shop that calls tokens nobody knows

A buyer names the token they pay with, so `o` below is any set of contracts, and a token may do anything.
-/
namespace Examples.Shop
open Clarity

clarity_contract Code from "Examples/shop.clar" at "SP000000000000000000002Q6VF78.shop" version 4
clarity_contract Coin from "Examples/coin.clar" at "SP000000000000000000002Q6VF78.coin" version 4
clarity_world world := [Code]
abbrev shop := Code.contract.id

variable {o : World} {d : Nat} {sender caller : Principal} {args : List Value} {s s' : State} {v : Value}

/-! ## Who can call what: nothing is assumed about `o` -/

/-- **Only an active admin can open or close the shop.** -/
theorem set_open_only (run : contractCall (world ++ o) d sender caller shop "set-open" args s = .ok (.ok v) s') :
    (Key.entryField shop "admins" "active").Admits s sender := by
  simpa [Who.Is] using contractCall_only_append (who := .sender) (keys := [.entryField shop "admins" "active"]) (by decide +kernel) run

/-- **Nothing is sold while the shop is closed.** -/
theorem buy_only_open (run : contractCall (world ++ o) d sender caller shop "buy" args s = .ok (.ok v) s') :
    s.var shop "open" = some (.bool true) := by
  simpa [Key.Admits, Who.Is] using contractCall_only_append (who := .sender) (keys := [.on shop "open"]) (by decide +kernel) run

/-! ## What a call changes, if the `transfer` that it calls leaves the shop alone -/

/-- **A sale changes only the list of sales**, whatever the token does elsewhere. -/
theorem buy_changes (calm : LeavesAlone world o ["transfer"]) :
    (contractCall (world ++ o) d sender caller shop "buy" args s).Leaves (SameHere world [.map shop "sales"] s) :=
  contractCall_changesHere (by decide +kernel) calm ..

/-- If the coin of the other examples is the only other contract, that holds. -/
theorem coin_calm : LeavesAlone world [Coin.contract] ["transfer"] := .of (by decide +kernel)

/-- **Only the owner can pay a sale back.** The check comes after the payment, so `onlyFor` can't tell. The three steps before it can be left out:
they change nothing here, if `transfer` doesn't, and can't end the call with a success. -/
theorem refund_only (calm : LeavesAlone world o ["transfer"]) (h : world.Typed s)
    (run : contractCall (world ++ o) d sender caller shop "refund" args s = .ok (.ok v) s') : s.var shop "owner" = some (.principal sender) := by
  refine Classical.byContradiction fun no => ?_
  have fails : (contractCall (world ++ o) d sender caller shop "refund" args s).Fails := by
    refine contractCall_fails_past (by simp only [clar_find]; rfl) calm 3 [] (cells := []) (by decide +kernel) fun d env env' t _ _ _ same => ?_
    obtain ⟨owner, h1, _⟩ := h.var shop "owner" rfl
    have h2 := same.var shop (by decide +kernel) "owner" (by simp)
    rw [h1] at h2 no
    have : owner ≠ .principal sender := fun e => no (by rw [e])
    simp only [clar_find] at h2 ⊢
    clar_run [h2, this.symm]
    exact .inr ⟨_, rfl⟩
  rw [run] at fails; rcases fails with e | ⟨_, e⟩ <;> cases e

check_axioms set_open_only
check_axioms buy_only_open
check_axioms buy_changes
check_axioms coin_calm
check_axioms refund_only
end Examples.Shop
