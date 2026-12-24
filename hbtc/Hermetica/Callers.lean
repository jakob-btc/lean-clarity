import Hermetica.Always

/-!
# Property 8: callers that aren't a matter of a role

Seven functions decide in their own way who may call them. Five are covered where the function is specified:
`cancel_redeem` (the claim's user), `redeem_peg_out` and `redeem_peg_out_many` (the claims' user, calling directly),
`fund_claim` (a manager, or anyone after the cooldown) and `request_auth` (no variable changes without the protocol role).
The other two are here.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- hBTC's `transfer`: only the sender of the coins, as signer or as caller, can move them. -/
theorem token_transfer (d : Nat) (sender caller : Principal) (a : Nat) (p q : Principal) (memo : Option Value) (s : State) (h : Typed s) :
    (contractCall hbtc (d + 6) sender caller token "transfer" [.uint a, .principal p, .principal q, memo.elim .none .some] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ (p = sender ∨ p = caller) ∧ TokenMoved token "hBTC" s p q a s') ∨ (∃ e, v = .err (.uint e)) ∧ s' = s :=
  hbtc_transfer d ⟨sender, caller, caller⟩ a p q memo s h

/-- `claim-owner`: only the waiting owner `q` can take over, and only once its time has come. -/
theorem claim_owner (d : Nat) (sender caller : Principal) (s : State) (o q : Principal) (ts : Nat)
    (ho : s.var hq "owner" = some (.principal o)) (hw : s.var hq "next-owner" = some (.tuple [("address", .principal q), ("ts", .uint ts)])) :
    (contractCall hbtc (d + 3) sender caller hq "claim-owner" [] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ q = caller ∧ ts ≤ s.time ∧ s'.var hq "owner" = some (.principal caller) ∧ ChangedOnly [.var hq "owner"] s s') ∨
        (∃ e, v = .err e) ∧ s' = s := by
  have keep := callN_changesOnly (w := hbtc) (p := hq) (f := "claim-owner") (cells := [.var hq "owner"]) (by decide +kernel) (d + 3)
    ⟨sender, caller, caller⟩ [] s
  revert keep
  generalize hx : contractCall hbtc (d + 3) sender caller hq "claim-owner" [] s = x
  intro keep
  change callN hbtc (d + 3) true ⟨sender, caller, caller⟩ hq "claim-owner" [] s = x at hx
  rw [hx] at keep
  suffices h : x.Sat fun v s' => (v = .ok (.bool true) ∧ q = caller ∧ ts ≤ s.time ∧ s'.var hq "owner" = some (.principal caller)) ∨
      (∃ e, v = .err e) ∧ s' = s by
    cases x with
    | ok v t => exact Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, keep⟩) id h
    | ret => exact h
    | abort => trivial
    | stuck => exact h
  subst hx
  clear keep
  simp only [clar_find] at *
  clar_run [ho, hw]
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, by simp_all, by assumption, by simp_all [State.setVar, State.log]⟩

check_axioms token_transfer
check_axioms claim_owner

end Hermetica
