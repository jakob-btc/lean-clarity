import Hermetica.Specs

/-!
# Specifications of the two shared operations

Paying sBTC out of a reserve, and reading the share price.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The displayed share price. -/
def price (s : State) : Nat :=
  if 0 < shares s then (totalAssets s - pendingFees s - pendingRf s) * 100000000 / shares s else 100000000

/-- The share price can be read: nothing underflows, and the product fits 128 bits. -/
def Priced (s : State) : Prop :=
  pendingFees s + pendingRf s ≤ totalAssets s ∧
  (0 < shares s → (totalAssets s - pendingFees s - pendingRf s) * 100000000 ≤ maxUint)

theorem share_price (d : Nat) (u v : Principal) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "get-share-price" [] s).Sat fun v s' =>
      v = .uint (price s) ∧ s' = s ∧ Priced s := by
  simp only [clar_find]
  clar_run [h]
  all_goals
    simp only [price, Priced, shares, clar_find, totalAssets, pendingFees, pendingRf, *, ite_true, ite_false, true_and,
      false_implies, true_implies, and_true]
    omega

/-- The same, read from another contract. -/
theorem share_price_ext (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) true ctx accounts "get-share-price" [] s).Sat fun v s' =>
      v = .uint (price s) ∧ s' = s ∧ Priced s := by
  rw [callN_ext _ _ _ _ _ _ _ (by simp only [clar_find]; rintro _ ⟨⟩; decide)]
  exact share_price d _ _ s h

/-- `a` sats moved from `r` to `q`: spendable balances, and nothing else that the accounting reads. -/
structure Paid (s : State) (r q : Principal) (a : Nat) (s' : State) : Prop where
  positive : a ≠ 0
  distinct : r ≠ q
  enough : a ≤ spendable s r
  var : s'.var = s.var
  map : s'.map = s.map
  supply : s'.supply = s.supply
  time : s'.time = s.time
  ft : ∀ c t p, s'.ft c t p =
    if c = sbtc ∧ t = "sbtc-token" ∧ p = q then spendable s q + a
    else if c = sbtc ∧ t = "sbtc-token" ∧ p = r then spendable s r - a
    else s.ft c t p

clar_stop "state-hbtc-v1.check-transfer-auth"
theorem pay (d : Nat) (ctx : Ctx) (r q : Principal) (a : Nat) (s : State) (h : Typed s)
    (hr : r = reserve ∨ r = reserveFund) :
    (callN hbtc (d + 7) true ctx r "transfer" [.principal sbtc, .uint a, .principal q] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ Paid s r q a s' ∨ ∃ e, v = .err e := by
  rcases hr with rfl | rfl <;> simp only [clar_find]
  all_goals
    clar_step [h, checked]
    split <;> clar_step [h, checked]
    split <;> clar_step [h, checked]
    · generalize hx : callN hbtc _ _ _ _ "check-transfer-auth" _ _ = x
      rcases Out.Sat.use hx (check_transfer _ _ _ _ h) with ⟨v, s', rfl, rfl, ⟨rfl, _⟩ | ⟨e, rfl⟩⟩ | ⟨e, s', rfl⟩ <;> clear hx
      · clar_run [h]
        all_goals first
          | exact .inr ⟨_, rfl⟩
          | refine .inl ⟨rfl, ‹_›, ‹_›, Nat.le_of_not_lt ‹_›, rfl, rfl, rfl, rfl, fun c t p => ?_⟩
            simp only [State.addMoved, State.move, State.setFt, State.clearMoved, State.log, clar_find]
            first | rfl | (repeat' split) <;> simp_all
      · clar_step; simp
      · clar_step
    · simp

theorem Paid.typed {s s' : State} {r q a} (p : Paid s r q a s') (h : Typed s) : Typed s' := h.congr p.var p.map

theorem Paid.num {s s' : State} {r q a} (p : Paid s r q a s') (n) : num s' n = num s n := by
  simp only [Hermetica.num, p.var]

clar_stop "reserve-hbtc-v1.transfer" "reserve-fund-hbtc-v1.transfer"

theorem fund_ne_reserve : reserveFund ≠ reserve := by decide

/-- Closes `OnlyChanged names s s'` when `s'` is written out as a chain of writes. -/
macro "only_changed" : tactic => `(tactic| (
  intro c n h
  simp only [State.log, State.setVar]
  repeat' split
  all_goals simp_all [clar_find]))

/-- One entry of `update-state`'s operation list. -/
def op (type : String) (amount : Nat) (add : Bool) : Value :=
  .tuple [("amount", .uint amount), ("is-add", .bool add), ("type", .ascii type)]

end Hermetica
