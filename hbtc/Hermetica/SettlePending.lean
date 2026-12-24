import Hermetica.Flows

/-!
# Property 10: settling pending amounts

`settle_pending`: from any well-formed state, a call to `settle-pending` either changes nothing and
returns an error, aborts, or pays out exactly the pending fees and reserve fund share, clears both,
and leaves net assets and the share price as they were.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The accounting entry for a settlement: `f` off pending fees, `r` off pending reserve fund, `n` off assets. -/
structure SettleBooked (s : State) (f r n : Nat) (s' : State) : Prop where
  fees : f ≤ pendingFees s ∧ pendingFees s' = pendingFees s - f
  rf : r ≤ pendingRf s ∧ pendingRf s' = pendingRf s - r
  assets : n ≤ totalAssets s ∧ totalAssets s' = totalAssets s - n
  covered : pendingFees s + pendingRf s ≤ totalAssets s
  ft : s'.ft = s.ft
  supply : s'.supply = s.supply
  map : s'.map = s.map
  vars : OnlyChanged ["pending-fees", "pending-rf", "total-assets"] s s'

theorem settle_update (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (f r n : Nat) :
    (callN hbtc (d + 8) true ctx accounts "update-state"
      [.list [op "pending-fees" f false, op "pending-rf" r false, op "total-assets" n false], .none, .none] s).Sat
      fun v s' => v = .ok (.bool true) ∧ SettleBooked s f r n s' ∨ ∃ e, v = .err e := by
  simp only [clar_find, op]
  clar_run [h, checked]
  all_goals first
    | exact .inr ⟨_, rfl⟩
    | refine .inl ⟨rfl, ⟨‹_›, ?_⟩, ⟨‹_›, ?_⟩, ⟨‹_›, ?_⟩, ?_, rfl, rfl, rfl, by only_changed⟩ <;>
        simp only [totalAssets, pendingFees, pendingRf, num_set, num_log, String.reduceEq, ite_true, ite_false] <;> omega
clar_stop "state-hbtc-v1.update-state"

/-- What a successful `settle-pending` does. -/
structure Settled (s s' : State) : Prop where
  /-- Fees and reserve fund share are paid out in full … -/
  feesPaid : spendable s' feeCollector = spendable s feeCollector + pendingFees s
  rfPaid : spendable s' reserveFund = spendable s reserveFund + pendingRf s
  /-- … by the reserve … -/
  reservePays : spendable s' reserve + (pendingFees s + pendingRf s) = spendable s reserve
  /-- … and no other balance of any token changes. -/
  others : ∀ c t p, ¬(c = sbtc ∧ t = "sbtc-token" ∧ (p = feeCollector ∨ p = reserveFund ∨ p = reserve)) →
    s'.ft c t p = s.ft c t p
  /-- Nothing is left pending. -/
  noFees : pendingFees s' = 0
  noRf : pendingRf s' = 0
  assets : totalAssets s' + (pendingFees s + pendingRf s) = totalAssets s
  /-- Holders are unaffected. -/
  net : netAssets s' = netAssets s
  shares : s'.supply = s.supply
  price : price s' = price s
  /-- Nothing else changes: no other variable, no role, claim or other map entry. -/
  vars : OnlyChanged ["pending-fees", "pending-rf", "total-assets"] s s'
  maps : s'.map = s.map

/-- Balances after both payments: `f` to the fee collector and `r` to the reserve fund, out of the reserve. -/
def PaidOut (s t : State) (f r : Nat) : Prop :=
  f + r ≤ spendable s reserve ∧ ∀ c k p, t.ft c k p =
    if c = sbtc ∧ k = "sbtc-token" ∧ p = feeCollector then spendable s feeCollector + f
    else if c = sbtc ∧ k = "sbtc-token" ∧ p = reserveFund then spendable s reserveFund + r
    else if c = sbtc ∧ k = "sbtc-token" ∧ p = reserve then spendable s reserve - (f + r)
    else s.ft c k p

theorem collector_ne_fund : feeCollector ≠ reserveFund := by decide
theorem collector_ne_reserve : feeCollector ≠ reserve := by decide

theorem Settled.of {s t s' : State} (v : Value) (hv : t.var = s.var) (hm : t.map = s.map) (hs : t.supply = s.supply)
    (hp : PaidOut s t (pendingFees s) (pendingRf s))
    (b : SettleBooked t (pendingFees s) (pendingRf s) (pendingFees s + pendingRf s) s') : Settled s (s'.log v) := by
  have hn : ∀ n, num t n = num s n := fun n => by simp only [num, hv]
  obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨b3, b4⟩, b5, b6, b7, b8, b9⟩ := b
  obtain ⟨he, hp⟩ := hp
  simp only [totalAssets, pendingFees, pendingRf, hn] at *
  have e1 : num s' "pending-fees" = 0 := by omega
  have e2 : num s' "pending-rf" = 0 := by omega
  constructor
  · simp [spendable, State.log, b6, hp]
  · simp [spendable, State.log, b6, hp, collector_ne_fund.symm]
  · simp [spendable, State.log, b6, hp, collector_ne_reserve.symm, fund_ne_reserve.symm]
    simp only [spendable, pendingFees, pendingRf] at he ⊢; omega
  · intro c k p hc
    simp only [State.log, b6, hp]
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    rfl
  · exact e1
  · exact e2
  · simp only [totalAssets, num_log, pendingFees, pendingRf]; omega
  · simp only [netAssets, totalAssets, pendingFees, pendingRf, num_log]; omega
  · simp only [State.log, b7, hs]
  · have e : num s "total-assets" - (num s "pending-fees" + num s "pending-rf") - 0 - 0 =
        num s "total-assets" - num s "pending-fees" - num s "pending-rf" := by omega
    have hs' : (s'.log v).supply = s.supply := b7.trans hs
    simp only [Hermetica.price, Hermetica.shares, hs', totalAssets, pendingFees, pendingRf, num_log, e1, e2, b4, e]
  · exact fun c n h => (b9 c n h).trans (by rw [hv])
  · exact b8.trans hm

/-- Balances after the payments in the listed facts. -/
local macro "paid_goal " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " using " es:term,* : tactic => do
  let hs ← es.getElems.mapM fun e => `(tactic| have := $e)
  `(tactic| (
    $[$hs]*
    simp only [clar_find, spendable, pendingFees, pendingRf, $ls,*] at *
    repeat' split
    all_goals simp_all
    all_goals omega))

theorem settle_pending (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) :
    (callN hbtc (d + 10) true ctx controller "settle-pending" [] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ hasRole s.map 4 ctx.self = true ∧ Settled s s' ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_step [h, checked]
  split <;> clar_step [h, checked]
  split <;> clar_step [h, checked]
  split <;> clar_step [h, checked]
  rotate_left
  · simp
  split <;> clar_step [h, checked]
  rotate_left
  · simp
  split <;> clar_step [h, checked]
  rotate_left
  · simp
  split <;> clar_step [h, checked]
  · generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
    rcases Out.Sat.use hx (pay _ _ _ _ _ _ h (.inl rfl)) with ⟨v, s1, rfl, ⟨rfl, p1⟩ | ⟨e, rfl⟩⟩ | ⟨e, s', rfl⟩ <;> clear hx
    rotate_left
    · clar_step; simp
    · clar_step
    have h1 := p1.typed h
    clar_step [h1]
    split <;> clar_step [h1]
    · generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
      rcases Out.Sat.use hx (pay _ _ _ _ _ _ h1 (.inl rfl)) with ⟨v, s2, rfl, ⟨rfl, p2⟩ | ⟨e, rfl⟩⟩ | ⟨e, s', rfl⟩ <;> clear hx
      rotate_left
      · clar_step; simp
      · clar_step
      have h2 := p2.typed h1
      clar_step [h2]
      generalize hx : callN hbtc _ _ _ _ "update-state" _ _ = x
      rcases Out.Sat.use hx (settle_update _ _ _ h2 _ _ _) with ⟨v, s3, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s3, rfl⟩ <;> clear hx
      · clar_run
        all_goals first
          | contradiction
          | refine .inl ⟨rfl, ‹_›, Settled.of _ (p2.var.trans p1.var) (p2.map.trans p1.map) (p2.supply.trans p1.supply) ⟨?_, fun c k p => ?_⟩ b⟩
            · paid_goal [p2.ft, p1.ft] using p1.enough, p2.enough
            · paid_goal [p2.ft, p1.ft] using p1.enough, p2.enough
      · clar_step; simp
      · clar_step
    · generalize hx : callN hbtc _ _ _ _ "update-state" _ _ = x
      rcases Out.Sat.use hx (settle_update _ _ _ h1 _ _ _) with ⟨v, s3, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s3, rfl⟩ <;> clear hx
      · clar_run
        all_goals first
          | contradiction
          | refine .inl ⟨rfl, ‹_›, Settled.of _ p1.var p1.map p1.supply ⟨?_, fun c k p => ?_⟩ b⟩
            · paid_goal [p1.ft] using p1.enough
            · paid_goal [p1.ft] using p1.enough
      · clar_step; simp
      · clar_step
  · split <;> clar_step [h]
    · generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
      rcases Out.Sat.use hx (pay _ _ _ _ _ _ h (.inl rfl)) with ⟨v, s1, rfl, ⟨rfl, p1⟩ | ⟨e, rfl⟩⟩ | ⟨e, s', rfl⟩ <;> clear hx
      rotate_left
      · clar_step; simp
      · clar_step
      have h1 := p1.typed h
      clar_step [h1]
      generalize hx : callN hbtc _ _ _ _ "update-state" _ _ = x
      rcases Out.Sat.use hx (settle_update _ _ _ h1 _ _ _) with ⟨v, s3, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s3, rfl⟩ <;> clear hx
      · clar_run
        all_goals first
          | contradiction
          | refine .inl ⟨rfl, ‹_›, Settled.of _ p1.var p1.map p1.supply ⟨?_, fun c k p => ?_⟩ b⟩
            · paid_goal [p1.ft] using p1.enough
            · paid_goal [p1.ft] using p1.enough
      · clar_step; simp
      · clar_step
    · omega

end Hermetica
