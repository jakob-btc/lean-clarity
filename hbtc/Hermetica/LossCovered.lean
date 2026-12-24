import Hermetica.Rewards

/-!
# Property 1: a loss the reserve fund covers leaves holders whole

The case of `log_reward` where a reward or loss does not pay for its fees and the reserve fund can make up
the difference (`Covered`): net assets and the share price stay exactly as they were, and the reserve fund
pays exactly the shortfall.
-/
namespace Hermetica
open Clarity

/-- The reward does not pay for its own fees, and the reserve fund can make up the difference. -/
def Covered (s : State) (reward : Nat) (pos : Bool) : Prop :=
  ¬(pos = true ∧ perfFee s reward pos + mgmtFee s ≤ reward) ∧
    shortfall s reward pos ≤ sbtcBalance s reserveFund + pendingRf s

/-- What a reward covered by the reserve fund does. -/
structure LossCovered (s : State) (reward : Nat) (pos : Bool) (s' : State) : Prop where
  /-- Holders are unaffected. -/
  net : netAssets s' = netAssets s
  price : price s' = price s
  shares : s'.supply = s.supply
  /-- The management fee is still booked in full. -/
  fees : pendingFees s' = pendingFees s + mgmtFee s
  /-- The reserve fund, held and pending together, pays exactly the shortfall, pending first … -/
  fund : sbtcBalance s' reserveFund + pendingRf s' + shortfall s reward pos = sbtcBalance s reserveFund + pendingRf s
  pendingFirst : pendingRf s' = pendingRf s - shortfall s reward pos
  /-- … and what it pays goes to the reserve, with no other balance touched. -/
  conserved : spendable s' reserve + spendable s' reserveFund = spendable s reserve + spendable s reserveFund
  others : ∀ c t p, ¬(c = sbtc ∧ t = "sbtc-token" ∧ (p = reserve ∨ p = reserveFund)) → s'.ft c t p = s.ft c t p
  /-- Nothing else changes, except the time of the last reward: no other variable, role, claim or map entry. -/
  vars : OnlyChanged ("last-log-ts" :: amounts) s s'
  maps : s'.map = s.map

theorem LossCovered.of {s s' : State} {reward : Nat} {pos : Bool} (hc : Covered s reward pos)
    (r : Rewarded s reward pos s') : LossCovered s reward pos s' := by
  have h1 : ¬IsProfit s reward pos := hc.1
  have h2 : shortfall s reward pos ≤ fundTotal s := hc.2
  have hn := r.net; have hf := r.fees; have hr := r.rf
  obtain ⟨he, hp⟩ := r.paid
  have b1 := r.before.1; have b2 := r.solvent
  simp only [netChange, fundPays, h1, h2, ite_true, ite_false, Int.add_zero, Nat.add_zero] at hn hf hr he hp
  have f1 := hp sbtc "sbtc-token" reserve
  have f2 := hp sbtc "sbtc-token" reserveFund
  have f3 := hp sbtc "sbtc-token-locked" reserveFund
  simp only [fund_ne_reserve, String.reduceEq, true_and, and_false, false_and, ite_true, ite_false] at f1 f2 f3
  simp only [fundTotal, sbtcBalance, spendable] at h2 he f1 f2 f3
  refine ⟨hn, ?_, r.shares, hf, ?_, hr, ?_, fun c t p hx => ?_, r.vars, r.maps⟩
  · have e : totalAssets s' - pendingFees s' - pendingRf s' = totalAssets s - pendingFees s - pendingRf s := by
      simp only [netAssets] at hn; omega
    unfold Hermetica.price
    simp only [Hermetica.shares, r.shares, e]
  · simp only [sbtcBalance]; omega
  · simp only [spendable]; omega
  · rw [hp]
    simp only [not_and, not_or] at hx
    repeat' split
    all_goals simp_all

theorem log_reward_covered (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (reward : Nat) (pos : Bool)
    (hc : Covered s reward pos) :
    (callN hbtc (d + 10) true ctx controller "log-reward" [.uint reward, .bool pos] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ hasRole s.map 3 ctx.self = true ∧ LossCovered s reward pos s' ∨
        (∃ e, v = .err e) ∧ s' = s :=
  (log_reward d ctx s h reward pos).imp fun _ _ r => r.imp (fun r => ⟨r.1, r.2.1, .of hc r.2.2⟩) id

end Hermetica
