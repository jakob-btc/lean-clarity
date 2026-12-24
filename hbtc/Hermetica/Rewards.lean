import Hermetica.Update

/-!
# Properties 2 and 11: every reward and loss

`log_reward` covers every successful `log-reward`: a profit, a loss the reserve fund covers, and a loss
it can't. It says by exactly how much net assets change, who pays, and that the share price moves by no
more than the limit, once per update window.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The management fee `log-reward` takes, from net assets. -/
def mgmtFee (s : State) : Nat := num s "mgmt-fee" * (totalAssets s - pendingFees s - pendingRf s) / 10000 / 100
def perfFee (s : State) (reward : Nat) (pos : Bool) : Nat :=
  if pos then num s "perf-fee" * (reward - mgmtFee s) / 10000 else 0
/-- What the reserve fund must absorb: the fee less a small gain, or the fee plus the loss. -/
def shortfall (s : State) (reward : Nat) (pos : Bool) : Nat :=
  if pos then mgmtFee s - reward else mgmtFee s + reward
/-- What the reserve fund has: its sBTC, and what is pending for it. -/
def fundTotal (s : State) : Nat := sbtcBalance s reserveFund + pendingRf s
/-- The reward pays for its own fees. -/
def IsProfit (s : State) (reward : Nat) (pos : Bool) : Prop := pos = true ∧ perfFee s reward pos + mgmtFee s ≤ reward
instance : Decidable (IsProfit s r p) := inferInstanceAs (Decidable (_ ∧ _))
/-- The part of a profit set aside for the reserve fund. -/
def reserveShare (s : State) (reward : Nat) (pos : Bool) : Nat :=
  (reward - (perfFee s reward pos + mgmtFee s)) * num s "reserve-rate" / 10000

/-- By how much net assets change: a profit less its fees and the reserve fund's share; nothing when the
fund covers the shortfall; otherwise minus the part it can't cover. -/
def netChange (s : State) (reward : Nat) (pos : Bool) : Int :=
  if IsProfit s reward pos then (reward : Int) - (perfFee s reward pos + mgmtFee s) - reserveShare s reward pos
  else if shortfall s reward pos ≤ fundTotal s then 0
  else -((shortfall s reward pos : Int) - fundTotal s)

/-- sBTC the reserve fund sends to the reserve: nothing for a profit, otherwise the shortfall after what is
pending, up to everything it has. -/
def fundPays (s : State) (reward : Nat) (pos : Bool) : Nat :=
  if IsProfit s reward pos then 0
  else if shortfall s reward pos ≤ fundTotal s then shortfall s reward pos - pendingRf s
  else sbtcBalance s reserveFund

/-- Balances after the reserve fund pays the reserve `a`. -/
def FundPaid (s t : State) (a : Nat) : Prop :=
  a ≤ spendable s reserveFund ∧ ∀ c k p, t.ft c k p =
    if c = sbtc ∧ k = "sbtc-token" ∧ p = reserve then spendable s reserve + a
    else if c = sbtc ∧ k = "sbtc-token" ∧ p = reserveFund then spendable s reserveFund - a
    else s.ft c k p

/-- What every successful `log-reward` does. -/
structure Rewarded (s : State) (reward : Nat) (pos : Bool) (s' : State) : Prop where
  /-- Property 2. -/
  net : netAssets s' = netAssets s + netChange s reward pos
  shares : s'.supply = s.supply
  /-- The management fee is always booked; the performance fee only on a profit. -/
  fees : pendingFees s' = pendingFees s + mgmtFee s + if IsProfit s reward pos then perfFee s reward pos else 0
  rf : pendingRf s' = if IsProfit s reward pos then pendingRf s + reserveShare s reward pos
    else pendingRf s - shortfall s reward pos
  /-- The reserve fund pays the reserve, and no other balance changes. -/
  paid : FundPaid s s' (fundPays s reward pos)
  /-- Property 11: the displayed price moves by no more than the limit … -/
  within : Within (price s) (price s') (num s "max-deviation")
  /-- … and only once the update window since the last reward has passed. -/
  window : num s "last-log-ts" + num s "update-window" ≤ s.time ∧ num s' "last-log-ts" = s.time
  before : Priced s
  solvent : pendingFees s' + pendingRf s' ≤ totalAssets s'
  /-- Nothing else changes. -/
  vars : OnlyChanged ("last-log-ts" :: amounts) s s'
  maps : s'.map = s.map

theorem FundPaid.zero {s t : State} {a : Nat} (h : a = 0) (ht : t.ft = s.ft) : FundPaid s t a := by
  subst h
  refine ⟨Nat.zero_le _, fun c k p => ?_⟩
  rw [ht]
  repeat' split
  all_goals simp_all

theorem price_congr {s t : State} (hv : t.var = s.var) (hs : t.supply = s.supply) : price t = price s := by
  have hn : ∀ n, num t n = num s n := fun n => by simp only [num, hv]
  unfold price
  simp only [Hermetica.shares, totalAssets, pendingFees, pendingRf, hn, hs]

/-- The state after the reserve fund paid the reserve `a`, which may be nothing. -/
structure Moved (s : State) (a : Nat) (t : State) : Prop where
  var : t.var = s.var
  map : t.map = s.map
  supply : t.supply = s.supply
  time : t.time = s.time
  paid : FundPaid s t a

theorem Moved.zero (s : State) {a : Nat} (h : a = 0) : Moved s a s := ⟨rfl, rfl, rfl, rfl, .zero h rfl⟩
theorem Moved.of {s s1 : State} {v : Value} {a : Nat} (p : Paid (s.log v) reserveFund reserve a s1) : Moved s a s1 :=
  ⟨p.var, p.map, p.supply, p.time, p.enough, p.ft⟩

set_option hygiene false in
/-- The next step is the accounting update, with these operations, this reward and no change in shares. -/
macro "book" ops:term:max reward:term:max h:term:max : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "update-state" _ _ = x
  rcases Out.Sat.use hx (any_update _ _ _ $h $ops $reward none) with
    ⟨v, s3, rfl, ⟨rfl, _, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s3, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; simp
  · clar_step
  clar_step))

set_option hygiene false in
/-- The next step is a payment from the reserve fund to the reserve. -/
local macro "fund_pays" : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
  rcases Out.Sat.use hx (pay _ _ _ _ _ _ (h.log _) (.inr rfl)) with
    ⟨v, s1, rfl, ⟨rfl, p1⟩ | ⟨e, rfl⟩⟩ | ⟨e, s', rfl⟩ <;> clear hx
  rotate_left
  · clar_step; simp
  · clar_step
  have h1 : Typed s1 := p1.typed (h.log _)
  clar_step [h1]))

/-- The management fee less a small gain, or plus a loss. -/
def owed (mgmt reward : Nat) (pos : Bool) : Nat := if pos then mgmt - reward else mgmt + reward

section
variable (d : Nat) (u v : Principal) (s : State) (h : Typed s) (reward total pend perf mgmt req rate : Nat) (pos : Bool)
include h

theorem handle_profit :
    (callN hbtc (d + 9) false ⟨u, v, controller⟩ controller "handle-profit"
      [.uint reward, .uint total, .uint pend, .uint perf, .uint mgmt, .uint rate] s).Sat fun v s' =>
        v = .ok (.bool true) ∧ Updated s [("pending-fees", perf + mgmt, true),
          ("pending-rf", (reward - (perf + mgmt)) * rate / 10000, true)] (some (reward, true)) none s' ∨
        ∃ e, v = .err e := by
  simp only [clar_find]
  clar_run
  all_goals
    book [("pending-fees", _, true), ("pending-rf", _, true)] (some (_, true)) (h.log _)
    refine .inl ⟨rfl, ?_⟩
    first
      | exact b.unlog
      | rw [show reward - (perf + mgmt) = 0 from ‹_›]; exact b.unlog

set_option maxHeartbeats 1000000 in
theorem handle_covered :
    (callN hbtc (d + 9) false ⟨u, v, controller⟩ controller "handle-loss-covered"
      [.uint reward, .bool pos, .uint total, .uint pend, .uint mgmt] s).Sat fun v s' =>
        (v = .ok (.bool true) ∧ ∃ t m add x r, r = owed mgmt reward pos ∧ x = r - (r - pend) ∧
          signed m add = (mgmt : Int) - x ∧ Moved s (r - pend) t ∧
          Updated t [("pending-rf", x, false), ("pending-fees", mgmt, true)] (some (m, add)) none s') ∨
        ∃ e, v = .err e := by
  simp only [clar_find]
  cases pos <;> clar_run
  all_goals first
    | fund_pays
      first
        | book [("pending-rf", _, false), ("pending-fees", _, true)] (some (_, true)) h1
          refine .inl ⟨rfl, s1, _, _, _, _, rfl, ?_, ?_, ?_, b⟩
        | book [("pending-rf", _, false), ("pending-fees", _, true)] (some (_, false)) h1
          refine .inl ⟨rfl, s1, _, _, _, _, rfl, ?_, ?_, ?_, b⟩
    | first
        | book [("pending-rf", _, false), ("pending-fees", _, true)] (some (_, true)) (h.log _)
          refine .inl ⟨rfl, s, _, _, _, _, rfl, ?_, ?_, .zero s ?_, b.unlog⟩
        | book [("pending-rf", _, false), ("pending-fees", _, true)] (some (_, false)) (h.log _)
          refine .inl ⟨rfl, s, _, _, _, _, rfl, ?_, ?_, .zero s ?_, b.unlog⟩
  all_goals first
    | exact .of p1
    | (simp only [signed, owed, ite_true, ite_false, Bool.false_eq_true] <;> omega)
    | omega

set_option maxHeartbeats 1000000 in
theorem handle_exceeds :
    (callN hbtc (d + 9) false ⟨u, v, controller⟩ controller "handle-loss-exceeds"
      [.uint reward, .bool pos, .uint total, .uint pend, .uint req, .uint perf, .uint mgmt] s).Sat fun v s' =>
        (v = .ok (.bool true) ∧ ∃ t m add, signed m add = signed reward pos + (total - pend : Nat) ∧ pend ≤ total ∧
          Moved s (total - pend) t ∧
          Updated t [("pending-fees", mgmt, true), ("pending-rf", pend, false)] (some (m, add)) none s') ∨
        ∃ e, v = .err e := by
  simp only [clar_find]
  cases pos <;> clar_run
  all_goals first
    | fund_pays
      first
        | book [("pending-fees", _, true), ("pending-rf", _, false)] (some (_, true)) h1
          refine .inl ⟨rfl, s1, _, _, ?_, ‹_›, .of p1, b⟩
        | book [("pending-fees", _, true), ("pending-rf", _, false)] (some (_, false)) h1
          refine .inl ⟨rfl, s1, _, _, ?_, ‹_›, .of p1, b⟩
    | first
        | book [("pending-fees", _, true), ("pending-rf", _, false)] (some (_, true)) (h.log _)
          refine .inl ⟨rfl, s, _, _, ?_, ‹_›, .zero s ?_, b.unlog⟩
        | book [("pending-fees", _, true), ("pending-rf", _, false)] (some (_, false)) (h.log _)
          refine .inl ⟨rfl, s, _, _, ?_, ‹_›, .zero s ?_, b.unlog⟩
  all_goals first
    | (simp only [signed, ite_true, ite_false, Bool.false_eq_true] <;> omega)
    | omega
end

clar_stop "controller-hbtc-v1.handle-profit" "controller-hbtc-v1.handle-loss-covered"
  "controller-hbtc-v1.handle-loss-exceeds"

theorem Rewarded.of {s t s' : State} {reward m a : Nat} {pos add : Bool} {ops : List Op}
    (p : Moved s a t) (b : Updated t ops (some (m, add)) none s') (ha : a = fundPays s reward pos)
    (h1 : delta "pending-fees" ops = mgmtFee s + if IsProfit s reward pos then (perfFee s reward pos : Int) else 0)
    (h2 : (pendingRf s : Int) + delta "pending-rf" ops =
      if IsProfit s reward pos then (pendingRf s : Int) + reserveShare s reward pos
      else (pendingRf s - shortfall s reward pos : Nat))
    (h3 : delta "total-assets" ops + signed m add - delta "pending-fees" ops - delta "pending-rf" ops =
      netChange s reward pos) :
    Rewarded s reward pos s' := by
  have hn : ∀ n, num t n = num s n := fun n => by simp only [num, p.var]
  have hw := b.window (by simp)
  have b1 := b.fees; have b2 := b.rf; have b3 := b.assets
  simp only [pendingFees, pendingRf, totalAssets, hn, rewardDelta] at b1 b2 b3 h2
  constructor
  · simp only [netAssets, pendingFees, pendingRf, totalAssets]; omega
  · exact b.tokens.2.trans p.supply
  · simp only [pendingFees]; split at h1 <;> simp only [*, ite_true, ite_false] <;> omega
  · simp only [pendingRf]; split at h2 <;> simp only [*, ite_true, ite_false] <;> omega
  · exact ⟨ha ▸ p.paid.1, by rw [b.tokens.1, ← ha]; exact p.paid.2⟩
  · have := b.within hw.1
    rwa [price_congr p.var p.supply, hn] at this
  · rw [← p.time, ← hn, ← hn]; exact hw.2
  · have h0 : Hermetica.shares t = Hermetica.shares s := by simp only [Hermetica.shares, p.supply]
    simpa only [Priced, totalAssets, pendingFees, pendingRf, hn, h0] using b.before
  · exact b.solvent
  · exact fun c n h => (b.vars c n h).trans (by rw [p.var])
  · exact b.map.trans p.map

/-- Close an arithmetic condition of `Rewarded.of`. -/
local macro "by_amounts" : tactic => `(tactic| (
  simp only [netChange, fundPays, fundTotal, reserveShare, IsProfit, perfFee, shortfall, owed, mgmtFee, sbtcBalance,
    totalAssets, pendingFees, pendingRf, clar_find, delta, signed, String.reduceEq,
    ite_true, ite_false, Bool.false_eq_true, false_and, true_and, not_false_eq_true] at *
  repeat' split
  all_goals omega))

set_option maxHeartbeats 1000000 in
theorem log_reward (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (reward : Nat) (pos : Bool) :
    (callN hbtc (d + 10) true ctx controller "log-reward" [.uint reward, .bool pos] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ hasRole s.map 3 ctx.self = true ∧ Rewarded s reward pos s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  cases pos <;> clar_run [h, checked]
  all_goals try exact .inr ⟨⟨_, rfl⟩, rfl⟩
  all_goals first
    | clar_calls "handle-profit"
      generalize hx : callN hbtc _ _ _ _ _ _ _ = x
      rcases Out.Sat.use hx (handle_profit _ _ _ s h _ _ _ _ _ _) with
        ⟨v, s1, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
      rotate_left
      · clar_step; simp
      · clar_step
      clar_step
      refine .inl ⟨rfl, ‹_›, .of (.zero s rfl) b ?_ ?_ ?_ ?_⟩ <;> clear b <;> by_amounts
    | clar_calls "handle-loss-covered"
      generalize hx : callN hbtc _ _ _ _ _ _ _ = x
      rcases Out.Sat.use hx (handle_covered _ _ _ s h _ _ _ _ _) with
        ⟨v, s1, rfl, ⟨rfl, t, m, add, y, r, rfl, rfl, hm, p, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
      rotate_left
      · clar_step; simp
      · clar_step
      clar_step
      refine .inl ⟨rfl, ‹_›, .of p b ?_ ?_ ?_ ?_⟩ <;> clear b p <;> generalize signed m add = z at * <;> by_amounts
    | clar_calls "handle-loss-exceeds"
      generalize hx : callN hbtc _ _ _ _ _ _ _ = x
      rcases Out.Sat.use hx (handle_exceeds _ _ _ s h _ _ _ _ _ _ _) with
        ⟨v, s1, rfl, ⟨rfl, t, m, add, hm, _, p, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
      rotate_left
      · clar_step; simp
      · clar_step
      clar_step
      refine .inl ⟨rfl, ‹_›, .of p b ?_ ?_ ?_ ?_⟩ <;> clear b p <;> generalize signed m add = z at * <;> by_amounts
end Hermetica
