import Hermetica.Rewards

/-!
# Property 3: a deposit never lowers the exact share price

The exact price is net assets divided by shares, before the contract rounds it for display. Comparing
`n / a` with `m / b` is written `n * b ≤ m * a`, so nothing is rounded.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The exact share price did not fall. -/
def PriceKept (s s' : State) : Prop := netAssets s * shares s' ≤ netAssets s' * shares s

/-- Shares a deposit earns, rounded down. The first deposit earns one per sat. -/
def sharesFor (s : State) (assets : Nat) : Nat :=
  if 0 < shares s then assets * shares s / (totalAssets s - pendingFees s - pendingRf s) else assets

/-- `a` sats moved from `r` to `q`, and no other token changed except hBTC. -/
def SbtcMoved (s : State) (r q : Principal) (a : Nat) (s' : State) : Prop :=
  r ≠ q ∧ a ≤ spendable s r ∧ ∀ c t p, ¬(c = token ∧ t = "hBTC") → s'.ft c t p =
    if c = sbtc ∧ t = "sbtc-token" ∧ p = q then spendable s q + a
    else if c = sbtc ∧ t = "sbtc-token" ∧ p = r then spendable s r - a
    else s.ft c t p

/-- What every successful deposit by `user` does. -/
structure Deposited (s : State) (user : Principal) (assets : Nat) (s' : State) : Prop where
  /-- Net assets grow by exactly the deposit, and shares by what it earns, which is never nothing. -/
  net : netAssets s' = netAssets s + assets
  shares : shares s' = shares s + sharesFor s assets
  positive : 0 < sharesFor s assets
  /-- Property 13. The books and the reserve grow by the same amount (`paid`). -/
  books : totalAssets s' = totalAssets s + assets
  /-- Property 3. -/
  price : 0 < Hermetica.shares s → PriceKept s s'
  /-- The depositor pays the reserve and receives the shares. No other balance changes. -/
  paid : SbtcMoved s user reserve assets s'
  held : held s' user = held s user + sharesFor s assets
  others : ∀ q, q ≠ user → Hermetica.held s' q = Hermetica.held s q
  /-- Nothing else changes. -/
  supplies : ∀ c t, ¬(c = token ∧ t = "hBTC") → s'.supply c t = s.supply c t
  vars : OnlyChanged amounts s s'
  maps : s'.map = s.map

/-- Rounding shares down keeps the price: `n` shares for `a` sats, where `n * N ≤ a * S`. -/
theorem price_up {N S a n : Nat} (h : n * N ≤ a * S) : (N : Int) * (S + n : Nat) ≤ (N + a : Nat) * S := by
  have : N * (S + n) ≤ (N + a) * S := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm N n]; omega
  exact_mod_cast this

theorem Deposited.of {s t s' : State} {user : Principal} {assets n : Nat}
    (b : Updated t [("total-assets", assets, true)] none (some (n, true, user)) s') (hv : t.var = s.var) (hm : t.map = s.map)
    (hs : t.supply = s.supply) (hp : SbtcMoved s user reserve assets t) (hh : ∀ q, Hermetica.held t q = Hermetica.held s q)
    (hn : n = sharesFor s assets) : Deposited s user assets s' := by
  subst hn
  have hnum : ∀ n, num t n = num s n := fun n => by simp only [num, hv]
  have hsh : Hermetica.shares t = Hermetica.shares s := by simp only [Hermetica.shares, hs]
  have b1 := b.fees; have b2 := b.rf; have b3 := b.assets; have b0 := b.before.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := b.tokens
  simp only [pendingFees, pendingRf, totalAssets, hnum, delta, signed, rewardDelta, String.reduceEq, ite_true, ite_false,
    Int.add_zero, hsh, hh] at b0 b1 b2 b3 c2 c3
  have hnet : netAssets s' = netAssets s + assets := by
    simp only [netAssets, pendingFees, pendingRf, totalAssets]; omega
  have hshares : Hermetica.shares s' = Hermetica.shares s + sharesFor s assets := by omega
  refine ⟨hnet, hshares, by omega, by simp only [totalAssets]; omega, fun h0 => ?_, ⟨hp.1, hp.2.1, fun c t p hc => ?_⟩, by omega, fun q hq => ?_,
    fun c t hc => by rw [c5 c t hc, hs], ?_, b.map.trans hm⟩
  · have e : netAssets s = (totalAssets s - pendingFees s - pendingRf s : Nat) := by
      simp only [netAssets, pendingFees, pendingRf, totalAssets]; omega
    rw [PriceKept, hnet, hshares, e]
    refine price_up ?_
    rw [sharesFor, ite_eq_left h0]
    exact Nat.div_mul_le_self _ _
  · rw [c4 c t p (fun hh => hc ⟨hh.1, hh.2.1⟩)]; exact hp.2.2 c t p hc
  · rw [← hh q]; exact c4 _ _ _ (fun hh => hq hh.2.2)
  · exact fun c n hc => by rw [b.noReward rfl c n hc, hv]

clar_stop "blacklist-v1.check-is-not-soft"

theorem deposit (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (assets : Nat) (affiliate : Value) :
    (callN hbtc (d + 10) true ctx vault "deposit" [.uint assets, affiliate] s).Sat fun v s' =>
      v = .ok (.uint (sharesFor s assets)) ∧ Deposited s ctx.self assets s' ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run [h, checked]
  all_goals try exact .inr ⟨⟨_, rfl⟩, rfl⟩
  all_goals
    generalize hx : callN hbtc _ _ _ _ "check-is-not-soft" _ _ = x
    rcases Out.Sat.use hx (check_not_soft _ _ _ s h) with ⟨v, s1, rfl, rfl, rfl | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
    rotate_left
    · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
    · clar_step
    clar_run [h, checked]
    all_goals try exact .inr ⟨⟨_, rfl⟩, rfl⟩
    all_goals
      generalize hx : callN hbtc _ _ _ _ "update-state" _ _ = x
      rcases Out.Sat.use hx (any_update _ _ _ (by exact h.congr rfl rfl) [("total-assets", _, true)] none (some (_, true, _))) with
        ⟨v, s3, rfl, ⟨rfl, _, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, s3, rfl⟩ <;> clear hx
      rotate_left
      · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
      · clar_step
      clar_step
      refine .inl ⟨?_, .of b.log rfl rfl rfl ⟨‹_›, Nat.le_of_not_lt ‹_›, fun _ _ _ _ => rfl⟩ (fun q => ?_) ?_⟩
      · simp only [sharesFor, shares, clar_find, totalAssets, pendingFees, pendingRf, *, ite_true, ite_false]
      · simp [held, State.setFt, State.move, clar_find]
      · simp only [sharesFor, shares, clar_find, totalAssets, pendingFees, pendingRf, *, ite_true, ite_false]
end Hermetica
