import Hermetica.Reserves
import Hermetica.Rewards
import Hermetica.SettlePending

/-!
# Property 16: a cap on losses

While shares exist, only a reward can lower the displayed share price, by no more than the deviation limit, and not twice within one
update window. `loss_cap` adds that up over any time and any calls.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

theorem div_mono {N S N' S' : Nat} (K : Nat) (h0 : 0 < S) (h1 : 0 < S') (h : N * S' ≤ N' * S) : N * K / S ≤ N' * K / S' := by
  rw [Nat.le_div_iff_mul_le h1]
  have q := Nat.div_mul_le_self (N * K) S
  refine Nat.le_of_mul_le_mul_right (c := S) ?_ h0
  calc N * K / S * S' * S = N * K / S * S * S' := by ac_rfl
    _ ≤ N * K * S' := Nat.mul_le_mul_right _ q
    _ = N * S' * K := by ac_rfl
    _ ≤ N' * S * K := Nat.mul_le_mul_right _ h
    _ = N' * K * S := by ac_rfl

/-- Net assets per share don't fall, so the displayed price doesn't. -/
theorem PriceKept.price {s t : State} (k : PriceKept s t) (h0 : 0 < shares s) (h1 : 0 < shares t) : price s ≤ price t := by
  rw [Hermetica.price, Hermetica.price, ite_eq_left h0, ite_eq_left h1]
  refine div_mono _ h0 h1 ?_
  unfold PriceKept netAssets at k
  by_cases n : pendingFees s + pendingRf s ≤ totalAssets s
  · have m : pendingFees t + pendingRf t ≤ totalAssets t := by
      by_cases m : pendingFees t + pendingRf t ≤ totalAssets t
      · exact m
      · have a : ((totalAssets t : Int) - pendingFees t - pendingRf t) * shares s < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
        have b : 0 ≤ ((totalAssets s : Int) - pendingFees s - pendingRf s) * shares t := Int.mul_nonneg (by omega) (by omega)
        omega
    have a : ((totalAssets s - pendingFees s - pendingRf s : Nat) : Int) = totalAssets s - pendingFees s - pendingRf s := by omega
    have b : ((totalAssets t - pendingFees t - pendingRf t : Nat) : Int) = totalAssets t - pendingFees t - pendingRf t := by omega
    rw [← a, ← b] at k
    exact_mod_cast k
  · rw [show totalAssets s - pendingFees s - pendingRf s = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _

/-- Where a step of the history leaves the price and the time of the last reward: the price is no lower and no reward was booked, or one was,
after its window, and the price fell by no more than the limit. The limit is in basis points of the old price, and the contract rounds the
change down to a whole one, so just under one more is possible. -/
def PriceStep (s t : State) : Prop :=
  price s ≤ price t ∧ num t "last-log-ts" = num s "last-log-ts" ∨
    price s * (9999 - num s "max-deviation") ≤ price t * 10000 ∧ num s "last-log-ts" + num s "update-window" ≤ s.time ∧
      num t "last-log-ts" = s.time

theorem PriceStep.refl (s : State) : PriceStep s s := .inl ⟨Nat.le_refl _, rfl⟩

theorem Within.down {p q limit : Nat} (h : Within p q limit) : p * (9999 - limit) ≤ q * 10000 := by
  obtain ⟨h0, h⟩ := h
  rw [Nat.div_le_iff_le_mul_add_pred h0] at h
  by_cases l : limit ≤ 9999
  · rw [Nat.mul_sub]; omega
  · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.zero_le _

def priceCells : List Cell := [.var accounts "total-assets", .var accounts "pending-fees", .var accounts "pending-rf",
  .var accounts "last-log-ts", .supply token "hBTC"]

/-- The functions that can change the price. -/
def priceFns : List Fn := [(vault, "deposit"), (vault, "fund-claim"), (vault, "fund-claim-many"), (controller, "log-reward"), (controller, "settle-pending")]

theorem price_covered : ∀ r ∈ table, (∀ c ∈ priceCells, c ∉ r.cells) ∨ ∀ f ∈ r.fns, (r.contract, f) ∈ priceFns ∨ (r.contract, f) ∈ gated := by
  decide +kernel

theorem price_step {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) (hg : (r.contract, f) ∈ gated → ¬ Role.protocol.holds s caller) (h0 : 0 < shares s)
    (h1 : 0 < shares ((contractCall hbtc (d + 12) sender caller r.contract f args s).result s).2) :
    PriceStep s ((contractCall hbtc (d + 12) sender caller r.contract f args s).result s).2 := by
  suffices key : (contractCall hbtc (d + 12) sender caller r.contract f args s).Leaves fun t => 0 < shares t → PriceStep s t from
    Out.Leaves.result (P := fun t => 0 < shares t → PriceStep s t) key (fun _ => .refl s) h1
  rcases price_covered r hr with k | k
  · refine (access hr hf _ sender caller args s h).1.imp fun t c _ => .inl ?_
    simp only [priceCells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    have n : ∀ {x}, t.var accounts x = s.var accounts x → num t x = num s x := fun e => by simp only [num, e]
    have e1 : totalAssets t = totalAssets s := n (c.var _ _ k1)
    have e2 : pendingFees t = pendingFees s := n (c.var _ _ k2)
    have e3 : pendingRf t = pendingRf s := n (c.var _ _ k3)
    have e4 : shares t = shares s := c.supply _ _ k5
    exact ⟨Nat.le_of_eq (by rw [price, price, e1, e2, e3, e4]), n (c.var _ _ k4)⟩
  · rcases k f hf with k | k
    case inr => exact (gated_fails k _ sender caller args s h (hg k)).imp fun t e _ => e ▸ .refl s
    refine callN_takes (fun _ => .refl s) fun fd hfd hl ht => ?_
    generalize r.contract = p at k hfd ⊢
    simp only [priceFns, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k
    have same : 0 < shares s → PriceStep s s := fun _ => .refl s
    have kept : ∀ {l : List String} {t}, OnlyChanged l s t → "last-log-ts" ∉ l → num t "last-log-ts" = num s "last-log-ts" := fun o hn => o.num hn
    replace k : p = vault ∧ f ∈ ["deposit", "fund-claim", "fund-claim-many"] ∨ p = controller ∧ f = "log-reward" ∨ p = controller ∧ f = "settle-pending" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases k with k | k | k | k | k <;> simp [k]
    rcases k with ⟨rfl, k⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv : f ∈ vaultFns := (show ∀ f ∈ ["deposit", "fund-claim", "fund-claim-many"], f ∈ vaultFns by decide) f k
      cases vault_args hv hfd hl ht with
      | deposit a aff =>
        refine Out.Sat.leaves (deposit (d + 2) ⟨sender, caller, caller⟩ s h a aff) (by decide +kernel) ?_ same
        rintro v s' (⟨-, r⟩ | ⟨-, rfl⟩) h1
        · exact .inl ⟨(r.price h0).price h0 h1, kept r.vars (by decide)⟩
        · exact .refl _
      | fund id =>
        refine Out.Sat.leaves (fund_claim (d + 2) ⟨sender, caller, caller⟩ s h id) (by decide +kernel) ?_ same
        rintro v s' (⟨c, -, -, r⟩ | ⟨-, rfl⟩) h1
        · exact .inl ⟨(r.price h1).price h0 h1, kept r.vars (by decide)⟩
        · exact .refl _
      | fundMany ids =>
        refine Out.Sat.leaves (fund_claim_many (d + 2) ⟨sender, caller, caller⟩ s h ids) (by decide +kernel) ?_ same
        rintro v s' (⟨l, -, -, -, r, -⟩ | ⟨-, rfl⟩) h1
        · exact .inl ⟨(r.price h1).price h0 h1, kept r.vars (by decide)⟩
        · exact .refl _
      | _ => exact absurd k (by decide)
    · simp only [clar_find, Option.some.injEq] at hfd
      subst hfd
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
      simp only [takes, Bool.and_eq_true, clar_typed] at ht
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, -⟩ := ht
      refine Out.Sat.leaves (log_reward (d + 2) ⟨sender, caller, caller⟩ s h a b) (by decide +kernel) ?_ same
      rintro v s' (⟨-, -, r⟩ | ⟨-, rfl⟩) h1
      · exact .inr ⟨r.within.down, r.window⟩
      · exact .refl _
    · simp only [clar_find, Option.some.injEq] at hfd
      subst hfd
      rcases args with _ | ⟨_, _⟩ <;> simp only [List.length_cons, List.length_nil, reduceCtorEq] at hl
      refine Out.Sat.leaves (settle_pending (d + 2) ⟨sender, caller, caller⟩ s h) (by decide +kernel) ?_ same
      rintro v s' (⟨-, -, r⟩ | ⟨-, rfl⟩) h1
      · exact .inl ⟨Nat.le_of_eq r.price.symm, kept r.vars (by decide)⟩
      · exact .refl _

/-- What the cap assumes: a holder of the protocol role never calls the four `gated` functions itself, except from the contracts here, and
all along there are shares, the deviation limit is at most `limit`, and the update window at least `window`. When the last share is burned there is no price, and the next deposit starts at 1 again. -/
def lossRules (limit window : Nat) : Rules where
  states := fun s => 0 < shares s ∧ num s "max-deviation" ≤ limit ∧ window ≤ num s "update-window"
  calls := fun s _ caller f => f ∈ gated → ¬ Role.protocol.holds s caller

/-- After `n` rewards of which no two were closer than `window`, each of which took at most `limit` off the price. -/
structure LossesUpTo (limit window n : Nat) (s t : State) : Prop where
  price : price s * (9999 - limit) ^ n ≤ price t * 10000 ^ n
  time : (n - 1) * window ≤ t.time - s.time

theorem losses {R : Rules} {s t : State} (hR : ∀ s u c f, R.calls s u c f → f ∈ gated → ¬ Role.protocol.holds s c) (h : Typed s)
    (run : Timeline R s t) (T limit window : Nat) (hT : t.time ≤ T)
    (hs : ∀ u, Timeline R s u → u.time ≤ T → 0 < shares u ∧ num u "max-deviation" ≤ limit ∧ window ≤ num u "update-window") :
    ∃ n, price s * (9999 - limit) ^ n ≤ price t * 10000 ^ n ∧
      (n = 0 ∨ s.time + (n - 1) * window ≤ num t "last-log-ts" ∧ num t "last-log-ts" ≤ t.time) := by
  induction run with
  | start => exact ⟨0, by simp, .inl rfl⟩
  | @elsewhere u t before e k k' ih =>
    obtain ⟨n, a, b⟩ := ih (Nat.le_trans e.time hT)
    have v := e.var accounts (by decide)
    have m : ∀ x, num t x = num u x := fun x => by simp only [num, v]
    have p : Hermetica.price t = Hermetica.price u := by
      simp only [Hermetica.price, totalAssets, pendingFees, pendingRf, m, show shares t = shares u from congrFun e.supply _]
    refine ⟨n, p ▸ a, b.imp_right fun b => ?_⟩
    rw [m]; exact ⟨b.1, Nat.le_trans b.2 e.time⟩
  | @call u _ d sender caller r f args before hr hf k e k' ih =>
    have clock : (((contractCall hbtc (d + 12) sender caller r.contract f args u).result u).2).time = u.time :=
      Timeline.time hr hf _ _ _ _ _ (before.typed h)
    have after := (hs _ (before.call hr hf k e k') hT).1
    subst e
    rw [clock] at hT
    obtain ⟨n, a, b⟩ := ih hT
    obtain ⟨sh, dev, win⟩ := hs u before hT
    rcases price_step hr hf d sender caller args u (before.typed h) (hR _ _ _ _ k) sh after with ⟨p, l⟩ | ⟨p, w, l⟩
    · exact ⟨n, Nat.le_trans a (Nat.mul_le_mul_right _ p), by rw [l, clock]; exact b⟩
    · refine ⟨n + 1, ?_, .inr ?_⟩
      · have p' := Nat.le_trans (Nat.mul_le_mul_left (price u) (show 9999 - limit ≤ 9999 - num u "max-deviation" by omega)) p
        calc price s * (9999 - limit) ^ (n + 1) = price s * (9999 - limit) ^ n * (9999 - limit) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ price u * 10000 ^ n * (9999 - limit) := Nat.mul_le_mul_right _ a
          _ = price u * (9999 - limit) * 10000 ^ n := by ac_rfl
          _ ≤ _ * 10000 * 10000 ^ n := Nat.mul_le_mul_right _ p'
          _ = _ := by rw [Nat.pow_succ]; ac_rfl
      · rw [l, clock]
        have := before.clock h
        refine ⟨?_, Nat.le_refl _⟩
        rcases b with rfl | b
        · simpa using this
        · cases n with
          | zero => simpa using this
          | succ n => simp only [Nat.add_sub_cancel, Nat.succ_mul] at b ⊢; omega

/-- **Property 16.** From `s` to any later `t`, whatever anyone does: the displayed price falls by at most `limit` basis points, and just under
one for rounding, per reward, and `n` rewards take at least `n - 1` update windows. `limit` is the highest deviation limit along the way, and
`window` the shortest update window. -/
theorem loss_cap {limit window : Nat} {s t : State} (h : Typed s) (run : Timeline (lossRules limit window) s t) : ∃ n, LossesUpTo limit window n s t := by
  obtain ⟨n, a, b⟩ := losses (fun _ _ _ _ => id) h run t.time limit window (Nat.le_refl _) fun u k _ => k.holds
  refine ⟨n, a, ?_⟩
  rcases b with rfl | b
  · simp
  · omega

/-- Within one update window, one reward's worth. -/
theorem LossesUpTo.one {limit window n : Nat} {s t : State} (k : LossesUpTo limit window n s t) (hw : t.time - s.time < window) :
    Hermetica.price s * (9999 - limit) ≤ Hermetica.price t * 10000 := by
  have a := k.price
  have b := k.time
  match n with
  | 0 => simp only [Nat.pow_zero, Nat.mul_one] at a; exact Nat.mul_le_mul a (by omega)
  | 1 => simpa using a
  | n + 2 =>
    have : window ≤ (n + 1) * window := Nat.le_mul_of_pos_left _ (by omega)
    simp only [show n + 2 - 1 = n + 1 from rfl] at b
    omega

/-- The same assumptions, without those on the settings. -/
def shareRules : Rules where
  states := fun s => 0 < shares s
  calls := fun s _ caller f => f ∈ gated → ¬ Role.protocol.holds s caller

/-- **Properties 14 and 16 together.** In any 24 hours from `s`, the limit and the window are the ones at `s`, unless a change to one of them was
already requested. So the cap on a day's losses is known a day ahead. -/
theorem loss_cap_today {s t : State} (h : Typed s) (day : 86400 ≤ notice s) (h1 : pending s (.number "max-deviation" 2 (by decide)) = none)
    (h2 : pending s (.number "update-window" 9 (by decide)) = none) (run : Timeline shareRules s t) (ht : t.time < s.time + 86400) :
    ∃ n, LossesUpTo (num s "max-deviation") (num s "update-window") n s t := by
  obtain ⟨n, a, b⟩ := losses (fun _ _ _ _ => id) h run t.time (num s "max-deviation") (num s "update-window") (Nat.le_refl _) fun u k hu => by
    have a := a_days_notice h day _ h1 k (by omega)
    have b := a_days_notice h day _ h2 k (by omega)
    simp only [value] at a b
    refine ⟨k.holds, Nat.le_of_eq ?_, Nat.le_of_eq ?_⟩ <;> simp only [num, a, b]
  refine ⟨n, a, ?_⟩
  rcases b with rfl | b
  · simp
  · omega

/-- From deployment on, a day's notice needs no assumption. -/
theorem loss_cap_today_from_deployment {R : Rules} {s t : State} (since : Timeline R deployed s)
    (h1 : pending s (.number "max-deviation" 2 (by decide)) = none) (h2 : pending s (.number "update-window" 9 (by decide)) = none)
    (run : Timeline shareRules s t) (ht : t.time < s.time + 86400) : ∃ n, LossesUpTo (num s "max-deviation") (num s "update-window") n s t :=
  loss_cap_today (since.typed deployed_typed) (always_a_day deployed_typed deployed_day since) h1 h2 run ht

check_axioms loss_cap
check_axioms loss_cap_today
check_axioms loss_cap_today_from_deployment

end Hermetica
