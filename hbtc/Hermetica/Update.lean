import Hermetica.Flows

/-!
# Properties 9 and 11: any accounting update

`update-state` is the only function that writes total assets, pending amounts and the time of the last
reward. `any_update` covers every call to it: any list of operations, with or without a reward and a
change in shares, from any caller.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The three amounts an update may change. -/
def amounts : List String := ["pending-fees", "pending-rf", "total-assets"]

/-- One entry of the operation list: which amount, by how much, and whether to add. -/
abbrev Op := String × Nat × Bool
def opValue (o : Op) : Value := op o.1 o.2.1 o.2.2

def signed (a : Nat) (add : Bool) : Int := if add then a else -a
/-- What a list of operations adds to the amount called `n`. -/
def delta (n : String) : List Op → Int
  | [] => 0
  | (t, a, add) :: os => (if t = n then signed a add else 0) + delta n os

/-- What running the operation list does. -/
structure OpsRun (s : State) (ops : List Op) (s' : State) : Prop where
  typed : Typed s'
  amount : ∀ n ∈ amounts, (num s' n : Int) = num s n + delta n ops
  vars : OnlyChanged amounts s s'
  map : s'.map = s.map
  ft : s'.ft = s.ft
  supply : s'.supply = s.supply
  time : s'.time = s.time

theorem OpsRun.nil {s : State} (h : Typed s) : OpsRun s [] s :=
  ⟨h, fun _ _ => by simp [delta], fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem OpsRun.cons {s t u : State} {o os} (a : OpsRun s [o] t) (b : OpsRun t os u) : OpsRun s (o :: os) u :=
  ⟨b.typed, fun n h => by have := a.amount n h; have := b.amount n h; simp only [delta] at *; omega,
    fun c n h => (b.vars c n h).trans (a.vars c n h), b.map.trans a.map, b.ft.trans a.ft,
    b.supply.trans a.supply, b.time.trans a.time⟩

theorem OnlyChanged.num {s t : State} {l : List String} (b : OnlyChanged l s t) {n : String} (hn : n ∉ l) :
    num t n = num s n := by
  unfold Hermetica.num; rw [b accounts n (fun h => hn h.2)]

theorem run_op (d : Nat) (u v : Principal) (s : State) (h : Typed s) (o : Op) :
    (callN hbtc (d + 3) false ⟨u, v, accounts⟩ accounts "execute-update" [opValue o, .ok (.bool true)] s).Sat
      fun v s' => v = .ok (.bool true) ∧ OpsRun s [o] s' ∨ ∃ e, v = .err e := by
  obtain ⟨t, a, add⟩ := o
  cases add <;> simp only [clar_find, opValue, op] <;> clar_run [h]
  all_goals first
    | exact .inr ⟨_, rfl⟩
    | subst t
      refine .inl ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
      · first
          | exact (h.set "total-assets" _ (by decide)).log _
          | exact (h.set "pending-fees" _ (by decide)).log _
          | exact (h.set "pending-rf" _ (by decide)).log _
      · simp only [amounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, num_log, num_set, delta,
          signed, String.reduceEq, ite_true, ite_false, Bool.false_eq_true]
        omega
      · simp only [amounts]; only_changed

theorem run_ops_err (d : Nat) (u v : Principal) (ops : List Op) (s : State) (e : Value) :
    (foldVals (callN hbtc (d + 3)) ⟨u, v, accounts⟩ "execute-update" (ops.map opValue) (.err e) s).Sat
      fun v _ => ∃ e, v = .err e := by
  induction ops generalizing e with
  | nil => exact ⟨e, rfl⟩
  | cons o os ih =>
    simp only [List.map_cons, foldVals, clar_find, opValue, op]
    clar_step
    clar_args he
    exact ih e

theorem run_ops (d : Nat) (u v : Principal) (ops : List Op) (s : State) (h : Typed s) :
    (foldVals (callN hbtc (d + 3)) ⟨u, v, accounts⟩ "execute-update" (ops.map opValue) (.ok (.bool true)) s).Sat
      fun v s' => v = .ok (.bool true) ∧ OpsRun s ops s' ∨ ∃ e, v = .err e := by
  induction ops generalizing s with
  | nil => exact .inl ⟨rfl, .nil h⟩
  | cons o os ih =>
    simp only [List.map_cons, foldVals]
    generalize hx : callN hbtc _ _ _ _ _ _ _ = x
    rcases Out.Sat.use hx (run_op d u v s h o) with ⟨v, t, rfl, ⟨rfl, a⟩ | ⟨e, rfl⟩⟩ | ⟨e, t, rfl⟩
    · exact (ih t a.typed).imp fun _ _ b => b.imp (fun b => ⟨b.1, a.cons b.2⟩) id
    · exact (run_ops_err d _ _ os t e).imp fun _ _ b => .inr b
    · trivial

/-- The displayed price moved from `p` to `q` by at most `limit` basis points, rounded down. -/
def Within (p q limit : Nat) : Prop := 0 < p ∧ (q - p + (p - q)) * 10000 / p ≤ limit

theorem max_deviation (d : Nat) (u v : Principal) (s : State) (h : Typed s) (p q n : Nat) :
    (callN hbtc (d + 3) false ⟨u, v, accounts⟩ accounts "check-max-deviation" [.uint p, .uint q, .uint n] s).Sat
      fun v s' => s' = s ∧ (v = .ok (.bool true) ∧ (0 < n → Within p q (num s "max-deviation")) ∨ ∃ e, v = .err e) := by
  simp only [clar_find]
  clar_run [h]
  all_goals first
    | exact ⟨rfl, .inr ⟨_, rfl⟩⟩
    | refine ⟨rfl, .inl ⟨rfl, fun _ => ?_⟩⟩
      first
      | omega
      | (have e : q - p + (p - q) = q - p := by omega
         rw [Within, e]; exact ⟨by omega, ‹_›⟩)
      | (have e : q - p + (p - q) = p - q := by omega
         rw [Within, e]; exact ⟨by omega, ‹_›⟩)

/-- hBTC an address holds. -/
abbrev held (s : State) (p : Principal) : Nat := s.ft token "hBTC" p

/-- A reward: its size, and whether it adds to total assets. -/
abbrev RewardArg := Option (Nat × Bool)
/-- A change in shares: how many, whether they are minted or burned, and whose. -/
abbrev SharesArg := Option (Nat × Bool × Principal)
def rewardValue : RewardArg → Value
  | none => .none
  | some (a, add) => .some (.tuple [("is-add", .bool add), ("reward", .uint a)])
def sharesValue : SharesArg → Value
  | none => .none
  | some (a, add, p) => .some (.tuple [("amount", .uint a), ("is-add", .bool add), ("user", .principal p)])
def rewardDelta : RewardArg → Int
  | none => 0
  | some (a, add) => signed a add

/-- `a` shares of `p` were minted or burned, and no other token or supply changed. -/
structure SharesChanged (s : State) (a : Nat) (add : Bool) (p : Principal) (s' : State) : Prop where
  positive : a ≠ 0
  held : (held s' p : Int) = held s p + signed a add
  supply : (shares s' : Int) = shares s + signed a add
  others : ∀ c t q, ¬(c = token ∧ t = "hBTC" ∧ q = p) → s'.ft c t q = s.ft c t q
  supplies : ∀ c t, ¬(c = token ∧ t = "hBTC") → s'.supply c t = s.supply c t
def SharesMoved (s : State) : SharesArg → State → Prop
  | none, s' => s'.ft = s.ft ∧ s'.supply = s.supply
  | some (a, add, p), s' => SharesChanged s a add p s'

theorem SharesMoved.congr {s t t' : State} : ∀ {sh : SharesArg}, SharesMoved s sh t → t'.ft = t.ft →
    t'.supply = t.supply → SharesMoved s sh t'
  | none, h, hf, hs => ⟨hf.trans h.1, hs.trans h.2⟩
  | some _, h, hf, hs => ⟨h.positive, by simpa only [Hermetica.held, hf] using h.held,
      by simpa only [shares, hs] using h.supply, fun c t q hn => by rw [hf, h.others c t q hn],
      fun c t hn => by rw [hs, h.supplies c t hn]⟩

theorem SharesMoved.unlog {s t : State} {v : Value} : ∀ {sh : SharesArg}, SharesMoved (s.log v) sh t → SharesMoved s sh t
  | none, h => h
  | some _, h => ⟨h.positive, h.held, h.supply, h.others, h.supplies⟩

theorem update_shares (d : Nat) (u v : Principal) (s : State) (h : Typed s) (a : Nat) (add : Bool) (p : Principal) :
    (callN hbtc (d + 6) false ⟨u, v, accounts⟩ accounts "update-shares"
      [.uint a, .bool add, .principal p, .uint (shares s)] s).Sat fun v s' =>
        v = .ok (.uint (shares s')) ∧ SharesChanged s a add p s' ∧ s'.var = s.var ∧ s'.map = s.map ∧ s'.time = s.time ∨
          ∃ e, v = .err e := by
  cases add <;> simp only [clar_find] <;> clar_run [h, checked]
  all_goals first
    | exact .inr ⟨_, rfl⟩
    | refine .inl ⟨?_, ⟨‹_›, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
      · simp [shares, State.setSupply, State.setFt, State.log, State.move, clar_find]
      · simp [shares, held, State.setSupply, State.setFt, State.log, State.move, clar_find, signed] at * <;> omega
      · simp [shares, State.setSupply, State.setFt, State.log, State.move, clar_find, signed] at * <;> omega
      · intro c t q hn
        simp only [State.setSupply, State.setFt, State.log, State.move, clar_find] at *
        rw [ite_eq_right hn]
      · intro c t hn
        simp only [State.setSupply, State.setFt, State.log, State.move, clar_find] at *
        rw [ite_eq_right hn]

/-- What every successful `update-state` does. -/
structure Updated (s : State) (ops : List Op) (reward : RewardArg) (sh : SharesArg) (s' : State) : Prop where
  /-- Each amount moves by exactly what was asked … -/
  fees : (pendingFees s' : Int) = pendingFees s + delta "pending-fees" ops
  rf : (pendingRf s' : Int) = pendingRf s + delta "pending-rf" ops
  assets : (totalAssets s' : Int) = totalAssets s + delta "total-assets" ops + rewardDelta reward
  /-- … and so do the shares. -/
  tokens : SharesMoved s sh s'
  before : Priced s
  /-- Property 9: what is pending never exceeds total assets. -/
  solvent : pendingFees s' + pendingRf s' ≤ totalAssets s'
  /-- Property 11: while shares exist, the displayed price moves by no more than the limit … -/
  within : 0 < shares s' → Within (price s) (price s') (num s "max-deviation")
  /-- … and a reward needs the update window to have passed, and starts a new one. -/
  window : reward ≠ none → 0 < shares s' ∧ num s "last-log-ts" + num s "update-window" ≤ s.time ∧
    num s' "last-log-ts" = s.time
  /-- Without a reward, the time of the last one stays, like everything else. -/
  noReward : reward = none → OnlyChanged amounts s s'
  vars : OnlyChanged ("last-log-ts" :: amounts) s s'
  map : s'.map = s.map
  time : s'.time = s.time

/-! Events don't matter to any of this. -/
theorem Updated.unlog {s s' : State} {v : Value} {o r sh} (b : Updated (s.log v) o r sh s') : Updated s o r sh s' :=
  ⟨b.fees, b.rf, b.assets, b.tokens.unlog, b.before, b.solvent, b.within, b.window, b.noReward, b.vars, b.map, b.time⟩

theorem Updated.log {s s' : State} {v : Value} {o r sh} (b : Updated s o r sh s') : Updated s o r sh (s'.log v) :=
  ⟨b.fees, b.rf, b.assets, b.tokens.congr rfl rfl, b.before, b.solvent, b.within, b.window, b.noReward, b.vars, b.map, b.time⟩

clar_stop "state-hbtc-v1.get-share-price" "state-hbtc-v1.check-max-deviation" "state-hbtc-v1.update-shares"

/-- A state written out as a chain of numeric writes and events is well-formed. -/
local macro "typed" : tactic => `(tactic| repeat first | assumption | exact Typed.log _ (by assumption) | refine Typed.log _ ?_ | refine Typed.set ?_ _ _ (by decide))

set_option hygiene false in
/-- Replace the next reading of the share price by its specification. -/
local macro "read_price" : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
  rcases Out.Sat.use hx (share_price _ _ _ _ (by typed)) with ⟨v, s1, rfl, rfl, rfl, hp⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step
  clar_step))

set_option hygiene false in
local macro "check_deviation" : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "check-max-deviation" _ _ = x
  rcases Out.Sat.use hx (max_deviation _ _ _ _ (by typed) _ _ _) with ⟨v, s1, rfl, rfl, ⟨rfl, hw⟩ | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; simp
  · clar_step))

set_option maxHeartbeats 2000000 in
theorem any_update (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (ops : List Op) (reward : RewardArg)
    (sh : SharesArg) :
    (callN hbtc (d + 8) true ctx accounts "update-state"
      [.list (ops.map opValue), rewardValue reward, sharesValue sh] s).Sat fun v s' =>
        v = .ok (.bool true) ∧ hasRole s.map 6 ctx.self = true ∧ Updated s ops reward sh s' ∨ ∃ e, v = .err e := by
  simp only [clar_find]
  clar_step [h, checked]
  clar_args ha
  -- the price before
  generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
  rcases Out.Sat.use hx (share_price _ _ _ s h) with ⟨v, s0, rfl, rfl, e, hp0⟩ | ⟨e, s0, rfl⟩ <;> clear hx
  rotate_left
  · clar_step
  subst e
  clar_step [h, checked]
  split
  case isFalse => clar_step; simp
  clar_step [h, checked]
  split
  case isFalse => clar_step; simp
  clar_step [h, checked]
  -- the operations
  generalize hx : foldVals _ _ _ _ _ _ = x
  rcases Out.Sat.use hx (run_ops (d + 4) _ _ ops _ h) with ⟨v, t, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; simp
  · clar_step
  have ht := b.typed
  clar_step
  -- the shares
  have hs : shares s0 = shares t := by simp only [shares, b.supply]
  rcases sh with _ | ⟨n, m, q⟩ <;> simp only [sharesValue]
  case' some =>
    clar_step
    simp only [shares, clar_find] at hs
    rw [hs]
    generalize hx : callN hbtc _ _ _ _ "update-shares" _ _ = x
    rcases Out.Sat.use hx (update_shares _ _ _ t ht n m q) with ⟨v, t2, rfl, ⟨rfl, c, cv, cm, ct⟩ | ⟨e, rfl⟩⟩ | ⟨e, t2, rfl⟩ <;> clear hx
    rotate_left
    · clar_step; simp
    · clar_step
    have ht2 : Typed t2 := ht.congr cv cm
    have bn : ∀ n, n ∈ amounts → (num t2 n : Int) = num s0 n + delta n ops := fun n hn => by
      have := b.amount n hn; simp only [num, cv] at *; exact this
    have bo : OnlyChanged amounts s0 t2 := fun c n hn => by rw [cv]; exact b.vars c n hn
    have bm := cm.trans b.map
    have bt := ct.trans b.time
    clear cv cm ct
    have b2 : SharesMoved s0 (some (n, m, q)) t2 :=
      ⟨c.positive, by simpa only [held, b.ft] using c.held, by simpa only [shares, b.supply] using c.supply,
        fun c' t' q' hn => by rw [c.others c' t' q' hn, b.ft], fun c' t' hn => by rw [c.supplies c' t' hn, b.supply]⟩
    clear c
  case' none =>
    have ht2 := ht
    have bn := b.amount
    have bo := b.vars
    have bm := b.map
    have bt := b.time
    have b2 : SharesMoved s0 none t := ⟨b.ft, b.supply⟩
    simp only [shares, clar_find] at hs
    rw [hs]
  all_goals
    clear b hs
    rcases reward with _ | ⟨r, _ | _⟩ <;> simp only [rewardValue]
    all_goals
      clar_run [ht2, checked]
      all_goals try exact .inr ⟨_, rfl⟩
      repeat read_price
      check_deviation
      clar_step
      have n1 := bn "pending-fees" (by decide)
      have n2 := bn "pending-rf" (by decide)
      have n3 := bn "total-assets" (by decide)
      have n4 := bo.num (n := "max-deviation") (by decide)
      have n5 := bo.num (n := "update-window") (by decide)
      have n6 := bo.num (n := "last-log-ts") (by decide)
      refine .inl ⟨rfl, ‹_›, ?_, ?_, ?_, b2.congr rfl rfl, hp0, ?_, fun hs => ?_, fun hr => ?_, fun hr => ?_, ?_, bm, bt⟩
      · simpa only [pendingFees, num_log, num_set, String.reduceEq, ite_false] using n1
      · simpa only [pendingRf, num_log, num_set, String.reduceEq, ite_false] using n2
      · simp only [totalAssets, num_log, num_set, String.reduceEq, ite_true, ite_false, rewardDelta, signed,
          Bool.false_eq_true]
        omega
      · exact hp.1
      · have := hw hs
        simp only [num_log, num_set, String.reduceEq, ite_false, n4] at this
        exact this
      · first
          | exact absurd rfl hr
          | exact ⟨‹_›, by omega, by simp only [num_log, num_set, ite_true]⟩
      · first
          | exact bo
          | cases hr
      · intro c n hn
        have e : _ = s0.var c n := bo c n fun hh => hn ⟨hh.1, .tail _ hh.2⟩
        simp only [amounts, List.mem_cons, List.not_mem_nil, or_false, not_and, not_or, clar_find] at hn
        simp only [State.log, State.setVar]
        repeat' split
        all_goals first | exact e | (exfalso; simp_all)
clar_stop "state-hbtc-v1.update-state"
end Hermetica
