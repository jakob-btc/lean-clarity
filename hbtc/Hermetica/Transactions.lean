import Hermetica.SettlePending
import Hermetica.LossCovered
import Hermetica.Claims

/-!
# The properties

These are the statements to read. Each comes in two forms.

* `…_call`: for a call from anyone, whether a user or a contract such as a multisig. `Sat` says how the
  run may end: with a result that meets the condition, or in an abort. It rules out the model having no
  answer (`stuck`).
* `…_transaction`: the same for what a user's transaction leaves behind. It either did exactly what the
  property says, or it failed and changed nothing.

Call depth is any number from 10 up; the VM allows more than that.
-/
namespace Hermetica
open Clarity

/-- Property 10. `settle-pending`, called by a manager, pays out exactly what is pending and leaves holders
as they were. Otherwise it returns an error and changes nothing, or aborts. -/
theorem settle_pending_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) :
    (contractCall hbtc (d + 10) sender caller controller "settle-pending" [] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (hasRole s.map 4 caller = true ∧ Settled s s') ∨ (∃ e, v = .err e) ∧ s' = s :=
  settle_pending d ⟨sender, caller, caller⟩ s h

theorem settle_pending_transaction (d : Nat) (sender : Principal) (s : State) (h : Typed s) :
    let r := (transact hbtc (d + 10) sender controller "settle-pending" [] s).result s
    (r.1 = some (.ok (.bool true)) ∧ hasRole s.map 4 sender = true ∧ Settled s r.2) ∨
      (r.1 = none ∨ ∃ e, r.1 = some (.err e)) ∧ r.2 = s :=
  (settle_pending_call d sender sender s h).result

/-- Property 1. `log-reward`, called by a rewarder, with a shortfall the reserve fund can cover, leaves
holders' net assets and share price exactly as they were. Otherwise it returns an error and changes
nothing, or aborts. -/
theorem log_reward_covered_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (reward : Nat)
    (pos : Bool) (hc : Covered s reward pos) :
    (contractCall hbtc (d + 10) sender caller controller "log-reward" [.uint reward, .bool pos] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (hasRole s.map 3 caller = true ∧ LossCovered s reward pos s') ∨
        (∃ e, v = .err e) ∧ s' = s :=
  log_reward_covered d ⟨sender, caller, caller⟩ s h reward pos hc

theorem log_reward_covered_transaction (d : Nat) (sender : Principal) (s : State) (h : Typed s) (reward : Nat)
    (pos : Bool) (hc : Covered s reward pos) :
    let r := (transact hbtc (d + 10) sender controller "log-reward" [.uint reward, .bool pos] s).result s
    (r.1 = some (.ok (.bool true)) ∧ hasRole s.map 3 sender = true ∧ LossCovered s reward pos r.2) ∨
      (r.1 = none ∨ ∃ e, r.1 = some (.err e)) ∧ r.2 = s :=
  (log_reward_covered_call d sender sender s h reward pos hc).result

/-- Property 2, with what property 11 says about rewards. `log-reward`, called by a rewarder, moves net assets
by exactly `netChange`: the reward less fees and the reserve's share, or minus whatever the reserve fund
could not cover. -/
theorem log_reward_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (reward : Nat) (pos : Bool) :
    (contractCall hbtc (d + 10) sender caller controller "log-reward" [.uint reward, .bool pos] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (hasRole s.map 3 caller = true ∧ Rewarded s reward pos s') ∨
        (∃ e, v = .err e) ∧ s' = s :=
  log_reward d ⟨sender, caller, caller⟩ s h reward pos

theorem log_reward_transaction (d : Nat) (sender : Principal) (s : State) (h : Typed s) (reward : Nat) (pos : Bool) :
    let r := (transact hbtc (d + 10) sender controller "log-reward" [.uint reward, .bool pos] s).result s
    (r.1 = some (.ok (.bool true)) ∧ hasRole s.map 3 sender = true ∧ Rewarded s reward pos r.2) ∨
      (r.1 = none ∨ ∃ e, r.1 = some (.err e)) ∧ r.2 = s :=
  (log_reward_call d sender sender s h reward pos).result

/-- Property 11, over time: two rewards are at least one update window apart. In between, the window must
stay as it was and the recorded time of the last reward must not go back. -/
theorem rewards_apart {s s1 t t' : State} {r r' : Nat} {pos pos' : Bool} (a : Rewarded s r pos s1)
    (b : Rewarded t r' pos' t') (hl : num s1 "last-log-ts" ≤ num t "last-log-ts")
    (hw : num t "update-window" = num s "update-window") : s.time + num s "update-window" ≤ t.time := by
  have := a.window; have := b.window; omega

/-- Property 3. A successful `deposit` never lowers the exact share price: see `Deposited.price`. -/
theorem deposit_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (assets : Nat) (affiliate : Value) :
    (contractCall hbtc (d + 10) sender caller vault "deposit" [.uint assets, affiliate] s).Sat fun v s' =>
      v = .ok (.uint (sharesFor s assets)) ∧ Deposited s caller assets s' ∨ (∃ e, v = .err e) ∧ s' = s :=
  deposit d ⟨sender, caller, caller⟩ s h assets affiliate

theorem deposit_transaction (d : Nat) (sender : Principal) (s : State) (h : Typed s) (assets : Nat) (affiliate : Value) :
    let r := (transact hbtc (d + 10) sender vault "deposit" [.uint assets, affiliate] s).result s
    (r.1 = some (.ok (.uint (sharesFor s assets))) ∧ Deposited s sender assets r.2) ∨
      (r.1 = none ∨ ∃ e, r.1 = some (.err e)) ∧ r.2 = s :=
  (deposit_call d sender sender s h assets affiliate).result

/-- Property 4. A successful `fund-claim` never lowers the exact share price while shares remain: see
`Funded.price`. When few shares would remain, rounding can push the price past the deviation limit, and the
contract then refuses to fund the claim. When none remain, the sats that rounding left stay in net assets
and go to the next depositor, whose deposit is refused if it is too small for them. `rounding_left` bounds
them. All three are examples below. -/
theorem fund_claim_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (id : Nat) :
    (contractCall hbtc (d + 10) sender caller vault "fund-claim" [.uint id] s).Sat fun v s' =>
      (∃ c, v = .ok (.uint (assetsFor c.shares (price s))) ∧ (hasRole s.map 4 caller = true ∨ c.readyAt ≤ s.time) ∧
        Funded s [(id, c)] s') ∨ (∃ e, v = .err e) ∧ s' = s :=
  fund_claim d ⟨sender, caller, caller⟩ s h id

/-- Property 4 for `fund-claim-many`, which funds every claim in the list that exists. -/
theorem fund_claim_many_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (ids : List Nat) :
    (contractCall hbtc (d + 10) sender caller vault "fund-claim-many" [.list (ids.map .uint)] s).Sat fun v s' =>
      (∃ l, v = .ok (.bool true) ∧ hasRole s.map 4 caller = true ∧ l ≠ [] ∧ Funded s l s' ∧
        ∀ i, i ∈ l.map Prod.fst ↔ i ∈ ids ∧ s.map vault "claims" (claimKey i) ≠ none) ∨ (∃ e, v = .err e) ∧ s' = s :=
  fund_claim_many d ⟨sender, caller, caller⟩ s h ids

/-- Property 5. A deposit earns `n` shares. If a claim for at most `n` shares is funded while net assets and
supply are as the deposit left them, it is worth at most the deposit, before the exit fee. This is about one
claim, funded by `fund-claim`. Shares must
exist before the deposit: a first depositor also gets any sats left from earlier rounding. -/
theorem round_trip_call (d : Nat) (sender caller sender' caller' : Principal) (s s1 t t' : State) (h : Typed s)
    (ht : Typed t) (assets n id x : Nat) (affiliate : Value) (c : Claim) (h0 : 0 < shares s)
    (h1 : contractCall hbtc (d + 10) sender caller vault "deposit" [.uint assets, affiliate] s = .ok (.ok (.uint n)) s1)
    (ha : netAssets t = netAssets s1) (hs : shares t = shares s1) (hc : HasClaim t.map id c) (hn : c.shares ≤ n)
    (h2 : contractCall hbtc (d + 10) sender' caller' vault "fund-claim" [.uint id] t = .ok (.ok (.uint x)) t') :
    x ≤ assets := by
  have a := deposit_call d sender caller s h assets affiliate
  have b := fund_claim_call d sender' caller' t ht id
  rw [h1] at a; rw [h2] at b
  rcases a with ⟨e, a⟩ | ⟨⟨_, e⟩, -⟩ <;> simp only [Value.ok.injEq, Value.uint.injEq, reduceCtorEq] at e
  rcases b with ⟨c', e', -, b⟩ | ⟨⟨_, e'⟩, -⟩ <;> simp only [Value.ok.injEq, Value.uint.injEq, reduceCtorEq] at e'
  have hv : c'.value = c.value := Option.some.inj ((b.claims.each (id, c') (by simp)).1.symm.trans hc)
  have hsh : c'.shares = c.shares := by simp only [Claim.value, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq] at hv; simpa using hv.2.2.2.2.2.1
  subst e e'
  exact round_trip h0 a (hsh ▸ hn) ha hs

/-- Properties 9 and 11 for `update-state`, the only function that changes these amounts: `Updated.solvent`
and `Updated.within`. Only protocol contracts may call it. -/
theorem update_state_call (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) (ops : List Op)
    (reward : RewardArg) (sh : SharesArg) :
    (contractCall hbtc (d + 8) sender caller accounts "update-state"
      [.list (ops.map opValue), rewardValue reward, sharesValue sh] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ hasRole s.map 6 caller = true ∧ Updated s ops reward sh s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  have hu := any_update d ⟨sender, caller, caller⟩ s h ops reward sh
  unfold contractCall
  generalize hx : callN hbtc _ _ _ _ _ _ _ = x at *
  cases x with
  | ok v s' =>
    rcases hu with hu | ⟨e, rfl⟩
    · exact .inl hu
    · exact .inr ⟨⟨e, rfl⟩, callN_err (by simp only [clar_find]; rintro _ ⟨⟩; rfl) hx⟩
  | abort => trivial
  | ret => exact hu
  | stuck => exact hu

/-- The `price` in these statements is what the contract's own `get-share-price` returns. -/
theorem price_is_share_price (d : Nat) (sender caller : Principal) (s : State) (h : Typed s) :
    (contractCall hbtc (d + 4) sender caller accounts "get-share-price" [] s).Sat fun v s' =>
      v = .uint (price s) ∧ s' = s := by
  unfold contractCall
  exact (share_price_ext d _ s h).imp fun _ _ h => ⟨h.1, h.2.1⟩

check_axioms settle_pending_call
check_axioms settle_pending_transaction
check_axioms log_reward_covered_call
check_axioms log_reward_covered_transaction
check_axioms log_reward_call
check_axioms log_reward_transaction
check_axioms rewards_apart
check_axioms deposit_call
check_axioms deposit_transaction
check_axioms fund_claim_call
check_axioms fund_claim_many_call
check_axioms round_trip_call
check_axioms update_state_call
check_axioms rounding_left
check_axioms price_is_share_price

/-! ## The properties are not vacuous

Small states in which the transactions succeed, and the cases the statements carve out. -/
namespace Example

def user : Principal := .standard 7

def state : State where
  var c n :=
    if c = hq then (if n = "protocol-enabled" then some (.bool true) else none)
    else if c = accounts then
      if n ∈ boolVars ∨ n ∈ ["request-redeem-enabled", "redeem-enabled"] then some (.bool true)
      else (([("total-assets", 1000000000), ("pending-fees", 300000), ("pending-rf", 200000), ("mgmt-fee", 500),
        ("perf-fee", 1000), ("max-reward", 100), ("max-deviation", 100),
        ("deposit-cap", 2000000000), ("claim-id", 0), ("cooldown", 0), ("express-cooldown", 0),
        ("exit-fee", 0), ("express-fee", 0), ("min-redeem", 0)] : List (String × Nat)).lookup n).elim
          (if n ∈ uintVars then some (.uint 0) else none) (fun x => some (.uint x))
    else if c = blacklist ∨ c = token then some (.bool false)
    else none
  map c n k :=
    if c = hq ∧ n = "roles" then some (.tuple [("active", .bool true)])
    else if c = accounts ∧ n = "assets" ∧ k = assetKey sbtc then
      some (.tuple [("active", .bool true), ("is-stablecoin", .bool false), ("max-slippage", .uint 0),
        ("price-feed-id", .buff []), ("token-base", .uint 100000000)])
    else none
  ft c t p :=
    if c = sbtc ∧ t = "sbtc-token" then
      if p = reserve then 900000000 else if p = reserveFund then 5000000 else if p = user then 60000 else 0
    else 0
  supply c t := if c = token ∧ t = "hBTC" then 950000000 else 0
  moved := []
  events := []
  time := 1800000000
  height := 1
  burnHeight := 1

def after (f : String) (args : List Value) : Option Value × State :=
  (transact hbtc 64 user controller f args state).result state

-- Settling pays 300000 to the fee collector and 200000 to the reserve fund.
#guard (after "settle-pending" []).1 = some (.ok (.bool true))
#guard spendable (after "settle-pending" []).2 feeCollector = 300000
#guard spendable (after "settle-pending" []).2 reserveFund = 5200000
#guard price (after "settle-pending" []).2 = price state ∧ price state = 105210526

-- A loss of 1000000 leaves the share price alone; the reserve fund covers the loss and the fee.
#guard (after "log-reward" [.uint 1000000, .bool false]).1 = some (.ok (.bool true))
#guard shortfall state 1000000 false = 1000000 + mgmtFee state ∧ 0 < mgmtFee state
#guard price (after "log-reward" [.uint 1000000, .bool false]).2 = price state

-- So does a gain too small to pay the management fee.
#guard mgmtFee state > 1000
#guard (after "log-reward" [.uint 1000, .bool true]).1 = some (.ok (.bool true))
#guard netAssets (after "log-reward" [.uint 1000, .bool true]).2 = netAssets state

-- A loss the reserve fund cannot cover does move the price, so `Covered` matters.
#guard (after "log-reward" [.uint 9000000, .bool false]).1 = some (.ok (.bool true))
#guard price (after "log-reward" [.uint 9000000, .bool false]).2 < price state

-- Property 2: a gain above its fees raises net assets by the reward less fees and the reserve's share.
#guard (after "log-reward" [.uint 5000000, .bool true]).1 = some (.ok (.bool true))
#guard netAssets (after "log-reward" [.uint 5000000, .bool true]).2 = netAssets state + netChange state 5000000 true
#guard 0 < netChange state 5000000 true ∧ netChange state 5000000 true < 5000000
-- A loss of 9000000 plus the fee, less the fund's 5000000 and the 200000 set aside for it, falls on holders.
#guard netAssets (after "log-reward" [.uint 9000000, .bool false]).2 =
  netAssets state - (9000000 + mgmtFee state - 5200000 : Nat)

/-- One user transaction to the vault after another. -/
def next (s : State) (f : String) (args : List Value) : Option Value × State :=
  (transact hbtc 64 user vault f args s).result s

-- Deposit 50000 sats, claim the shares, fund the claim and redeem it: 49999 come back.
def deposited := next state "deposit" [.uint 50000, .none]
#guard deposited.1 = some (.ok (.uint 47523)) ∧ sharesFor state 50000 = 47523
#guard netAssets state * shares deposited.2 ≤ netAssets deposited.2 * shares state
def requested := next deposited.2 "request-redeem" [.uint 47523, .bool false]
#guard requested.1 = some (.ok (.uint 1))
def funded := next requested.2 "fund-claim" [.uint 1]
#guard funded.1 = some (.ok (.uint 49999))
#guard netAssets requested.2 * shares funded.2 ≤ netAssets funded.2 * shares requested.2
#guard (next funded.2 "redeem" [.uint 1]).1 = some (.ok (.uint 49999))
-- A claim is funded once.
#guard (next funded.2 "fund-claim" [.uint 1]).1 = some (.err (.uint 103005))

-- Two claims in one call. The number 9 has no claim and is skipped; a repeated number is refused.
def two := (next (next deposited.2 "request-redeem" [.uint 20000, .bool false]).2 "request-redeem" [.uint 27523, .bool false]).2
def many (ids : List Nat) := next two "fund-claim-many" [.list (ids.map .uint)]
#guard (many [1, 9, 2]).1 = some (.ok (.bool true))
#guard shares (many [1, 9, 2]).2 = shares state
#guard netAssets two * shares (many [1, 9, 2]).2 ≤ netAssets (many [1, 9, 2]).2 * shares two
#guard (many [1, 1]).1 = some (.err (.uint 103005))

/-- 1000 sats and 700 shares, `n` of which are in claim 1. -/
def small (n : Nat) : State := { state with
  var := fun c m => if c = accounts ∧ m = "total-assets" then some (.uint 1000)
    else if c = accounts ∧ (m = "pending-fees" ∨ m = "pending-rf") then some (.uint 0) else state.var c m
  map := fun c m k => if c = vault ∧ m = "claims" ∧ k = claimKey 1 then
      some (Claim.value ⟨user, n, none, none, none, 0, 0, false⟩) else state.map c m k
  ft := fun c t p => if c = token ∧ p = vault then n else state.ft c t p
  supply := fun c t => if c = token ∧ t = "hBTC" then 700 else 0 }

-- Funding every last share can leave a few sats, here one …
def emptied := next (small 700) "fund-claim" [.uint 1]
#guard emptied.1 = some (.ok (.uint 999)) ∧ shares emptied.2 = 0 ∧ netAssets emptied.2 = 1
-- … which go to the next depositor: 500 sats buy 500 shares of 501.
def refilled := next emptied.2 "deposit" [.uint 500, .none]
#guard refilled.1 = some (.ok (.uint 500)) ∧ netAssets refilled.2 = 501

-- A deposit so small that the leftover sat moves its price past the limit is refused.
#guard (next emptied.2 "deposit" [.uint 50, .none]).1 = some (.err (.uint 102014))

-- When one share would remain, the leftover sats would lift its price past the limit, so funding is refused.
#guard price (small 699) = 142857142 ∧ assetsFor 699 142857142 = 998
#guard (next (small 699) "fund-claim" [.uint 1]).1 = some (.err (.uint 102014))
#guard (next (small 699) "fund-claim" [.uint 1]).2.supply token "hBTC" = 700
-- The amount left grows with the shares funded: 100 hBTC of them can leave about 100 sats.
def large : State := { small 10000000000 with
  var := fun c m => if c = accounts ∧ m = "total-assets" then some (.uint 10000000099) else (small 0).var c m
  supply := fun c t => if c = token ∧ t = "hBTC" then 10000000000 else 0
  ft := fun c t p => if c = sbtc ∧ p = reserve then 10000000099 else (small 10000000000).ft c t p }
#guard netAssets (next large "fund-claim" [.uint 1]).2 = 99 ∧ shares (next large "fund-claim" [.uint 1]).2 = 0
-- With more shares left over, it goes through.
#guard (next (small 350) "fund-claim" [.uint 1]).1 = some (.ok (.uint 499))

/-- The same, but nobody is a manager, and claim 1 can be funded from `ready`. -/
def unmanaged (ready : Nat) : State := { small 350 with
  map := fun c m k => if c = hq ∧ k = roleKey 4 user then none
    else if c = vault ∧ m = "claims" ∧ k = claimKey 1 then some (Claim.value ⟨user, 350, none, none, none, 0, ready, false⟩)
    else state.map c m k }
-- Anyone may fund a claim that has cooled down, but not before, and not through `fund-claim-many`.
#guard (next (unmanaged state.time) "fund-claim" [.uint 1]).1 = some (.ok (.uint 499))
#guard (next (unmanaged (state.time + 1)) "fund-claim" [.uint 1]).1 = some (.err (.uint 103004))
#guard (next (unmanaged state.time) "fund-claim-many" [.list [.uint 1]]).1.any fun | .err _ => true | _ => false

/-- The first state with an empty reserve fund. -/
def unfunded : State := { state with
  var := fun c m => if c = accounts ∧ m = "pending-rf" then some (.uint 0) else state.var c m
  ft := fun c t p => if p = reserveFund then 0 else state.ft c t p }
-- A gain too small for the management fee then costs holders the difference.
def shortGain := (transact hbtc 64 user controller "log-reward" [.uint 1000, .bool true] unfunded).result unfunded
#guard shortGain.1 = some (.ok (.bool true))
#guard netAssets shortGain.2 = netAssets unfunded - (mgmtFee unfunded - 1000 : Nat)

/-- The first loss is one the theorem covers. -/
theorem covered : Covered state 1000000 false :=
  ⟨by simp, by decide +kernel⟩

/-- The example state meets the theorems' assumption. -/
theorem typed : Typed state := by
  refine ⟨?_, ?_, ⟨true, by decide⟩, fun k => .inr ⟨true, rfl⟩, fun k => ?_, fun k => .inl rfl, ⟨false, by decide⟩,
    ⟨false, by decide⟩, fun k => .inl rfl⟩
  · intro n hn
    simp only [uintVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · intro n hn
    simp only [boolVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · by_cases e : k = assetKey sbtc
    · exact .inr ⟨true, false, 0, [], 100000000, by simp [state, e]⟩
    · exact .inl (by simp [state, e])

/-- So do the small ones. -/
theorem small_typed (n : Nat) : Typed (small n) := by
  refine ⟨?_, ?_, typed.enabled, fun k => .inr ⟨true, by simp [small, state]⟩, fun k => ?_, fun k => ?_, typed.soft, typed.full, fun k => .inl ?_⟩
  · intro n hn
    simp only [uintVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · intro n hn
    simp only [boolVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · have e : accounts ≠ vault := by decide
    simpa [small, e] using typed.assets k
  · by_cases e : k = claimKey 1
    · exact .inr ⟨⟨user, n, none, none, none, 0, 0, false⟩, by simp only [small, e, and_self, ite_true]⟩
    · exact .inl (by simp [small, state, e])
  · simp [small, state]

check_axioms small_typed
check_axioms covered
check_axioms typed

end Example
end Hermetica
