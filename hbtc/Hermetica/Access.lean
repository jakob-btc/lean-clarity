import Hermetica.Claims

/-!
# Property 8: who may call what

`table` is the access table: every public function of the nine hBTC contracts, who may call it,
and what it may change. `access` proves it. `complete` proves that no function is missing.

Where the table names a role, `access` covers it. The seven functions whose caller is decided another way, such as
by a claim's user, have theorems of their own: `Callers.lean` lists them.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-! ## Roles -/

inductive Role where
  | owner | guardian | rewarder | manager | feeSetter | protocol | blacklister
deriving DecidableEq, Repr

/-- The function that checks a role. -/
def Role.check : Role → Fn
  | .owner => (hq, "check-is-owner")
  | .guardian => (hq, "check-is-guardian")
  | .rewarder => (hq, "check-is-rewarder")
  | .manager => (hq, "check-is-manager")
  | .feeSetter => (hq, "check-is-fee-setter")
  | .protocol => (hq, "check-is-protocol")
  | .blacklister => (blacklist, "check-is-blacklister")

/-- `p` has the role, according to storage. -/
def Role.holds (s : State) (p : Principal) : Role → Prop
  | .owner => s.var hq "owner" = some (.principal p)
  | .guardian => hasRole s.map 1 p = true
  | .rewarder => hasRole s.map 3 p = true
  | .manager => hasRole s.map 4 p = true
  | .feeSetter => hasRole s.map 5 p = true
  | .protocol => hasRole s.map 6 p = true
  | .blacklister => s.map blacklist "blacklister" (assetKey p) = some (.tuple [("active", .bool true)])

/-- Role entries hold values of their declared type, which Clarity guarantees. -/
structure RolesOk (s : State) : Prop where
  roles : RolesTyped s.map
  blacklisters : ∀ k, s.map blacklist "blacklister" k = none ∨ ∃ b, s.map blacklist "blacklister" k = some (.tuple [("active", .bool b)])

theorem Role.refuses {s : State} (h : RolesOk s) (r : Role) (p : Principal) (hr : ¬ r.holds s p) :
    Refuses hbtc r.check p s := by
  intro d inter ctx rest t hi ht
  have hm : t.map = s.map := funext fun c => funext fun n => ht.map c n (by simp)
  have hv : t.var = s.var := funext fun c => funext fun n => ht.var c n (by simp)
  have hs : (callee inter ctx r.check.1).self = r.check.1 := by
    unfold callee; split
    · rfl
    · exact hi.resolve_left ‹_›
  have h1 : RolesTyped t.map := hm ▸ h.roles
  have h2 := h.blacklisters (assetKey p)
  rw [← hm] at h2
  cases r <;> simp only [Role.holds, ← hm, ← hv, Role.check, clar_find, assetKey, Bool.not_eq_true] at * <;> clear hm hv hi ht h
  all_goals
    cases rest
    rotate_left
    · rcases d with _ | d <;> clar_step [hs] <;> trivial
  case owner =>
    cases h3 : t.var (.contract deployer "hq-v1") "owner" with
    | none => rcases d with _ | _ | d <;> clar_step [hs, h3] <;> trivial
    | some v =>
      have : ¬ Value.principal p = v := fun e => hr (by rw [h3, e])
      rcases d with _ | _ | d <;> clar_step [hs, h3, this] <;> first | trivial | exact .inr ⟨_, rfl⟩
  case blacklister =>
    rcases h2 with h2 | ⟨_ | _, h2⟩
    · rcases d with _ | _ | d <;> clar_step [hs, h2] <;> first | trivial | exact .inr ⟨_, rfl⟩
    · rcases d with _ | _ | d <;> clar_step [hs, h2] <;> first | trivial | exact .inr ⟨_, rfl⟩
    · exact absurd h2 hr
  all_goals
    rcases d with _ | _ | _ | d <;> clar_step [hs, get_role, h1, hr] <;> first | trivial | exact .inr ⟨_, rfl⟩
/-- The check for the caller and the recipient together, which the reserves use. -/
theorem protocol_two_refuses {s : State} (h : RolesOk s) (p : Principal) (hr : ¬ Role.protocol.holds s p) :
    Refuses hbtc (hq, "check-is-protocol-two") p s := by
  intro d inter ctx rest t hi ht
  have hm : t.map = s.map := funext fun c => funext fun n => ht.map c n (by simp)
  have hs : (callee inter ctx hq).self = hq := by
    unfold callee; split
    · rfl
    · exact hi.resolve_left ‹_›
  have h1 : RolesTyped t.map := hm ▸ h.roles
  simp only [Role.holds, ← hm, clar_find, Bool.not_eq_true] at *
  clear hm hi ht h
  rcases rest with _ | ⟨q, _ | ⟨_, _⟩⟩
  rotate_left
  · cases q <;> rcases d with _ | _ | _ | _ | d <;> clar_step [hs, get_role, h1, hr] <;> first | trivial | exact .inr ⟨_, rfl⟩
  all_goals rcases d with _ | d <;> clar_step [hs] <;> trivial

/-- The source of `f` checks that its caller has role `r`, before it does anything but read. -/
def Role.guards (r : Role) (p : Principal) (f : String) (closed : Bool := false) : Bool :=
  guardedBy hbtc p f r.check closed || r = .protocol && guardedBy hbtc p f (hq, "check-is-protocol-two") closed

/-! ## The table -/

/-- Functions of one contract with the same entry: who may call them (`none` if that is not a matter of a role), and what they
may change. -/
structure Row where
  contract : Principal
  fns : List String
  who : Option Role
  cells : List Cell

/-- hBTC's balances, and its supply. -/
abbrev hbtcCells : List Cell := [.ft token "hBTC", .supply token "hBTC"]
abbrev sbtcCells : List Cell := [.ft sbtc "sbtc-token"]
/-- sBTC locks what is on its way to Bitcoin, and records the withdrawal. -/
abbrev withdrawalCells : List Cell := [.ft sbtc "sbtc-token", .supply sbtc "sbtc-token", .ft sbtc "sbtc-token-locked",
  .supply sbtc "sbtc-token-locked", .var SbtcRegistry.contract.id "last-withdrawal-request-id",
  .map SbtcRegistry.contract.id "withdrawal-requests"]
/-- The totals that `update-state` keeps. -/
abbrev bookCells : List Cell := [.var accounts "total-assets", .var accounts "pending-fees", .var accounts "pending-rf"]
abbrev rewardTime : Cell := .var accounts "last-log-ts"
abbrev claims : Cell := .map vault "claims"
abbrev expressCells : List Cell := [.var accounts "last-express-ts", .var accounts "current-express-limit"]
abbrev waiting (c : Principal) : Cell := .map c "update-requests"

/-- One setting with a timelock: confirming it changes `cell`. -/
def confirms (f : String) (cell : Cell) : Row := ⟨accounts, [f], none, [cell, waiting accounts]⟩
def switch (r : Role) (f v : String) : Row := ⟨accounts, [f], some r, [.var accounts v]⟩

def table : List Row := [
  -- Users
  ⟨vault, ["deposit"], none, sbtcCells ++ hbtcCells ++ bookCells⟩,
  ⟨vault, ["request-redeem"], none, [.ft token "hBTC", claims, .var accounts "claim-id"] ++ expressCells⟩,
  ⟨vault, ["cancel-redeem"], none, [.ft token "hBTC", claims]⟩,
  ⟨vault, ["redeem", "redeem-many"], none, claims :: sbtcCells⟩,
  ⟨vault, ["redeem-peg-out", "redeem-peg-out-many"], none, claims :: withdrawalCells⟩,
  ⟨vault, ["fund-claim"], none, claims :: sbtcCells ++ hbtcCells ++ bookCells⟩,
  ⟨vault, ["fund-claim-many"], some .manager, claims :: sbtcCells ++ hbtcCells ++ bookCells⟩,
  ⟨token, ["transfer"], none, [.ft token "hBTC"]⟩,
  -- Accounting
  ⟨controller, ["log-reward"], some .rewarder, rewardTime :: sbtcCells ++ hbtcCells ++ bookCells⟩,
  ⟨controller, ["settle-pending"], some .manager, sbtcCells ++ hbtcCells ++ bookCells⟩,
  ⟨accounts, ["update-state"], some .protocol, rewardTime :: hbtcCells ++ bookCells⟩,
  ⟨accounts, ["increment-claim-id"], some .protocol, [.var accounts "claim-id"]⟩,
  ⟨accounts, ["check-request-redeem-auth"], none, expressCells⟩,
  ⟨token, ["mint-for-protocol", "burn-for-protocol"], some .protocol, hbtcCells⟩,
  -- Moving assets
  ⟨reserve, ["transfer"], some .protocol, [.ft sbtc "sbtc-token", .ft token "hBTC"]⟩,
  ⟨reserveFund, ["transfer"], some .protocol, [.ft sbtc "sbtc-token", .ft token "hBTC"]⟩,
  ⟨FeeCollector.contract.id, ["withdraw"], none, [.ft sbtc "sbtc-token", .ft token "hBTC"]⟩,
  -- Owner and roles
  ⟨hq, ["set-protocol-enabled"], some .owner, [.var hq "protocol-enabled"]⟩,
  ⟨hq, ["disable-protocol"], some .guardian, [.var hq "protocol-enabled"]⟩,
  ⟨hq, ["request-new-timelock", "cancel-new-timelock"], some .owner, [.var hq "next-timelock"]⟩,
  ⟨hq, ["confirm-new-timelock"], none, [.var hq "timelock"]⟩,
  ⟨hq, ["request-new-owner", "cancel-new-owner"], some .owner, [.var hq "next-owner"]⟩,
  ⟨hq, ["claim-owner"], none, [.var hq "owner"]⟩,
  ⟨hq, ["request-guardian-update", "request-trader-update", "request-rewarder-update", "request-manager-update",
    "request-fee-setter-update", "request-protocol-update", "cancel-guardian-request", "cancel-trader-request",
    "cancel-rewarder-request", "cancel-manager-request", "cancel-fee-setter-request", "cancel-protocol-request"],
    some .owner, [waiting hq]⟩,
  ⟨hq, ["confirm-guardian-request", "confirm-trader-request", "confirm-rewarder-request", "confirm-manager-request",
    "confirm-fee-setter-request", "confirm-protocol-request"], none, [.map hq "roles", waiting hq]⟩,
  -- Settings with a timelock
  ⟨accounts, ["request-max-reward-update", "request-max-deviation-update", "request-max-slippage-update",
    "request-min-redeem-update", "request-cooldown-update", "request-express-cooldown-update", "request-express-limit-update",
    "request-express-window-update", "request-update-window-update", "request-mgmt-fee-update", "request-perf-fee-update",
    "request-exit-fee-update", "request-express-fee-update", "request-asset-add", "request-asset-remove",
    "request-external-add", "request-external-remove", "cancel-max-reward-request", "cancel-max-deviation-request",
    "cancel-max-slippage-request", "cancel-min-redeem-request", "cancel-cooldown-request", "cancel-express-cooldown-request",
    "cancel-express-limit-request", "cancel-express-window-request", "cancel-update-window-request", "cancel-mgmt-fee-request",
    "cancel-perf-fee-request", "cancel-exit-fee-request", "cancel-express-fee-request", "cancel-asset-request",
    "cancel-external-request"], some .owner, [waiting accounts]⟩,
  confirms "confirm-max-reward-request" (.var accounts "max-reward"),
  confirms "confirm-max-deviation-request" (.var accounts "max-deviation"),
  confirms "confirm-max-slippage-request" (.var accounts "max-slippage"),
  confirms "confirm-min-redeem-request" (.var accounts "min-redeem"),
  confirms "confirm-cooldown-request" (.var accounts "cooldown"),
  confirms "confirm-express-cooldown-request" (.var accounts "express-cooldown"),
  confirms "confirm-express-limit-request" (.var accounts "express-limit"),
  confirms "confirm-express-window-request" (.var accounts "express-window"),
  confirms "confirm-update-window-request" (.var accounts "update-window"),
  confirms "confirm-mgmt-fee-request" (.var accounts "mgmt-fee"),
  confirms "confirm-perf-fee-request" (.var accounts "perf-fee"),
  confirms "confirm-exit-fee-request" (.var accounts "exit-fee"),
  confirms "confirm-express-fee-request" (.var accounts "express-fee"),
  confirms "confirm-asset-request" (.map accounts "assets"),
  confirms "confirm-external-request" (.map accounts "externals"),
  -- Settings without a timelock
  ⟨accounts, ["set-fee-address"], some .owner, [.var accounts "fee-address"]⟩,
  ⟨accounts, ["set-deposit-cap"], some .owner, [.var accounts "deposit-cap"]⟩,
  ⟨accounts, ["set-min-deposit"], some .owner, [.var accounts "min-deposit"]⟩,
  ⟨accounts, ["set-reserve-rate"], some .owner, [.var accounts "reserve-rate"]⟩,
  ⟨accounts, ["set-staleness-window"], some .owner, [.var accounts "staleness-window"]⟩,
  ⟨accounts, ["set-asset-slippage"], some .owner, [.map accounts "assets"]⟩,
  ⟨accounts, ["set-custom-cooldown", "remove-custom-cooldown"], some .owner, [.map accounts "custom-cooldown"]⟩,
  ⟨accounts, ["set-custom-exit-fee", "set-custom-exit-fee-many", "remove-custom-exit-fee", "remove-custom-exit-fee-many"],
    some .feeSetter, [.map accounts "custom-exit-fee"]⟩,
  switch .owner "set-vault-enabled" "vault-enabled", switch .guardian "disable-vault" "vault-enabled",
  switch .owner "set-transfer-enabled" "transfer-enabled", switch .guardian "disable-transfer" "transfer-enabled",
  switch .owner "set-deposit-enabled" "deposit-enabled", switch .guardian "disable-deposits" "deposit-enabled",
  switch .owner "set-redeem-enabled" "redeem-enabled", switch .guardian "disable-redeem" "redeem-enabled",
  switch .owner "set-trading-enabled" "trading-enabled", switch .guardian "disable-trading" "trading-enabled",
  switch .owner "set-reward-enabled" "reward-enabled", switch .guardian "disable-reward" "reward-enabled",
  switch .owner "set-swap-enabled" "swap-enabled", switch .guardian "disable-swap" "swap-enabled",
  switch .owner "set-request-redeem-enabled" "request-redeem-enabled",
  switch .owner "set-express-enabled" "express-enabled",
  switch .owner "set-express-limit-enabled" "express-limit-enabled",
  ⟨token, ["set-token-name"], some .owner, [.var token "token-name"]⟩,
  ⟨token, ["set-token-uri"], some .owner, [.var token "token-uri"]⟩,
  ⟨token, ["set-blacklist-enabled"], some .owner, [.var token "blacklist-enabled"]⟩,
  -- Blacklist
  ⟨blacklist, ["add-blacklist", "remove-blacklist"], some .blacklister, [.map blacklist "blacklist"]⟩,
  ⟨blacklist, ["set-blacklister"], some .owner, [.map blacklist "blacklister"]⟩,
  ⟨blacklist, ["set-soft-blacklist-enabled"], some .owner, [.var blacklist "soft-blacklist-enabled"]⟩,
  ⟨blacklist, ["set-full-blacklist-enabled"], some .owner, [.var blacklist "full-blacklist-enabled"]⟩]

/-- These take a token from their caller and call it. Their entries are proved only for a token that is one of the twelve
contracts: any other runs its own code, which the model doesn't have. -/
def tokenFromCaller : List Fn := [(reserve, "transfer"), (reserveFund, "transfer"), (FeeCollector.contract.id, "withdraw"),
  (accounts, "request-asset-add")]

/-- The table's functions, by contract and name. -/
def listed : List Fn := table.flatMap fun r => r.fns.map (r.contract, ·)

/-- The table lists every public function of the nine contracts, once. -/
theorem complete : listed.Nodup ∧ listed.length = 130 ∧
    ∀ c ∈ [Controller.contract, Accounts.contract, Hq.contract, Reserve.contract, ReserveFund.contract, Token.contract,
      Vault.contract, Blacklist.contract, FeeCollector.contract],
    ∀ f ∈ c.fns, f.2.kind = .pub → (c.id, f.1) ∈ listed := by decide +kernel

theorem table_checked : (table.all fun r => r.fns.all fun f =>
    changesOnly hbtc r.contract f r.cells (tokenFromCaller.contains (r.contract, f)) &&
    r.who.all (·.guards r.contract f (tokenFromCaller.contains (r.contract, f)))) = true := by decide +kernel

/-- **Property 8.** A call to any function in the table changes only what the table lists, however it ends. If it succeeds
and the table names a role, its caller has that role. -/
theorem access {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value)
    (s : State) (h : RolesOk s) :
    (contractCall hbtc d sender caller r.contract f args s).Keeps r.cells s ∧
      ∀ v s', contractCall hbtc d sender caller r.contract f args s = .ok (.ok v) s' →
        ∀ role, r.who = some role → role.holds s caller := by
  have := List.all_eq_true.1 (List.all_eq_true.1 table_checked r hr) f hf
  rw [Bool.and_eq_true] at this
  refine ⟨callN_changesOnly' this.1 .., fun v s' run role hw => Classical.byContradiction fun hn => ?_⟩
  have hg := this.2
  simp only [hw, Option.all_some, Role.guards, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  have fails : (contractCall hbtc d sender caller r.contract f args s).Fails := by
    rcases hg with hg | ⟨rfl, hg⟩
    · exact callN_guarded' hg d _ args s (Role.refuses h role caller hn)
    · exact callN_guarded' hg d _ args s (protocol_two_refuses h caller hn)
  rw [run] at fails
  rcases fails with e | ⟨_, e⟩ <;> cases e

check_axioms access
check_axioms complete

end Hermetica
