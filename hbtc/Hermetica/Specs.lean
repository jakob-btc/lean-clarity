import Hermetica.State

/-!
# Specifications of the shared checks

Each says what one contract function returns, so later proofs use these instead of running the
function again.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 8000

theorem hasRole_cases {m : MapStore} (h : RolesTyped m) (r p) :
    (m hq "roles" (roleKey r p) = none ∧ hasRole m r p = false) ∨
    (m hq "roles" (roleKey r p) = some (.tuple [("active", .bool (hasRole m r p))])) := by
  unfold hasRole
  rcases h (roleKey r p) with h | ⟨b, h⟩ <;> simp [h]

theorem assetActive_cases {m : MapStore} (h : AssetsTyped m) (p) :
    (m accounts "assets" (assetKey p) = none ∧ assetActive m p = false) ∨
    (∃ st slip feed base, m accounts "assets" (assetKey p) =
      some (.tuple [("active", .bool (assetActive m p)), ("is-stablecoin", .bool st), ("max-slippage", .uint slip),
        ("price-feed-id", .buff feed), ("token-base", .uint base)])) := by
  unfold assetActive
  rcases h (assetKey p) with h | ⟨a, st, slip, feed, base, h⟩ <;> simp [h]

/-- The outcome of a check that returns `(ok true)` or an error and changes nothing. -/
def checked (c : Prop) [Decidable c] (code : Nat) (s : State) : Out Value :=
  if c then .ok (.ok (.bool true)) s else .ok (.err (.uint code)) s

section
variable (d : Nat) (inter : Bool) (ctx : Ctx) (p q : Principal) (s : State)

theorem get_role (r : Nat) (hs : (callee inter ctx (.contract deployer "hq-v1")).self = .contract deployer "hq-v1") (h : RolesTyped s.map) :
    callN hbtc (d + 1) inter ctx (.contract deployer "hq-v1") "get-role" [.principal p, .buff [r]] s
      = .ok (.tuple [("active", .bool (hasRole s.map r p))]) s := by
  rcases hasRole_cases h r p with ⟨h1, h2⟩ | h1 <;> simp only [roleKey, clar_find] at h1 <;> clar_step [hs, h1]
  rw [h2]

local macro "role_check" r:num : tactic => `(tactic| (
  clar_step [get_role, *, checked]
  cases hasRole s.map $r p <;> clar_step))

theorem check_protocol (hs : (callee inter ctx (.contract deployer "hq-v1")).self = .contract deployer "hq-v1") (h : RolesTyped s.map) :
    callN hbtc (d + 3) inter ctx (.contract deployer "hq-v1") "check-is-protocol" [.principal p] s
      = checked (hasRole s.map 6 p = true) 101008 s := by role_check 6
theorem check_manager (hs : (callee inter ctx (.contract deployer "hq-v1")).self = .contract deployer "hq-v1") (h : RolesTyped s.map) :
    callN hbtc (d + 3) inter ctx (.contract deployer "hq-v1") "check-is-manager" [.principal p] s
      = checked (hasRole s.map 4 p = true) 101006 s := by role_check 4
theorem check_rewarder (hs : (callee inter ctx (.contract deployer "hq-v1")).self = .contract deployer "hq-v1") (h : RolesTyped s.map) :
    callN hbtc (d + 3) inter ctx (.contract deployer "hq-v1") "check-is-rewarder" [.principal p] s
      = checked (hasRole s.map 3 p = true) 101005 s := by role_check 3
theorem check_protocol_two (hs : (callee inter ctx (.contract deployer "hq-v1")).self = .contract deployer "hq-v1") (h : RolesTyped s.map) :
    callN hbtc (d + 4) inter ctx (.contract deployer "hq-v1") "check-is-protocol-two" [.principal p, .principal q] s
      = checked (hasRole s.map 6 p = true ∧ hasRole s.map 6 q = true) 101008 s := by
  clar_step [check_protocol, hs, h, checked]
  cases hp : hasRole s.map 6 p <;> cases hq : hasRole s.map 6 q <;> clar_step [check_protocol, hs, h, checked, *]
end

/-! Each spec again for the two ways a call is made: from another contract, and from inside the same one. -/
section
variable (d : Nat) (ctx : Ctx) (p q u v : Principal) (s : State)
@[clar_spec] theorem check_protocol_ext (h : Typed s) :
    callN hbtc (d + 3) true ctx (.contract deployer "hq-v1") "check-is-protocol" [.principal p] s = checked (hasRole s.map 6 p = true) 101008 s := check_protocol _ _ _ p s rfl h.roles
@[clar_spec] theorem check_manager_ext (h : Typed s) :
    callN hbtc (d + 3) true ctx (.contract deployer "hq-v1") "check-is-manager" [.principal p] s = checked (hasRole s.map 4 p = true) 101006 s := check_manager _ _ _ p s rfl h.roles
@[clar_spec] theorem check_rewarder_ext (h : Typed s) :
    callN hbtc (d + 3) true ctx (.contract deployer "hq-v1") "check-is-rewarder" [.principal p] s = checked (hasRole s.map 3 p = true) 101005 s := check_rewarder _ _ _ p s rfl h.roles
@[clar_spec] theorem check_protocol_two_ext (h : Typed s) :
    callN hbtc (d + 4) true ctx (.contract deployer "hq-v1") "check-is-protocol-two" [.principal p, .principal q] s = checked (hasRole s.map 6 p = true ∧ hasRole s.map 6 q = true) 101008 s := check_protocol_two _ _ _ p q s rfl h.roles
@[clar_spec] theorem get_role_int (r : Nat) (h : Typed s) :
    callN hbtc (d + 1) false ⟨u, v, .contract deployer "hq-v1"⟩ (.contract deployer "hq-v1") "get-role" [.principal p, .buff [r]] s
      = .ok (.tuple [("active", .bool (hasRole s.map r p))]) s := get_role _ _ _ _ _ _ rfl h.roles

section
variable (h : Typed s)
include h
local macro "var_reads" : command => do
  let us := ["total-assets", "pending-fees", "pending-rf", "mgmt-fee", "perf-fee", "exit-fee",
    "express-fee", "reserve-rate", "max-reward", "max-deviation", "max-slippage", "update-window", "last-log-ts",
    "deposit-cap", "min-deposit", "claim-id", "min-redeem", "cooldown", "express-cooldown", "express-limit", "express-window",
    "current-express-limit", "last-express-ts"]
  let bs := ["vault-enabled", "transfer-enabled", "reward-enabled", "deposit-enabled", "redeem-enabled", "request-redeem-enabled",
    "express-enabled", "express-limit-enabled"]
  let a ← us.toArray.mapM fun n => do
    let l := Lean.Syntax.mkStrLit n
    `(@[clar_spec] theorem $(Lean.mkIdent (.mkSimple s!"read {n}")) :
        s.var (.contract deployer "state-hbtc-v1") $l = some (.uint (num s $l)) := h.num (by decide))
  let b ← bs.toArray.mapM fun n => do
    let l := Lean.Syntax.mkStrLit n
    `(@[clar_spec] theorem $(Lean.mkIdent (.mkSimple s!"read {n}")) :
        s.var (.contract deployer "state-hbtc-v1") $l =
          some (.bool (flag s (.contract deployer "state-hbtc-v1") $l)) := h.flag (by decide))
  return ⟨Lean.mkNullNode (a ++ b)⟩
var_reads

@[clar_spec] theorem read_enabled : s.var (.contract deployer "hq-v1") "protocol-enabled" =
    some (.bool (flag s (.contract deployer "hq-v1") "protocol-enabled")) := h.protocol

@[clar_spec] theorem read_soft : s.var (.contract deployer "blacklist-v1") "soft-blacklist-enabled" =
    some (.bool (flag s (.contract deployer "blacklist-v1") "soft-blacklist-enabled")) := flag_of h.soft
@[clar_spec] theorem read_full : s.var (.contract deployer "blacklist-v1") "full-blacklist-enabled" =
    some (.bool (flag s (.contract deployer "blacklist-v1") "full-blacklist-enabled")) := flag_of h.full

@[clar_spec] theorem read_token_list : s.var (.contract deployer "token-hbtc") "blacklist-enabled" =
    some (.bool (flag s (.contract deployer "token-hbtc") "blacklist-enabled")) := flag_of h.tokenList

/-- The deposit check of the blacklist. -/
theorem check_not_soft :
    (callN hbtc (d + 5) true ctx blacklist "check-is-not-soft" [.principal p] s).Sat fun v s' =>
      s' = s ∧ (v = .ok (.bool true) ∨ ∃ e, v = .err e) := by
  have hb := h.listed (assetKey p)
  simp only [clar_find, assetKey] at *
  rcases hb with hb | ⟨f, b, hb⟩ <;> clar_run [h, hb] <;> simp_all

/-- Transfers of `p` are switched on. -/
def transfersOn (s : State) (p : Principal) : Prop :=
  flag s hq "protocol-enabled" = true ∧ flag s accounts "vault-enabled" = true ∧
    flag s accounts "transfer-enabled" = true ∧ assetActive s.map p = true

theorem check_transfer :
    (callN hbtc (d + 5) true ctx accounts "check-transfer-auth" [.principal p] s).Sat fun v s' =>
      s' = s ∧ (v = .ok (.bool true) ∧ transfersOn s p ∨ ∃ e, v = .err e) := by
  simp only [clar_find, transfersOn]
  rcases assetActive_cases h.assets p with ⟨h5, h6⟩ | ⟨a, b, c, e, h5⟩ <;> simp only [assetKey, clar_find] at h5 <;>
    clar_run [h, h5] <;> simp_all
end
end
end Hermetica
