import Hermetica.Contracts

/-!
# What a well-formed hBTC state is, and how to read it

`Typed` is the only assumption the theorems make about storage: each variable and map entry holds a
value of its declared type. It holds once the contracts are deployed, and no call can change it (`Typed.call`). No theorem
assumes anything about the amounts.
-/
namespace Hermetica
open Clarity

/-- Hermetica's deployer address. A notation, so the simplifier only ever sees the number. -/
notation "deployer" => (32804416217768629598122038962341473297959700536768 : Nat)
abbrev accounts := Accounts.contract.id
abbrev hq := Hq.contract.id
abbrev reserve := Reserve.contract.id
abbrev reserveFund := ReserveFund.contract.id
abbrev controller := Controller.contract.id
abbrev token := Token.contract.id
abbrev sbtc := Sbtc.contract.id
abbrev vault := Vault.contract.id
abbrev blacklist := Blacklist.contract.id
abbrev feeCollector : Principal := .contract deployer "fee-collector-hbtc-v1"

attribute [clar_find] accounts hq reserve reserveFund controller token sbtc vault blacklist feeCollector

/-- A numeric variable of the accounting contract, or 0 if missing (`Typed` rules that out). -/
def num (s : State) (n : String) : Nat :=
  match s.var accounts n with
  | some (.uint x) => x
  | _ => 0

/-- An on/off variable, or off if missing (`Typed` rules that out). -/
def flag (s : State) (c : Principal) (n : String) : Bool :=
  match s.var c n with
  | some (.bool b) => b
  | _ => false

abbrev totalAssets (s : State) : Nat := num s "total-assets"
abbrev pendingFees (s : State) : Nat := num s "pending-fees"
abbrev pendingRf (s : State) : Nat := num s "pending-rf"
/-- Net assets as an integer, so that a shortfall would show as a negative number. -/
def netAssets (s : State) : Int := totalAssets s - pendingFees s - pendingRf s
/-- sBTC an owner can spend. -/
abbrev spendable (s : State) (p : Principal) : Nat := s.ft sbtc "sbtc-token" p
/-- What sBTC's `get-balance` reports: spendable and locked together. -/
abbrev sbtcBalance (s : State) (p : Principal) : Nat := s.ft sbtc "sbtc-token" p + s.ft sbtc "sbtc-token-locked" p
abbrev shares (s : State) : Nat := s.supply token "hBTC"

/-- Every variable of every contract is unchanged, except these numbers of the accounting contract. -/
def OnlyChanged (names : List String) (s s' : State) : Prop :=
  ∀ c n, ¬(c = accounts ∧ n ∈ names) → s'.var c n = s.var c n

abbrev MapStore := Principal → String → Value → Option Value

def roleKey (role : Nat) (p : Principal) : Value := .tuple [("address", .principal p), ("type", .buff [role])]
def assetKey (p : Principal) : Value := .tuple [("address", .principal p)]

def hasRole (m : MapStore) (role : Nat) (p : Principal) : Bool :=
  match m hq "roles" (roleKey role p) with
  | some (.tuple [(_, .bool b)]) => b
  | _ => false

def assetActive (m : MapStore) (p : Principal) : Bool :=
  match m accounts "assets" (assetKey p) with
  | some (.tuple ((_, .bool b) :: _)) => b
  | _ => false

def RolesTyped (m : MapStore) : Prop :=
  ∀ k, m hq "roles" k = none ∨ ∃ b, m hq "roles" k = some (.tuple [("active", .bool b)])

def AssetsTyped (m : MapStore) : Prop :=
  ∀ k, m accounts "assets" k = none ∨ ∃ a st slip feed base, m accounts "assets" k =
    some (.tuple [("active", .bool a), ("is-stablecoin", .bool st), ("max-slippage", .uint slip),
      ("price-feed-id", .buff feed), ("token-base", .uint base)])

def uintVars : List String := ["total-assets", "pending-fees", "pending-rf", "mgmt-fee", "perf-fee", "exit-fee",
  "express-fee", "reserve-rate", "max-reward", "max-deviation", "max-slippage", "update-window", "last-log-ts",
  "deposit-cap", "min-deposit", "claim-id", "min-redeem", "cooldown", "express-cooldown", "express-limit", "express-window",
  "current-express-limit", "last-express-ts"]
def boolVars : List String := ["vault-enabled", "transfer-enabled", "reward-enabled", "deposit-enabled", "redeem-enabled",
  "request-redeem-enabled", "express-enabled", "express-limit-enabled"]

/-- A withdrawal claim, as the vault records it. Price, assets and fee are set when it is funded. -/
structure Claim where
  user : Principal
  shares : Nat
  price : Option Nat
  assets : Option Nat
  fee : Option Nat
  feeBps : Nat
  readyAt : Nat
  express : Bool

def optUint : Option Nat → Value
  | none => .none
  | some x => .some (.uint x)
def Claim.value (c : Claim) : Value := .tuple [("assets", optUint c.assets), ("fee", optUint c.fee),
  ("fee-bps", .uint c.feeBps), ("is-express", .bool c.express), ("share-price", optUint c.price),
  ("shares", .uint c.shares), ("ts", .uint c.readyAt), ("user", .principal c.user)]
def claimKey (id : Nat) : Value := .tuple [("claim-id", .uint id)]

def ClaimsTyped (m : MapStore) : Prop :=
  ∀ k, m vault "claims" k = none ∨ ∃ c : Claim, m vault "claims" k = some c.value

/-- On the soft blacklist, which stops deposits. -/
def softListed (m : MapStore) (p : Principal) : Bool :=
  match m blacklist "blacklist" (assetKey p) with
  | some (.tuple [_, (_, .bool b)]) => b
  | _ => false
def fullListed (m : MapStore) (p : Principal) : Bool :=
  match m blacklist "blacklist" (assetKey p) with
  | some (.tuple [(_, .bool b), _]) => b
  | _ => false
def BlacklistTyped (m : MapStore) : Prop :=
  ∀ k, m blacklist "blacklist" k = none ∨
    ∃ f b, m blacklist "blacklist" k = some (.tuple [("full", .bool f), ("soft", .bool b)])

/-- sBTC's count of withdrawals is a number. -/
def Counts (s : State) : Prop := ∃ n, s.var SbtcRegistry.contract.id "last-withdrawal-request-id" = some (.uint n)

/-- Storage holds values of the types that the contracts declare. -/
def Typed (s : State) : Prop := hbtc.Typed s

theorem uint_type : ∀ n ∈ uintVars, hbtc.varType accounts n = some .uint := by decide +kernel
theorem bool_type : ∀ n ∈ boolVars, hbtc.varType accounts n = some .bool := by decide +kernel
/-- These contracts declare no NFTs. -/
theorem no_nfts (p : Principal) (n : String) : hbtc.nftType p n = none := by
  cases h : hbtc.contract p with
  | none => simp [World.nftType, h]
  | some c =>
    have := List.all_eq_true.1 (show (hbtc.all fun c => c.decls.nfts.isEmpty) = true by decide +kernel) c (World.contract_some h).1
    simp [World.nftType, h, List.isEmpty_iff.1 this, lookup]
abbrev claimType : Shape := .field "assets" (.opt .uint) (.field "fee" (.opt .uint) (.field "fee-bps" .uint (.field "is-express" .bool
  (.field "share-price" (.opt .uint) (.field "shares" .uint (.field "ts" .uint (.field "user" .principal .nil)))))))
theorem claim_type : hbtc.mapType vault "claims" = some (.field "claim-id" .uint .nil, claimType) := by decide +kernel

namespace Typed
variable {s s' : State} (h : Typed s)
include h

/-! What this says of each variable and map that the proofs read. -/

theorem uint {c : Principal} {n : String} (t : hbtc.varType c n = some .uint) : ∃ x, s.var c n = some (.uint x) := by
  obtain ⟨v, hv, ht⟩ := World.Typed.var h c n t
  obtain ⟨x, rfl⟩ := Shape.holds_uint.1 ht; exact ⟨x, hv⟩
theorem bool {c : Principal} {n : String} (t : hbtc.varType c n = some .bool) : ∃ b, s.var c n = some (.bool b) := by
  obtain ⟨v, hv, ht⟩ := World.Typed.var h c n t
  obtain ⟨x, rfl⟩ := Shape.holds_bool.1 ht; exact ⟨x, hv⟩

theorem uints : ∀ n ∈ uintVars, ∃ x, s.var accounts n = some (.uint x) := fun n hn => h.uint (uint_type n hn)
theorem bools : ∀ n ∈ boolVars, ∃ b, s.var accounts n = some (.bool b) := fun n hn => h.bool (bool_type n hn)
theorem enabled : ∃ b, s.var hq "protocol-enabled" = some (.bool b) := h.bool (by decide +kernel)
theorem soft : ∃ b, s.var blacklist "soft-blacklist-enabled" = some (.bool b) := h.bool (by decide +kernel)
theorem full : ∃ b, s.var blacklist "full-blacklist-enabled" = some (.bool b) := h.bool (by decide +kernel)
theorem tokenList : ∃ b, s.var token "blacklist-enabled" = some (.bool b) := h.bool (by decide +kernel)
theorem counts : Counts s := h.uint (by decide +kernel)

set_option hygiene false in
/-- An entry of a map with this type is as `simp` finds it. -/
local macro "entry " c:term:max n:str : tactic => `(tactic| (
  intro k
  refine (World.Typed.toFits h |>.map $c $n rfl k).imp_right fun ⟨v, hv, ht⟩ => ?_
  simp only [clar_typed] at ht))

theorem roles : RolesTyped s.map := by
  entry hq "roles"; obtain ⟨_, _, rfl, ⟨b, rfl⟩, h⟩ := ht; cases h; exact ⟨b, hv⟩
theorem blacklisters : ∀ k, s.map blacklist "blacklister" k = none ∨
    ∃ b, s.map blacklist "blacklister" k = some (.tuple [("active", .bool b)]) := by
  entry blacklist "blacklister"; obtain ⟨_, _, rfl, ⟨b, rfl⟩, h⟩ := ht; cases h; exact ⟨b, hv⟩
theorem cooldowns : ∀ k, s.map accounts "custom-cooldown" k = none ∨
    ∃ x, s.map accounts "custom-cooldown" k = some (.tuple [("cooldown", .uint x)]) := by
  entry accounts "custom-cooldown"; obtain ⟨_, _, rfl, ⟨b, rfl⟩, h⟩ := ht; cases h; exact ⟨b, hv⟩
theorem exitFees : ∀ k, s.map accounts "custom-exit-fee" k = none ∨
    ∃ x, s.map accounts "custom-exit-fee" k = some (.tuple [("exit-fee", .uint x)]) := by
  entry accounts "custom-exit-fee"; obtain ⟨_, _, rfl, ⟨b, rfl⟩, h⟩ := ht; cases h; exact ⟨b, hv⟩
theorem listed : BlacklistTyped s.map := by
  entry blacklist "blacklist"; obtain ⟨_, _, rfl, ⟨f, rfl⟩, _, _, h, ⟨b, rfl⟩, h'⟩ := ht
  cases h; cases h'; exact ⟨f, b, hv⟩
theorem assets : AssetsTyped s.map := by
  entry accounts "assets"
  obtain ⟨_, _, rfl, ⟨a, rfl⟩, _, _, h1, ⟨st, rfl⟩, _, _, h2, ⟨slip, rfl⟩, _, _, h3, ⟨feed, rfl, -⟩, _, _, h4, ⟨base, rfl⟩, h5⟩ := ht
  cases h1; cases h2; cases h3; cases h4; cases h5; exact ⟨a, st, slip, feed, base, hv⟩
theorem claims : ClaimsTyped s.map := by
  intro k
  refine (World.Typed.toFits h |>.map vault "claims" claim_type k).imp_right fun ⟨v, hv, ht⟩ => ?_
  have num {x : Value} (h : x = .none ∨ ∃ y, x = .some y ∧ ∃ n, y = .uint n) : ∃ o, x = optUint o := by
    
    rcases h with rfl | ⟨_, rfl, n, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some n, rfl⟩
  simp only [clar_typed] at ht
  obtain ⟨_, _, rfl, a, _, _, h1, f, _, _, h2, ⟨bps, rfl⟩, _, _, h3, ⟨ex, rfl⟩, _, _, h4, p, _, _, h5, ⟨sh, rfl⟩, _, _, h6, ⟨ts, rfl⟩,
    _, _, h7, ⟨u, rfl⟩, h8⟩ := ht
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8
  obtain ⟨a', rfl⟩ := num a; obtain ⟨f', rfl⟩ := num f; obtain ⟨p', rfl⟩ := num p
  exact ⟨⟨u, sh, p', a', f', bps, ts, ex⟩, hv⟩

/-! And what keeps it, within a function. That a whole call does is `World.Typed.call`. -/

theorem call (d : Nat) (ctx : Ctx) (p : Principal) (f : String) (args : List Value) : (callN hbtc d true ctx p f args s).Leaves Typed :=
  World.Typed.call hbtc.declared h d ctx p f args
theorem congr (hv : s'.var = s.var) (hm : s'.map = s.map) : Typed s' :=
  ⟨⟨by rw [hv]; exact h.vars, by rw [hm]; exact h.maps, fun p n t i o ht _ => by rw [no_nfts] at ht; cases ht⟩, by rw [hv]; exact World.Typed.set h⟩
theorem set (n : String) (x : Nat) (hn : n ∈ uintVars) : Typed (s.setVar accounts n (.uint x)) :=
  World.Typed.setVar h fun t ht => by rw [uint_type n hn] at ht; cases ht; rfl
theorem setBool {c : Principal} {n : String} (b : Bool) (hn : hbtc.varType c n = some .bool) : Typed (s.setVar c n (.bool b)) :=
  World.Typed.setVar h fun t ht => by rw [hn] at ht; cases ht; rfl
theorem setClaim (id : Nat) (c : Claim) : Typed (s.setMap vault "claims" (claimKey id) (some c.value)) :=
  World.Typed.setMap h fun t u v ht hv => by
    rw [claim_type] at ht; cases ht; cases hv
    obtain ⟨u, sh, p, a, f, bps, ts, ex⟩ := c
    cases p <;> cases a <;> cases f <;> exact ⟨rfl, rfl⟩
theorem dropClaim (k : Value) : Typed (s.setMap vault "claims" k none) := World.Typed.setMap h fun _ _ _ _ hv => by cases hv
end Typed

/-- The contracts as deployed, with nothing in storage before. -/
def deployed : State := match hbtc.deployAll 64 hbtc Parse.emptyState with
  | .ok _ s => s
  | _ => Parse.emptyState

theorem deployed_typed : Typed deployed := by
  unfold deployed; split
  · exact World.typed_deployed hbtc.declared World.Fits.empty ‹_›
  · rename_i h
    have ok : (match hbtc.deployAll 64 hbtc Parse.emptyState with | .ok .. => true | _ => false) = true := by decide +kernel
    split at ok
    · exact absurd ‹_› (h _ _)
    · cases ok

/-- Nobody has a claim yet. Both sides are the same once computed, and the kernel alone checks that: it is much faster at running a
deployment. -/
theorem deployed_claims (k : Value) : deployed.map vault "claims" k = none := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun g => do
    let some (_, _, b) := (← g.getType).eq? | Lean.throwError "not an equation"
    g.assign (← Lean.Meta.mkEqRefl b)
    return []

/-- And nobody has an exit fee of their own. -/
theorem deployed_exit_fees (k : Value) : deployed.map accounts "custom-exit-fee" k = none := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun g => do
    let some (_, _, b) := (← g.getType).eq? | Lean.throwError "not an equation"
    g.assign (← Lean.Meta.mkEqRefl b)
    return []

/-- A numeric variable reads as its number. -/
theorem Typed.num {s : State} (h : Typed s) {n : String} (hn : n ∈ uintVars) :
    s.var accounts n = some (.uint (num s n)) := by
  obtain ⟨x, hx⟩ := h.uints n hn
  simp [Hermetica.num, hx]

theorem flag_of {s : State} {c : Principal} {n : String} (h : ∃ b, s.var c n = some (.bool b)) :
    s.var c n = some (.bool (flag s c n)) := by
  obtain ⟨x, hx⟩ := h
  simp [flag, hx]

theorem Typed.flag {s : State} (h : Typed s) {n : String} (hn : n ∈ boolVars) :
    s.var accounts n = some (.bool (flag s accounts n)) := flag_of (h.bools n hn)

theorem Typed.protocol {s : State} (h : Typed s) :
    s.var hq "protocol-enabled" = some (.bool (Hermetica.flag s hq "protocol-enabled")) := flag_of h.enabled

section
variable (s : State) (n n' : String) (x : Nat) (v : Value)

@[clar_spec] theorem num_set : num (s.setVar (.contract deployer "state-hbtc-v1") n (.uint x)) n' =
    if n' = n then x else num s n' := by
  unfold num; by_cases e : n' = n <;> simp [State.setVar, e, accounts, Accounts.id_eq]
@[clar_spec] theorem num_log : num (s.log v) n = num s n := rfl
@[clar_spec] theorem typed_log : Typed (s.log v) = Typed s :=
  propext ⟨fun h => h.congr rfl rfl, fun h => h.congr rfl rfl⟩
theorem Typed.log {s : State} (h : Typed s) : Typed (s.log v) := h.congr rfl rfl
end

end Hermetica
