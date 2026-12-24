import Hermetica.Contracts

/-!
# What a well-formed hBTC state is, and how to read it

`Typed` is the only assumption the theorems make about storage: each variable and map entry holds a
value of its declared type. Clarity's type checker guarantees this on chain. No theorem assumes
anything about the amounts.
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
  "deposit-cap", "min-deposit"]
def boolVars : List String := ["vault-enabled", "transfer-enabled", "reward-enabled", "deposit-enabled"]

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

structure Typed (s : State) : Prop where
  uints : ∀ n ∈ uintVars, ∃ x, s.var accounts n = some (.uint x)
  bools : ∀ n ∈ boolVars, ∃ b, s.var accounts n = some (.bool b)
  enabled : ∃ b, s.var hq "protocol-enabled" = some (.bool b)
  roles : RolesTyped s.map
  assets : AssetsTyped s.map
  claims : ClaimsTyped s.map
  soft : ∃ b, s.var blacklist "soft-blacklist-enabled" = some (.bool b)
  full : ∃ b, s.var blacklist "full-blacklist-enabled" = some (.bool b)
  listed : BlacklistTyped s.map

theorem Typed.congr {s s' : State} (h : Typed s) (hv : s'.var = s.var) (hm : s'.map = s.map) : Typed s' :=
  ⟨hv ▸ h.uints, hv ▸ h.bools, hv ▸ h.enabled, hm ▸ h.roles, hm ▸ h.assets, hm ▸ h.claims, hv ▸ h.soft, hv ▸ h.full, hm ▸ h.listed⟩

/-- Writing a number to an accounting variable keeps the state well-formed. -/
theorem Typed.set {s : State} (h : Typed s) (n : String) (x : Nat) (hn : n ∉ boolVars) :
    Typed (s.setVar accounts n (.uint x)) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, ?_, h.roles, h.assets, h.claims, ?_, ?_, h.listed⟩
  · by_cases e : m = n
    · exact ⟨x, by simp [State.setVar, e]⟩
    · simpa [State.setVar, e] using h.uints m hm
  · have e : m ≠ n := fun e => hn (e ▸ hm)
    simpa [State.setVar, e] using h.bools m hm
  · have e : hq ≠ accounts := by decide
    simpa [State.setVar, e] using h.enabled
  · have e : blacklist ≠ accounts := by decide
    simpa [State.setVar, e] using h.soft
  · have e : blacklist ≠ accounts := by decide
    simpa [State.setVar, e] using h.full

/-- So does recording a claim. -/
theorem Typed.setClaim {s : State} (h : Typed s) (k : Value) (c : Claim) :
    Typed (s.setMap vault "claims" k (some c.value)) := by
  have e1 : hq ≠ vault := by decide
  have e2 : accounts ≠ vault := by decide
  have e3 : blacklist ≠ vault := by decide
  refine ⟨h.uints, h.bools, h.enabled, fun k' => ?_, fun k' => ?_, fun k' => ?_, h.soft, h.full, fun k' => ?_⟩
  · simpa [State.setMap, e1] using h.roles k'
  · simpa [State.setMap, e2] using h.assets k'
  · by_cases e : k' = k
    · exact .inr ⟨c, by simp [State.setMap, e]⟩
    · simpa [State.setMap, e] using h.claims k'
  · simpa [State.setMap, e3] using h.listed k'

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
