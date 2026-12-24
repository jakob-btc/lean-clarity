import Hermetica.Access

/-!
# What the vault's user functions do

Specifications of token transfers, and of requesting, cancelling and paying out a claim.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

def vaultUints : List String := ["claim-id", "min-redeem", "cooldown", "express-cooldown", "express-limit", "express-window",
  "current-express-limit", "last-express-ts"]
def vaultBools : List String := ["redeem-enabled", "request-redeem-enabled", "express-enabled", "express-limit-enabled"]

/-- `Typed`, and the same for the further variables and maps that claims use. -/
structure VaultTyped (s : State) : Prop where
  base : Typed s
  uints : ∀ n ∈ vaultUints, ∃ x, s.var accounts n = some (.uint x)
  bools : ∀ n ∈ vaultBools, ∃ b, s.var accounts n = some (.bool b)
  tokenList : ∃ b, s.var token "blacklist-enabled" = some (.bool b)
  cooldowns : ∀ k, s.map accounts "custom-cooldown" k = none ∨ ∃ x, s.map accounts "custom-cooldown" k = some (.tuple [("cooldown", .uint x)])
  exitFees : ∀ k, s.map accounts "custom-exit-fee" k = none ∨ ∃ x, s.map accounts "custom-exit-fee" k = some (.tuple [("exit-fee", .uint x)])

/-- Writing a number to one of these variables keeps the state well-formed. -/
theorem VaultTyped.set {s : State} (h : VaultTyped s) (n : String) (x : Nat) (hn : n ∉ boolVars ∧ n ∉ vaultBools) :
    VaultTyped (s.setVar accounts n (.uint x)) := by
  refine ⟨h.base.set n x hn.1, fun m hm => ?_, fun m hm => ?_, ?_, h.cooldowns, h.exitFees⟩
  · by_cases e : m = n
    · exact ⟨x, by simp [State.setVar, e]⟩
    · simpa [State.setVar, e] using h.uints m hm
  · have e : m ≠ n := fun e => hn.2 (e ▸ hm)
    simpa [State.setVar, e] using h.bools m hm
  · have e : token ≠ accounts := by decide
    simpa [State.setVar, e] using h.tokenList

theorem VaultTyped.setClaim {s : State} (h : VaultTyped s) (k : Value) (c : Claim) :
    VaultTyped (s.setMap vault "claims" k (some c.value)) := by
  have e : accounts ≠ vault := by decide
  exact ⟨h.base.setClaim k c, h.uints, h.bools, h.tokenList, by simpa [State.setMap, e] using h.cooldowns,
    by simpa [State.setMap, e] using h.exitFees⟩

/-- So does deleting a claim. -/
theorem VaultTyped.dropClaim {s : State} (h : VaultTyped s) (k : Value) : VaultTyped (s.setMap vault "claims" k none) := by
  have e1 : hq ≠ vault := by decide
  have e2 : accounts ≠ vault := by decide
  have e3 : blacklist ≠ vault := by decide
  refine ⟨⟨h.base.uints, h.base.bools, h.base.enabled, by simpa [State.setMap, e1, RolesTyped] using h.base.roles,
    by simpa [State.setMap, e2, AssetsTyped] using h.base.assets, fun k' => ?_, h.base.soft, h.base.full,
    by simpa [State.setMap, e3, BlacklistTyped] using h.base.listed⟩, h.uints, h.bools, h.tokenList,
    by simpa [State.setMap, e2] using h.cooldowns, by simpa [State.setMap, e2] using h.exitFees⟩
  by_cases e : k' = k
  · exact .inl (by simp [State.setMap, e])
  · simpa [State.setMap, e] using h.base.claims k'

theorem VaultTyped.congr {s s' : State} (h : VaultTyped s) (hv : s'.var = s.var) (hm : s'.map = s.map) : VaultTyped s' :=
  ⟨h.base.congr hv hm, hv ▸ h.uints, hv ▸ h.bools, hv ▸ h.tokenList, hm ▸ h.cooldowns, hm ▸ h.exitFees⟩

theorem VaultTyped.log {s : State} (h : VaultTyped s) (v : Value) : VaultTyped (s.log v) := h.congr rfl rfl

section
variable (s : State) (h : VaultTyped s)
include h
local macro "vault_reads" : command => do
  let us := ["claim-id", "min-redeem", "cooldown", "express-cooldown", "express-limit", "express-window",
    "current-express-limit", "last-express-ts"]
  let bs := ["redeem-enabled", "request-redeem-enabled", "express-enabled", "express-limit-enabled"]
  let a ← us.toArray.mapM fun n => do
    let l := Lean.Syntax.mkStrLit n
    `(@[clar_spec] theorem $(Lean.mkIdent (.mkSimple s!"read {n}")) :
        s.var (.contract deployer "state-hbtc-v1") $l = some (.uint (num s $l)) := by
          obtain ⟨x, hx⟩ := h.uints $l (by decide)
          simp only [clar_find] at hx
          simp [num, clar_find, hx])
  let b ← bs.toArray.mapM fun n => do
    let l := Lean.Syntax.mkStrLit n
    `(@[clar_spec] theorem $(Lean.mkIdent (.mkSimple s!"read {n}")) :
        s.var (.contract deployer "state-hbtc-v1") $l =
          some (.bool (flag s (.contract deployer "state-hbtc-v1") $l)) := flag_of (h.bools $l (by decide)))
  return ⟨Lean.mkNullNode (a ++ b)⟩
vault_reads
@[clar_spec] theorem read_token_list : s.var (.contract deployer "token-hbtc") "blacklist-enabled" =
    some (.bool (flag s (.contract deployer "token-hbtc") "blacklist-enabled")) := flag_of h.tokenList
end

/-- `a` of a token moved from `p` to `q`, and nothing else changed. -/
structure TokenMoved (c : Principal) (t : String) (s : State) (p q : Principal) (a : Nat) (s' : State) : Prop where
  positive : a ≠ 0
  distinct : p ≠ q
  enough : a ≤ s.ft c t p
  var : s'.var = s.var
  map : s'.map = s.map
  supply : s'.supply = s.supply
  time : s'.time = s.time
  ft : ∀ c' t' r, s'.ft c' t' r = if c' = c ∧ t' = t ∧ r = q then s.ft c t q + a
    else if c' = c ∧ t' = t ∧ r = p then s.ft c t p - a else s.ft c' t' r

/-- The transfer check of the blacklist. -/
theorem check_not_full (d : Nat) (ctx : Ctx) (p q : Principal) (s : State) (h : Typed s) :
    (callN hbtc (d + 3) true ctx blacklist "check-is-not-full-two" [.principal p, .principal q] s).Sat fun v s' =>
      s' = s ∧ (v = .ok (.bool true) ∨ ∃ e, v = .err e) := by
  have h1 := h.listed (assetKey p)
  have h2 := h.listed (assetKey q)
  simp only [clar_find, assetKey] at *
  rcases h1 with h1 | ⟨f1, b1, h1⟩ <;> rcases h2 with h2 | ⟨f2, b2, h2⟩ <;> clar_run [h, h1, h2] <;> simp_all

clar_stop "blacklist-v1.check-is-not-full-two"

theorem TokenMoved.of {c : Principal} {t : String} {s s' : State} {p q : Principal} {a : Nat} (h0 : a ≠ 0) (h1 : p ≠ q)
    (h2 : a ≤ s.ft c t p) (h3 : s'.var = s.var) (h4 : s'.map = s.map) (h5 : s'.supply = s.supply) (h6 : s'.time = s.time)
    (h7 : s'.ft = ((s.setFt c t p (s.ft c t p - a)).setFt c t q (s.ft c t q + a)).ft) : TokenMoved c t s p q a s' := by
  refine ⟨h0, h1, h2, h3, h4, h5, h6, fun c' t' r => ?_⟩
  rw [h7]; simp only [State.setFt]

/-- What is left once a transfer has happened. -/
macro "token_moved" : tactic => `(tactic| (
  subst_vars
  refine .inl ⟨rfl, by first | exact .inl rfl | exact .inr rfl | assumption | exact .inl (by assumption) | exact .inr (by assumption), ?_⟩
  exact .of (by assumption) (by assumption) (by first | assumption | exact Nat.le_of_not_lt (by assumption)) rfl rfl rfl rfl rfl))

theorem hbtc_transfer (d : Nat) (ctx : Ctx) (a : Nat) (p q : Principal) (memo : Option Value) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 6) true ctx token "transfer" [.uint a, .principal p, .principal q, memo.elim .none .some] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ (p = ctx.sender ∨ p = ctx.self) ∧ TokenMoved token "hBTC" s p q a s') ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  cases memo <;> simp only [Option.elim] <;> clar_run [h] <;> first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | token_moved
    | (generalize hx : callN hbtc _ _ _ _ "check-is-not-full-two" _ _ = x
       rcases Out.Sat.use hx (check_not_full _ _ _ _ _ h.base) with ⟨v, s1, rfl, rfl, rfl | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx <;>
         clar_run [h] <;> first | exact .inr ⟨⟨_, rfl⟩, rfl⟩ | token_moved)

theorem sbtc_transfer (d : Nat) (ctx : Ctx) (a : Nat) (p q : Principal) (memo : Option Value) (s : State) :
    (callN hbtc (d + 1) true ctx sbtc "transfer" [.uint a, .principal p, .principal q, memo.elim .none .some] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ (p = ctx.sender ∨ p = ctx.self) ∧ TokenMoved sbtc "sbtc-token" s p q a s') ∨
        ((∃ e, v = .err e) ∧ s' = s) ∧ (a = 0 ∨ p = q ∨ s.ft sbtc "sbtc-token" p < a ∨ ¬(p = ctx.sender ∨ p = ctx.self)) := by
  simp only [clar_find]
  cases memo <;> simp only [Option.elim] <;> clar_run <;> first
    | token_moved
    | (refine .inr ⟨⟨⟨_, rfl⟩, rfl⟩, ?_⟩
       first
       | exact .inl (by assumption)
       | exact .inr (.inl (by assumption))
       | exact .inr (.inr (.inl (by first | assumption | omega)))
       | exact .inr (.inr (.inr (by simp_all only [not_or, eq_comm, not_false_eq_true, and_self]))))

/-! ## Requesting -/

/-- What `get-redeem-state` returns. -/
theorem redeem_state (d : Nat) (ctx : Ctx) (p : Principal) (x : Bool) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 6) true ctx accounts "get-redeem-state" [.principal p, .bool x] s).Sat fun v s' =>
      s' = s ∧ ∃ fee cool on on', v = .tuple [("cooldown", .uint cool), ("exit-fee", .uint fee), ("min-redeem", .uint (num s "min-redeem")),
        ("redeem-enabled", .bool on), ("request-redeem-enabled", .bool on'), ("share-price", .uint (price s))] := by
  have h1 := h.cooldowns (assetKey p)
  have h2 := h.exitFees (assetKey p)
  have hb := h.base
  simp only [clar_find, assetKey] at *
  clar_step [h, hb]
  generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
  rcases Out.Sat.use hx (share_price _ _ _ _ hb) with ⟨v, s1, rfl, rfl, rfl, -⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  · rcases h1 with h1 | ⟨c, h1⟩ <;> rcases h2 with h2 | ⟨e, h2⟩ <;> clar_run [h, hb, h1, h2] <;>
      exact ⟨rfl, _, _, _, _, rfl⟩
  · clar_step

/-- What a request may change besides its claim: the express allowance. -/
def ExpressUsed (s s' : State) : Prop :=
  (∀ c n, ¬(c = accounts ∧ (n = "last-express-ts" ∨ n = "current-express-limit")) → s'.var c n = s.var c n) ∧
    s'.map = s.map ∧ s'.ft = s.ft ∧ s'.supply = s.supply ∧ s'.time = s.time

/-- `check-request-redeem-auth`: it uses up the express allowance only for a caller with the protocol role. -/
theorem request_auth (d : Nat) (ctx : Ctx) (n : Nat) (x : Bool) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 8) true ctx accounts "check-request-redeem-auth" [.uint n, .bool x] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ VaultTyped s' ∧ ExpressUsed s s' ∧
        (hasRole s.map 6 ctx.self = false → s'.var = s.var)) ∨ (∃ e, v = .err e) ∧ s' = s := by
  have hb := h.base
  simp only [clar_find] at *
  cases x <;> clar_run [h, hb]
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, h, ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    | (refine .inl ⟨rfl, ?_, ⟨fun c n hn => ?_, rfl, rfl, rfl, rfl⟩, fun hr => absurd hr (by simp_all)⟩
       · first
         | exact ((h.log _).set _ _ (by decide)).set _ _ (by decide)
         | exact (h.log _).set _ _ (by decide)
       · simp only [clar_find] at hn
         simp only [State.setVar, State.log]
         (repeat' split) <;> simp_all)

end Hermetica
