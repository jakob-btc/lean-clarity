import Hermetica.Access

/-!
# What the vault's user functions do

Specifications of token transfers, and of requesting, cancelling and paying out a claim.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The transfer check of the blacklist. -/
theorem check_not_full (d : Nat) (ctx : Ctx) (p q : Principal) (s : State) (h : Typed s) :
    (callN hbtc (d + 3) true ctx blacklist "check-is-not-full-two" [.principal p, .principal q] s).Sat fun v s' =>
      s' = s ∧ (v = .ok (.bool true) ∨ ∃ e, v = .err (.uint e)) := by
  have h1 := h.listed (assetKey p)
  have h2 := h.listed (assetKey q)
  simp only [clar_find, assetKey] at *
  rcases h1 with h1 | ⟨f1, b1, h1⟩ <;> rcases h2 with h2 | ⟨f2, b2, h2⟩ <;> clar_run [h, h1, h2] <;> simp_all

clar_stop "blacklist-v1.check-is-not-full-two"

/-- What is left once a transfer has happened. -/
macro "token_moved" : tactic => `(tactic| (
  subst_vars
  refine .inl ⟨rfl, by first | exact .inl rfl | exact .inr rfl | assumption | exact .inl (by assumption) | exact .inr (by assumption), ?_⟩
  -- it prints the memo, if there is one, and hBTC then prints what it did
  first
    | exact TokenMoved.of (by assumption) (by assumption) (by first | assumption | exact Nat.le_of_not_lt (by assumption))
    | exact (TokenMoved.of (by assumption) (by assumption) (by first | assumption | exact Nat.le_of_not_lt (by assumption))).log _
    | exact ((TokenMoved.of (by assumption) (by assumption) (by first | assumption | exact Nat.le_of_not_lt (by assumption))).log _).log _))

theorem hbtc_transfer (d : Nat) (ctx : Ctx) (a : Nat) (p q : Principal) (memo : Option Value) (s : State) (h : Typed s) :
    (callN hbtc (d + 6) true ctx token "transfer" [.uint a, .principal p, .principal q, memo.elim .none .some] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ (p = ctx.sender ∨ p = ctx.self) ∧ TokenMoved token "hBTC" s p q a s') ∨ (∃ e, v = .err (.uint e)) ∧ s' = s := by
  simp only [clar_find]
  cases memo <;> simp only [Option.elim] <;> clar_run [h] <;> first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | token_moved
    | (generalize hx : callN hbtc _ _ _ _ "check-is-not-full-two" _ _ = x
       rcases Out.Sat.use hx (check_not_full _ _ _ _ _ h) with ⟨v, s1, rfl, rfl, rfl | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx <;>
         clar_run [h] <;> first | exact .inr ⟨⟨_, rfl⟩, rfl⟩ | token_moved)

theorem sbtc_transfer (d : Nat) (ctx : Ctx) (a : Nat) (p q : Principal) (memo : Option Value) (s : State) :
    (callN hbtc (d + 1) true ctx sbtc "transfer" [.uint a, .principal p, .principal q, memo.elim .none .some] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ (p = ctx.sender ∨ p = ctx.self) ∧ TokenMoved sbtc "sbtc-token" s p q a s') ∨
        ((∃ e, v = .err (.uint e)) ∧ s' = s) ∧ (a = 0 ∨ p = q ∨ s.ft sbtc "sbtc-token" p < a ∨ ¬(p = ctx.sender ∨ p = ctx.self)) := by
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

/-- The fee for leaving that `user` pays, in basis points: the express fee, the user's own fee if one is set, or the usual one. -/
def exitFee (s : State) (user : Principal) (express : Bool) : Nat :=
  if express then num s "express-fee" else match s.map accounts "custom-exit-fee" (assetKey user) with
    | some (.tuple [(_, .uint fee)]) => fee
    | _ => num s "exit-fee"

/-- What `get-redeem-state` returns. -/
theorem redeem_state (d : Nat) (ctx : Ctx) (p : Principal) (x : Bool) (s : State) (h : Typed s) :
    (callN hbtc (d + 6) true ctx accounts "get-redeem-state" [.principal p, .bool x] s).Sat fun v s' =>
      s' = s ∧ ∃ cool on on', v = .tuple [("cooldown", .uint cool), ("exit-fee", .uint (exitFee s p x)), ("min-redeem", .uint (num s "min-redeem")),
        ("redeem-enabled", .bool on), ("request-redeem-enabled", .bool on'), ("share-price", .uint (price s))] := by
  have h1 := h.cooldowns (assetKey p)
  have h2 := h.exitFees (assetKey p)
  simp only [clar_find, assetKey] at *
  clar_step [h]
  generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
  rcases Out.Sat.use hx (share_price _ _ _ _ h) with ⟨v, s1, rfl, rfl, rfl, -⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  · rcases h1 with h1 | ⟨c, h1⟩ <;> rcases h2 with h2 | ⟨e, h2⟩ <;> clar_run [h, h1, h2] <;>
      exact ⟨rfl, _, _, _, by simp only [exitFee, assetKey, clar_find, *]; rfl⟩
  · clar_step

/-- What a request may change besides its claim: the express allowance. -/
def ExpressUsed (s s' : State) : Prop :=
  (∀ c n, ¬(c = accounts ∧ (n = "last-express-ts" ∨ n = "current-express-limit")) → s'.var c n = s.var c n) ∧
    s'.map = s.map ∧ s'.ft = s.ft ∧ s'.supply = s.supply ∧ s'.time = s.time

/-- `check-request-redeem-auth`: it uses up the express allowance only for a caller with the protocol role. -/
theorem request_auth (d : Nat) (ctx : Ctx) (n : Nat) (x : Bool) (s : State) (h : Typed s) :
    (callN hbtc (d + 8) true ctx accounts "check-request-redeem-auth" [.uint n, .bool x] s).Sat fun v s' =>
      (v = .ok (.bool true) ∧ Typed s' ∧ ExpressUsed s s' ∧
        (hasRole s.map 6 ctx.self = false → s'.var = s.var)) ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find] at *
  cases x <;> clar_run [h]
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
