import Hermetica.Vault

/-!
# sBTC and hBTC are correct standard tokens

Both let the immediate caller send its own coins too, not only the account that signed the transaction. sBTC counts locked coins in the
balance and the supply, but doesn't let anyone send them. hBTC may refuse a transfer because of its blacklist, so only sBTC `Delivers`.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

def sbtcToken : Token where
  contract := sbtc
  name := "sbtc-token"
  locked := ["sbtc-token-locked"]
  may ctx src := src = ctx.sender ∨ src = ctx.self

def hbtcToken : Token where
  contract := token
  name := "hBTC"
  may ctx src := src = ctx.sender ∨ src = ctx.self
  needs := Typed

theorem sbtc_correct : Sip010 hbtc sbtcToken 1 where
  declared := by decide +kernel
  transfer d ctx s a src dst memo _ := (sbtc_transfer d ctx a src dst memo s).imp fun _ _ h => h.imp id And.left
  balance d ctx s p _ := by simp only [clar_find, sbtcToken]; clar_run; exact ⟨rfl, rfl⟩
  supply d ctx s _ := by simp only [clar_find, sbtcToken]; clar_run; exact ⟨rfl, rfl⟩
  info d ctx s h f hf := by
    simp only [sip010Info, List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨_, h1, t1⟩ := h.var sbtc "token-name" rfl
    obtain ⟨_, h2, t2⟩ := h.var sbtc "token-symbol" rfl
    obtain ⟨_, h3, t3⟩ := h.var sbtc "token-uri" rfl
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [clar_find, sbtcToken] at * <;> clar_run [h1, h2, h3]
    · exact ⟨⟨_, rfl⟩, t1, rfl⟩
    · simp only [clar_typed] at t2
      obtain ⟨b, rfl, hb⟩ := t2
      exact ⟨⟨_, rfl⟩, decide_eq_true (Nat.le_trans hb (by decide)), rfl⟩
    · exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨_, rfl⟩, t3, rfl⟩

theorem hbtc_correct : Sip010 hbtc hbtcToken 6 where
  declared := by decide +kernel
  transfer d ctx s a src dst memo h := hbtc_transfer d ctx a src dst memo s h
  balance d ctx s p _ := by simp only [clar_find, hbtcToken]; clar_run; exact ⟨rfl, rfl⟩
  supply d ctx s _ := by simp only [clar_find, hbtcToken]; clar_run; exact ⟨rfl, rfl⟩
  info d ctx s h f hf := by
    simp only [sip010Info, List.mem_cons, List.not_mem_nil, or_false] at hf
    obtain ⟨_, h1, t1⟩ := h.var token "token-name" rfl
    obtain ⟨_, h2, t2⟩ := h.var token "token-uri" rfl
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [clar_find, hbtcToken] at * <;> clar_run [h1, h2]
    · exact ⟨⟨_, rfl⟩, t1, rfl⟩
    · exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨_, rfl⟩, t2, rfl⟩

theorem sbtc_delivers : sbtcToken.Delivers hbtc 1 := by
  intro d ctx s a src dst memo _ hm h1 h2 h3 h4 h5 h6
  have h4' := Nat.not_lt.mpr h4
  suffices ∃ s', callN hbtc (d + 1) true ctx sbtc "transfer" (transferArgs a src dst memo) s = .ok (.ok (.bool true)) s' by
    obtain ⟨t, e⟩ := this
    refine ⟨t, e, ?_⟩
    rcases sbtc_correct.transferred trivial e with ⟨_, k, -, m⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> cases k
    exact m
  simp only [sbtcToken, Token.spendable, clar_find, transferArgs] at *
  replace h1 : ctx.sender = src ∨ ctx.sender ≠ src ∧ ctx.self = src := by
    by_cases e : ctx.sender = src
    · exact .inl e
    · exact .inr ⟨e, h1.elim (fun h => absurd h.symm e) Eq.symm⟩
  cases memo with
  | none => rcases h1 with e | ⟨e, e'⟩ <;> clar_step [e, Option.elim, h2, h3, h4', h5, h6] <;> (try clar_step [e', h2, h3, h4', h5, h6]) <;> exact ⟨_, rfl⟩
  | some m =>
    replace hm : (Shape.buff 34).holds m = true := hm
    rcases h1 with e | ⟨e, e'⟩ <;> clar_step [e, Option.elim, h2, h3, h4', h5, h6, hm] <;> (try clar_step [e', h2, h3, h4', h5, h6]) <;>
      exact ⟨_, rfl⟩

check_axioms sbtc_correct
check_axioms hbtc_correct
check_axioms sbtc_delivers
end Hermetica
