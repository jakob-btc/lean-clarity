import Examples.Contracts

/-!
# The example token is a correct standard token

The bank and split examples use only this, not the token's code.
-/
namespace Examples
open Clarity

abbrev coin := Coin.contract.id
attribute [clar_find] coin

/-- Only the account that signed the transaction can send its coins. -/
def token : Token := { contract := coin, name := "coin" }

theorem token_correct : Sip010 world token 3 where
  declared := by decide +kernel
  transfer d ctx s a src dst memo _ := by
    simp only [clar_find, transferArgs, token]
    cases memo <;> simp only [Option.elim] <;> clar_run
    all_goals first
      | exact .inr ⟨⟨_, rfl⟩, rfl⟩
      | exact .inl ⟨rfl, ‹_›, .of ‹_› ‹_› (Nat.le_of_not_lt ‹_›)⟩
      | exact .inl ⟨rfl, ‹_›, (TokenMoved.of ‹_› ‹_› (Nat.le_of_not_lt ‹_›)).log _⟩
  balance d ctx s p _ := by simp only [clar_find, token]; clar_run; exact ⟨rfl, rfl⟩
  supply d ctx s _ := by simp only [clar_find, token]; clar_run; exact ⟨rfl, rfl⟩
  info d ctx s _ f hf := by
    simp only [sip010Info, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [clar_find, token] <;> clar_run <;> exact ⟨⟨_, rfl⟩, by decide, rfl⟩

theorem token_delivers : token.Delivers world 3 := by
  intro d ctx s a src dst memo _ hm h1 h2 h3 h4 h5 h6
  have h4' := Nat.not_lt.mpr h4
  cases memo with
  | none =>
    refine ⟨_, ?_, .of h2 h3 h4⟩
    simp only [token, Token.spendable, clar_find, transferArgs, Option.elim] at *
    clar_step [h1, h2, h3, h4', h5, h6]
  | some m =>
    replace hm : (Shape.buff 34).holds m = true := hm
    refine ⟨_, ?_, (TokenMoved.of h2 h3 h4).log m⟩
    simp only [token, Token.spendable, clar_find, transferArgs, Option.elim] at *
    clar_step [h1, h2, h3, h4', h5, h6, hm]

check_axioms token_correct
check_axioms token_delivers
end Examples
