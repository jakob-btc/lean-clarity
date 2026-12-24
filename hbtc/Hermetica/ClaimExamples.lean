import Hermetica.Callers
import Hermetica.Transactions

/-!
# The claim properties are not vacuous

A state that meets their assumptions, and a claim that goes from request to payment in it.
-/
namespace Hermetica.Example
open Clarity

/-- `state`, with the variables that only claims use. -/
def full : State := { state with
  var := fun c n => if c = accounts ∧ n ∈ vaultUints then (state.var c n).or (some (.uint 0))
    else if c = accounts ∧ n ∈ vaultBools then (state.var c n).or (some (.bool false))
    else if c = SbtcRegistry.contract.id then some (.uint 0) else state.var c n }

def run (s : State) (who : Principal) (f : String) (args : List Value) : Option Value × State :=
  (transact hbtc 64 who vault f args s).result s

def asked := run full user "request-redeem" [.uint 0, .bool false]
-- Asking for nothing is refused.
#guard asked.1 matches some (.err _)

def owns := run full user "deposit" [.uint 50000, .none]
def claim := run owns.2 user "request-redeem" [.uint 47523, .bool false]
#guard claim.1 = some (.ok (.uint 1))
-- An unfunded claim can't be redeemed, and one that doesn't exist changes nothing in a batch.
#guard (run claim.2 user "redeem" [.uint 1]).1 matches some (.err _)
def paidFor := run claim.2 user "fund-claim" [.uint 1]
#guard paidFor.1 = some (.ok (.uint 49999))
#guard spendable paidFor.2 vault = 49999 ∧ satsOf paidFor.2.map 1 = 49999
def batch := run paidFor.2 (.standard 8) "redeem-many" [.list [.uint 9, .uint 1, .uint 1]]
#guard batch.1 matches some (.ok (.list [.err _, .ok (.uint 49999), .err _]))
#guard spendable batch.2 vault = 0 ∧ spendable batch.2 user = 59999
-- Nobody but its user can cancel a claim.
#guard (run claim.2 (.standard 8) "cancel-redeem" [.uint 1]).1 matches some (.err _)
#guard (run claim.2 user "cancel-redeem" [.uint 1]).1 matches some (.ok _)

/-- The state meets the assumptions of property 6. -/
theorem well_typed : WellTyped full ∧ ClaimsCovered full := by
  have t := typed
  have hv : ∀ c n, c ≠ accounts → c ≠ SbtcRegistry.contract.id → full.var c n = state.var c n := fun c n h1 h2 => by simp [full, h1, h2]
  refine ⟨⟨⟨⟨?_, ?_, ?_, t.roles, t.assets, t.claims, ?_, ?_, t.listed⟩, ?_, ?_, ?_, fun k => .inl ?_, fun k => .inl ?_⟩, ⟨t.roles, fun k => .inl ?_⟩, ⟨0, ?_⟩⟩,
    covered_at_first fun k => ?_⟩
  · intro n hn
    simp only [uintVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · intro n hn
    simp only [boolVars, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · rw [hv _ _ (by decide) (by decide)]; exact t.enabled
  · rw [hv _ _ (by decide) (by decide)]; exact t.soft
  · rw [hv _ _ (by decide) (by decide)]; exact t.full
  · intro n hn
    simp only [vaultUints, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · intro n hn
    simp only [vaultBools, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h <;> subst h <;> exact ⟨_, rfl⟩
  · exact ⟨false, by rw [hv _ _ (by decide) (by decide)]; rfl⟩
  all_goals first | rfl | simp [full, state]

check_axioms well_typed

end Hermetica.Example
