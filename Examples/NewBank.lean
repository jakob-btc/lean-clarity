import Clarity.Auto
import Examples.Contracts

/-!
# Example: a new bank for a coin that people already hold

In `Bank.lean`, the bank's proofs start from a state in which it is solvent. Here the bank is deployed on a chain on which the coin has been in
use for years. `always_covered` says that from then on, the bank always holds the `total` that it has recorded: whatever had happened to the coin
before, whatever anyone calls, in any order, and whatever other contracts there are or will be.
-/
namespace Examples.NewBank
open Clarity

clarity_world world := [Coin, Bank]
-- the coin is there already; only the bank is new
clarity_world new := [Bank]

abbrev coin := addr!"SP000000000000000000002Q6VF78.coin"
abbrev bank := addr!"SP000000000000000000002Q6VF78.bank"

/-- The bank holds its total. It may hold more: anyone can send it coins, even before it is deployed. -/
def Covered (s : State) : Prop := (s.varOf bank "total").nat ≤ s.ft coin "coin" bank

/-- This depends on a variable of the bank, and on the coin's balances. -/
theorem about : About world [.var bank "total", .ft coin "coin"] Covered where
  own := by decide +kernel
  same s t h hs := by
    have := h.ft coin "coin"
    rw [Covered, h.varOf (.head _)]
    simp_all [Covered]

/-- The functions that could change it. -/
def fns : List Fn := [(bank, "deposit"), (bank, "withdraw"), (coin, "transfer"), (coin, "mint")]

theorem steps : Steps world 12 (· ∉ [bank]) Covered [] := by
  refine .of fns (by decide +kernel) fun o D _ f hf ctx args s who hs => ?_
  have typed := hs.typed; have holds := hs.holds
  simp only [List.mem_singleton] at who
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp only [coin, bank] at who ⊢ <;> clar_keep <;> clar_leaves Covered [Covered]

theorem deployed (o : World) : ∀ d s, Blank new s → (World.deployAll (world ++ o) d new s).Then Covered := by
  clar_deployed Covered [Covered] new

/-- **The new bank always holds its total.** -/
theorem always_covered {o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) {s t u : State} (start : Joins world new o s t)
    (h : After [] world o t u) : Covered u :=
  (start.always about.toStx (who := (· ∉ [bank])) (fun _ _ => List.not_mem_nil) (fun p hp h => hp (by rw [List.mem_singleton.1 h]; decide +kernel))
    (act := false) (fun h => by cases h) (quiet := []) rfl steps (fun s t _ l _ hs => by rw [Covered, l.parts.1, l.storage.2.2.1]; exact hs)
    (by decide +kernel) others (by simp [world, new]) (fun d => deployed o d s start.fresh) h).1.holds

/-- This start can happen, and the bank can have coins by then: here, someone sent 5 to its address before. -/
example : ∃ s t, Joins world new [] s t ∧ t.ft coin "coin" bank = 5 := by
  let s := (Parse.emptyState.setFt coin "coin" bank 5).setSupply coin "coin" 5
  refine ⟨s, _, ⟨World.typed_deployed (d := 0) (s := s) (by decide +kernel) ?_ rfl, ?_, ⟨fun c n => ?_, fun c n => ?_, .zero fun _ => rfl, Nat.zero_le _⟩,
    12, rfl⟩, by decide +kernel⟩
  · constructor <;> intros <;> rename_i h <;> cases h
  · constructor <;> intro p hp <;> cases List.mem_singleton.1 (show p ∈ [bank] from hp) <;> intros <;>
      simp [s, State.setFt, State.setSupply, Parse.emptyState]
  · by_cases h : c = coin ∧ n = "coin"
    · obtain ⟨rfl, rfl⟩ := h
      exact (SumAtMost.zero (t := 0) fun _ => rfl).set bank (by intro x hx; simp [s, State.setFt, State.setSupply, hx, Parse.emptyState])
        (by simp [s, State.setFt, State.setSupply])
    · exact .zero fun p => by simp_all [s, State.setFt, State.setSupply, Parse.emptyState]
  · simp only [s, State.setSupply]; split
    · decide
    · exact Nat.zero_le _

end Examples.NewBank

check_axioms Examples.NewBank.always_covered
