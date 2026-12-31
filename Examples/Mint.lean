import Clarity.Auto

/-!
# Example: only those on a list can create coins

`mint.clar` checks who calls it. `only_listed` says what that is worth on a chain with other contracts that nobody has read: a transaction in
which neither the owner nor anyone on the list takes part can't create coins, however the other contracts call each other and this one.
-/
namespace Examples.Mint
open Clarity

clarity_contract Code from "Examples/mint.clar" at "SP000000000000000000002Q6VF78.gold" version 4
clarity_world world := [Code]

abbrev gold := addr!"SP000000000000000000002Q6VF78.gold"

def owner (s : State) : Principal := (s.varOf gold "owner").who
/-- `p` can create coins. -/
def Listed (s : State) (p : Principal) : Prop := s.hasMap gold "minters" (.principal p) ∧ (s.mapOf gold "minters" (.principal p)).flag

/-- `known` has the owner and everyone on the list, and there are at most `most` coins. -/
def Capped (known : List Principal) (most : Nat) (s : State) : Prop :=
  owner s ∈ known ∧ (∀ p, Listed s p → p ∈ known) ∧ s.supply gold "gold" ≤ most

theorem about (known : List Principal) (most : Nat) : About world [.var gold "owner", .map gold "minters", .supply gold "gold"] (Capped known most) where
  own := by decide +kernel
  same s t h hs := by
    simp only [Capped, Listed, owner, h.varOf (c := gold) (n := "owner") (by simp), h.hasMap (c := gold) (n := "minters") (by simp), h.mapOf (c := gold) (n := "minters") (by simp), h.supply _ _ (.tail _ (.tail _ (.head _)))]
    exact hs

theorem steps (known : List Principal) (most : Nat) : StepsWithout known world 12 (· ∉ known) (Capped known most) [] := by
  refine .of [(gold, "set-minter"), (gold, "mint"), (gold, "mint-and-tell")] (by decide +kernel) fun o D apart keep f hf ctx args s who _ hs => ?_
  have typed := hs.typed; have holds := hs.holds
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf <;> subst hf <;> simp only [gold] <;> clar_keep
  all_goals first | assumption | refine ⟨by clar_types, ?_⟩
  all_goals
    simp only [Capped, Listed, owner, clar, clar_state] at *
    grind

/-- **Only those on the list can create coins.** If `known` has the owner and everyone on the list, a transaction in which none of them takes part
creates none. That they take no part is said by `apart` and `other`: no contract of `known` exists for this transaction, and someone else signs it. -/
theorem only_listed {known : List Principal} {o : World} {s : State} (typed : world.Typed s) (boss : owner s ∈ known) (listed : ∀ p, Listed s p → p ∈ known)
    (apart : ∀ c ∈ world ++ o, c.id ∉ known) {sender : Principal} (other : sender ∉ known) (d : Nat) (p : Principal) (f : String) (args : List Value) :
    ((transact (world ++ o) d sender p f args s).result s).2.supply gold "gold" ≤ s.supply gold "gold" :=
  (transact_without (about known _) rfl (steps known _) apart other d p f args ⟨typed, boss, listed, Nat.le_refl _⟩).holds.2.2

/-- The same for deploying another contract, whose top-level code can call this one. -/
theorem only_listed_deploy {known : List Principal} {o : World} {s t : State} (typed : world.Typed s) (boss : owner s ∈ known)
    (listed : ∀ p, Listed s p → p ∈ known) (apart : ∀ c ∈ world ++ o, c.id ∉ known) {c : Contract} (new : c.id ∉ world.ids ∧ c.id ∉ known)
    (other : .standard (principalCode c.id) ∉ world.ids ∧ .standard (principalCode c.id) ∉ known) (d : Nat)
    (run : deploy (world ++ o) d c s = .ok () t) : t.supply gold "gold" ≤ s.supply gold "gold" := by
  have := deploy_without (about known _) rfl (steps known _) apart new.1 other.1 new.2 other.2 d ⟨typed, boss, listed, Nat.le_refl _⟩
  rw [run] at this
  exact this.holds.2.2

check_axioms only_listed
check_axioms only_listed_deploy
end Examples.Mint
