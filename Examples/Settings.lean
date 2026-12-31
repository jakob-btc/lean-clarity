import Clarity.Auto

/-!
# Example: what never changes back, and what never changes without notice

`settings.clar` has a fee that only the owner can change, 144 Bitcoin blocks after asking for it, and never again once it is frozen. Each rule
here compares a state `s` with any later one `t`, whatever anyone calls in between, in any order, and whatever other contracts there are or will be.
-/
namespace Examples.Settings
open Clarity

clarity_contract Code from "Examples/settings.clar" at "SP000000000000000000002Q6VF78.settings" version 4
clarity_world world := [Code]

abbrev settings := addr!"SP000000000000000000002Q6VF78.settings"

def fee (s : State) : Nat := (s.varOf settings "fee").nat
def changes (s : State) : Nat := (s.varOf settings "changes").nat
def frozen (s : State) : Bool := (s.varOf settings "frozen").flag
/-- Someone has asked for another fee, which can be confirmed `from` this block on. -/
def asked (s : State) : Bool := (s.varOf settings "next").has
def due (s : State) : Nat := (Value.part 1 (s.varOf settings "next").inner).nat

/-- Once frozen, it stays so, and the fee stays the same. -/
def Frozen (s t : State) : Prop := frozen s = true → frozen t = true ∧ fee t = fee s

/-- The count of changes never goes down. -/
def Counts (s t : State) : Prop := changes s ≤ changes t

/-- If nobody has asked for another fee, it stays the same for the next 144 blocks. The rest is what makes this last from one call to the next:
the height doesn't go down, and whatever is asked for meanwhile has to wait. -/
def Notice (s t : State) : Prop := s.burnHeight ≤ t.burnHeight ∧
  (asked s = false → s.burnHeight + 144 ≤ t.burnHeight ∨ fee t = fee s ∧ (asked t = true → s.burnHeight + 144 ≤ due t))

/-- What the rules read, and the functions that could change it. -/
def cells : List Cell := ["frozen", "fee", "changes", "next"].map (.var settings)
def fns : List Fn := [(settings, "request-fee"), (settings, "confirm-fee"), (settings, "freeze")]

/-- Runs each function, and leaves what is to be shown at each of its ends. -/
local macro "each_function" : tactic => `(tactic| (
  refine fun s => .of fns (by decide +kernel) fun o D keep f hf ctx args t who ht => ?_
  have typed := ht.typed; have holds := ht.holds
  simp only [fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf <;> subst hf <;> simp only [settings] <;> clar_keep))

variable {o : World} {s t : State}

/-- **Once frozen, the fee never changes again.** -/
theorem once_frozen (typed : world.Typed s) (balanced : Balanced s) (h : After [] world o s t) : Frozen s t :=
  After.rule (cells := cells) (depth := 12) (quiet := []) (about := fun s => by clar_about Frozen [frozen, fee]) (steps := by each_function; clar_leaves Frozen [frozen, fee])
    (later := fun s => by clar_later Frozen [frozen, fee]) (start := fun _ _ h => ⟨h, rfl⟩) rfl typed balanced h

/-- **The count of changes never goes down.** -/
theorem never_down (typed : world.Typed s) (balanced : Balanced s) (h : After [] world o s t) : Counts s t :=
  After.rule (cells := cells) (depth := 12) (quiet := []) (about := fun s => by clar_about Counts [changes]) (steps := by each_function; clar_leaves Counts [changes])
    (later := fun s => by clar_later Counts [changes]) (start := fun _ _ => Nat.le_refl _) rfl typed balanced h

theorem notice (typed : world.Typed s) (balanced : Balanced s) (h : After [] world o s t) : Notice s t :=
  After.rule (cells := cells) (depth := 12) (quiet := []) (about := fun s => by clar_about Notice [asked, due, fee]) (steps := by each_function; clar_leaves Notice [asked, due, fee])
    (later := fun s => by clar_later Notice [asked, due, fee]) (start := fun s _ => ⟨Nat.le_refl _, fun h => .inr ⟨rfl, by simp [h]⟩⟩) rfl typed balanced h

/-- **The fee never changes without notice:** if no request is waiting, it stays the same for 144 blocks. While one is waiting, this says nothing. -/
theorem never_sooner (typed : world.Typed s) (balanced : Balanced s) (h : After [] world o s t) (quiet : asked s = false)
    (soon : t.burnHeight < s.burnHeight + 144) : fee t = fee s :=
  (((notice typed balanced h).2 quiet).resolve_left (by omega)).1

end Examples.Settings

check_axioms Examples.Settings.once_frozen
check_axioms Examples.Settings.never_down
check_axioms Examples.Settings.never_sooner
