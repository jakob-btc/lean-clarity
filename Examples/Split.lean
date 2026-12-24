import Examples.Bank

/-!
# Nobody else can take the bank's coins

`callN_staysWithin` proves this for a contract without running it. It needs one fact, proved once: `coin`'s `transfer` never
lowers the bank's balance unless the bank itself calls it. The source check then covers whatever calls `transfer`, however it
does so.
-/
namespace Examples
open Clarity

abbrev split := Split.contract.id

/-- From `s` to `t`, the bank's coins have not gone down. -/
def BankKept (s t : State) : Prop := coins s bank ≤ coins t bank

/-- What a function outside the bank may do here: write nothing itself, call `transfer`, and not enter the bank. -/
def outsideBank : Limits := { cells := [], trusted := [(coin, "transfer")], avoid := [bank] }

theorem bankKept_tracks : Tracks outsideBank.cells BankKept where
  only h := by rw [BankKept, coins, coins, h.ft _ _ (by simp [outsideBank])]; exact Nat.le_refl _
  trans := Nat.le_trans

/-- `transfer` keeps the bank's coins for any caller but the bank, whatever the arguments. -/
theorem transfer_trusted : outsideBank.Trust world BankKept := by
  intro p f hf d inter ctx args s ho hi
  simp only [outsideBank, List.mem_singleton, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hu : bank ≠ ctx.sender := fun e => ho.1 (by simp [outsideBank, e])
  have hr : BankKept s s := Nat.le_refl _
  rcases d with _ | d
  · clar_step
  have hs : (callee inter ctx coin).self = coin := by
    unfold callee; split
    · rfl
    · exact hi.resolve_left ‹_›
  have hc : (callee inter ctx coin).sender = ctx.sender := by unfold callee; split <;> rfl
  simp only [clar_find] at *
  rcases args with _ | ⟨a, _ | ⟨src, _ | ⟨dst, _ | ⟨_, _⟩⟩⟩⟩ <;> clar_step [hs, hc]
  split
  · subst_vars
    cases a <;> cases dst <;> (try (clar_step; done)) <;> clar_run [hs, hc] <;>
      first | exact hr | (simp only [BankKept, coins, clar_find, State.move, State.setFt, hu]; repeat' split) <;> simp_all <;> omega
  · clar_step; exact hr

/-- **Paying two people never takes the bank's coins**, whoever calls it, unless that is the bank. -/
theorem pay_two_keeps (d : Nat) (ctx : Ctx) (ho : ctx.Outside [bank]) (args : List Value) (s : State) :
    (callN world d true ctx split "pay-two" args s).Leaves (BankKept s) :=
  callN_staysWithin (l := outsideBank) (by decide +kernel) bankKept_tracks transfer_trusted d ctx ho args s

check_axioms pay_two_keeps
end Examples
