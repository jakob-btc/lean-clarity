import Examples.Bank

/-!
# Nobody else can take the bank's coins

`callN_staysWithin` proves this for a contract without running it. It needs one fact, proved once from `token_correct`: `coin`'s
`transfer` never lowers the bank's balance unless the bank itself signs for it. The source check then covers whatever calls `transfer`, however it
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
  refine token_correct.leaves trivial hi (Nat.le_refl _) fun src _ _ _ hm m => m.kept fun e => ho.1 ?_
  rw [show ctx.sender = src from hm, ← e]
  exact List.mem_singleton.mpr rfl

/-- **Paying two people never takes the bank's coins**, whoever calls it, unless that is the bank. -/
theorem pay_two_keeps (d : Nat) (ctx : Ctx) (ho : ctx.Outside [bank]) (args : List Value) (s : State) :
    (callN world d true ctx split "pay-two" args s).Leaves (BankKept s) :=
  callN_staysWithin (l := outsideBank) (by decide +kernel) bankKept_tracks transfer_trusted d ctx ho args s

check_axioms pay_two_keeps
end Examples
