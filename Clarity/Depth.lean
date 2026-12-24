import Clarity.Proof

/-!
# The call depth is only a limit

`callN` takes a depth, since Lean needs to see that every run ends. `callN_deeper` says that the depth decides whether there is an
answer, never which one: an answer at one depth is the answer at every greater depth.
-/
namespace Clarity

/-- `x` has no answer, or `y` is the same. -/
def Out.Upto {α : Type} (x y : Out α) : Prop := (∃ w, x = .stuck w) ∨ x = y

theorem Out.Upto.rfl {α : Type} {x : Out α} : x.Upto x := .inr (Eq.refl _)
theorem Out.Upto.stuck {α : Type} {y : Out α} {w} : (Out.stuck w).Upto y := .inl ⟨w, Eq.refl _⟩

theorem Out.Upto.bind {α β : Type} {x y : Out α} {f g : α → State → Out β} (h : x.Upto y) (hf : ∀ a s, (f a s).Upto (g a s)) :
    (x.bind f).Upto (y.bind g) := by
  rcases h with ⟨w, rfl⟩ | rfl
  · exact .stuck
  · cases x <;> first | exact hf _ _ | exact .rfl

theorem closeCall_upto {k s} {x y : Out Value} (h : x.Upto y) : (closeCall k s x).Upto (closeCall k s y) := by
  rcases h with ⟨w, rfl⟩ | rfl
  · exact .stuck
  · exact .rfl
theorem closeAs_upto {o as s} {x y : Out Value} (h : x.Upto y) : (closeAsContract o as s x).Upto (closeAsContract o as s y) := by
  rcases h with ⟨w, rfl⟩ | rfl
  · exact .stuck
  · exact .rfl
theorem fit_upto {k : Fit} {s} {x y : Out Value} (h : x.Upto y) : (k.close x s).Upto (k.close y s) := by
  rcases h with ⟨w, rfl⟩ | rfl
  · cases k <;> first | exact .stuck | exact .rfl
  · exact .rfl

section
set_option linter.unusedSectionVars false
variable {h g : Caller} {fit : TraitId → Principal → String → Fit} (hh : ∀ i c p f vs s, (h i c p f vs s).Upto (g i c p f vs s))
include hh

theorem fold_upto (ctx f) : ∀ vs a s, (foldVals h ctx f vs a s).Upto (foldVals g ctx f vs a s)
  | [], _, _ => .rfl
  | _ :: vs, _, _ => (hh _ _ _ _ _ _).bind fun a t => fold_upto ctx f vs a t
theorem map_upto (ctx f) : ∀ vs s, (mapVals h ctx f vs s).Upto (mapVals g ctx f vs s)
  | [], _ => .rfl
  | _ :: vs, _ => (hh _ _ _ _ _ _).bind fun _ t => (map_upto ctx f vs t).bind fun _ _ => .rfl
theorem filter_upto (ctx f) : ∀ vs s, (filterVals h ctx f vs s).Upto (filterVals g ctx f vs s)
  | [], _ => .rfl
  | _ :: vs, _ => (hh _ _ _ _ _ _).bind fun _ t => by
      split
      · exact (filter_upto ctx f vs t).bind fun _ _ => .rfl
      · exact .rfl

mutual
theorem eval_upto (ctx : Ctx) (env : List (String × Value)) : ∀ (e : Expr) (s : State),
    (eval ⟨h, fit⟩ ctx env e s).Upto (eval ⟨g, fit⟩ ctx env e s)
  | .lit _, _ => .rfl
  | .var _, _ => by simp only [eval]; exact .rfl
  | .let1 _ a b, s | .seq a b, s => (eval_upto ctx env a s).bind fun _ t => eval_upto ctx _ b t
  | .ret a, s => (eval_upto ctx env a s).bind fun _ _ => .rfl
  | .ite a b c, s => (eval_upto ctx env a s).bind fun _ t => by
      split
      · split
        · exact eval_upto ctx env b t
        · exact eval_upto ctx env c t
      · exact .rfl
  | .op _ es, s => (evalArgs_upto ctx env es s).bind fun _ _ => .rfl
  | .tuple _ es, s => (evalArgs_upto ctx env es s).bind fun _ _ => .rfl
  | .tryE a, s => (eval_upto ctx env a s).bind fun _ _ => .rfl
  | .unwrapE a b, s | .unwrapErrE a b, s => (eval_upto ctx env a s).bind fun _ t => (eval_upto ctx env b t).bind fun _ _ => .rfl
  | .matchOpt a _ b c, s | .matchRes a _ b _ c, s => (eval_upto ctx env a s).bind fun _ t => by
      split <;> first
        | exact eval_upto ctx _ b t
        | exact eval_upto ctx _ c t
        | exact .rfl
  | .call _ es, s | .callContract _ _ es, s => (evalArgs_upto ctx env es s).bind fun _ _ => hh _ _ _ _ _ _
  | .callTrait _ _ _ es, s => by
    simp only [eval]; split
    · exact (evalArgs_upto ctx env es s).bind fun _ _ => by
        split
        · exact .rfl
        · exact fit_upto (hh _ _ _ _ _ _)
    · exact .rfl
  | .asContract _ es b, s => (evalArgs_upto ctx env es s).bind fun _ t => by
      split
      · exact closeAs_upto (eval_upto _ env b _)
      · exact .rfl
  | .restrict o _ es b, s => (eval_upto ctx env o s).bind fun _ t => (evalArgs_upto ctx env es t).bind fun _ u => by
      split
      · exact closeAs_upto (eval_upto ctx env b _)
      · exact .rfl
  | .asSelf b, s => eval_upto _ env b s
  | .fold _ l i, s => (eval_upto ctx env l s).bind fun _ t => (eval_upto ctx env i t).bind fun _ _ => by
      split
      · exact fold_upto hh ctx _ _ _ _
      · exact .rfl
  | .map _ ls, s => (evalArgs_upto ctx env ls s).bind fun _ _ => by
      split
      · exact (map_upto hh ctx _ _ _).bind fun _ _ => .rfl
      · exact .rfl
  | .filter _ l, s => (eval_upto ctx env l s).bind fun _ _ => by
      split
      · exact (filter_upto hh ctx _ _ _).bind fun _ _ => .rfl
      · exact .rfl
theorem evalArgs_upto (ctx : Ctx) (env : List (String × Value)) : ∀ (es : List Expr) (s : State),
    (evalArgs ⟨h, fit⟩ ctx env es s).Upto (evalArgs ⟨g, fit⟩ ctx env es s)
  | [], _ => .rfl
  | e :: es, s => (eval_upto ctx env e s).bind fun _ t => (evalArgs_upto ctx env es t).bind fun _ _ => .rfl
end
end

/-- With more depth, a call has the same answer, or had none before. -/
theorem callN_upto (w : World) : ∀ (d k : Nat) i c p f vs s, (callN w d i c p f vs s).Upto (callN w (d + k) i c p f vs s)
  | 0, _, _, _, _, _, _, _ => by rw [callN_zero]; exact .stuck
  | d + 1, k, _, _, _, _, _, _ => by
    rw [show d + 1 + k = (d + k) + 1 by omega, callN_succ, callN_succ]
    split
    · exact .rfl
    · split
      · exact .rfl
      · split
        · exact .rfl
        · split
          · exact closeCall_upto (eval_upto (callN_upto w d k) _ _ _ _)
          · exact .rfl

/-- **An answer at one depth is the answer at every greater depth.** An answer is any run that doesn't get `stuck`, an abort included. -/
theorem callN_deeper {w : World} {d e : Nat} (hd : d ≤ e) {i c p f vs s} (h : ∀ r, callN w d i c p f vs s ≠ .stuck r) :
    callN w e i c p f vs s = callN w d i c p f vs s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ((callN_upto w d k i c p f vs s).resolve_left fun ⟨r, hr⟩ => h r hr).symm

/-- To show what a call can leave, it's enough to show it with more depth. -/
theorem callN_leaves_deeper {w : World} {P : State → Prop} (n : Nat) {d : Nat} {i c p f vs s}
    (h : (callN w (d + n) i c p f vs s).Leaves P) : (callN w d i c p f vs s).Leaves P := by
  by_cases k : ∃ r, callN w d i c p f vs s = .stuck r
  · obtain ⟨r, k⟩ := k; rw [k]; trivial
  · rwa [callN_deeper (Nat.le_add_right d n) fun r e => k ⟨r, e⟩] at h

end Clarity

check_axioms Clarity.callN_deeper
