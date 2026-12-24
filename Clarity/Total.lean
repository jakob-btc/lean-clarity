/-!
# Totals over a map

Clarity cannot list a map's keys, so contracts keep a running total beside it. `SumAtMost f t` says that
the entries `f` never add up to more than `t`, over any distinct keys. It needs no list of the keys
in use, and `SumAtMost.set` carries it through a write.
-/
namespace Clarity

/-- However many distinct keys you pick, their amounts add up to at most `t`. -/
def SumAtMost {α : Type} (f : α → Nat) (t : Nat) : Prop := ∀ l : List α, l.Nodup → (l.map f).sum ≤ t

namespace SumAtMost
variable {α : Type} {f g : α → Nat} {t t' : Nat}

/-- One entry is at most the total. -/
theorem one (h : SumAtMost f t) (k : α) : f k ≤ t := by simpa using h [k] (by simp)

theorem mono (h : SumAtMost f t) (ht : t ≤ t') : SumAtMost f t' := fun l hl => Nat.le_trans (h l hl) ht

theorem zero (hf : ∀ k, f k = 0) : SumAtMost f t := fun l _ => by
  have : (l.map f).sum = 0 := by induction l <;> simp_all
  omega

/-- After changing the entry at `k`, a total that changed by as much, or grew by more, still covers them all. -/
theorem set [DecidableEq α] (h : SumAtMost f t) (k : α) (hg : ∀ x, x ≠ k → g x = f x) (ht : t + g k ≤ t' + f k) :
    SumAtMost g t' := by
  intro l hl
  have rest : ∀ r : List α, k ∉ r → (r.map g).sum = (r.map f).sum := fun r hr => by
    congr 1; exact List.map_congr_left fun x hx => hg x fun e => hr (e ▸ hx)
  have hk : k ∉ l.erase k := fun hm => (hl.mem_erase_iff.1 hm).1 rfl
  have bound := h (k :: l.erase k) (List.nodup_cons.2 ⟨hk, hl.erase k⟩)
  simp only [List.map_cons, List.sum_cons] at bound
  by_cases hm : k ∈ l
  · rw [((List.perm_cons_erase hm).map g).sum_nat, List.map_cons, List.sum_cons, rest _ hk]; omega
  · rw [List.erase_of_not_mem hm] at bound; rw [rest _ hm]; omega

/-- The same for several entries: each `k` in `l` grows by `up k` and shrinks by `down k`. -/
theorem setMany [DecidableEq α] {up down : α → Nat} : ∀ {l : List α} {f : α → Nat} {t : Nat}, SumAtMost f t → l.Nodup →
    (∀ x, x ∉ l → g x = f x) → (∀ k ∈ l, g k + down k = f k + up k) → t + (l.map up).sum ≤ t' + (l.map down).sum →
    SumAtMost g t'
  | [], f, t, h, _, hg, _, ht => by
    obtain rfl : g = f := funext fun x => hg x (by simp)
    exact h.mono (by simpa using ht)
  | k :: l, f, t, h, hn, hg, hk, ht => by
    have hn := List.nodup_cons.1 hn
    have h1 := hk k (by simp)
    have h2 := h.one k
    simp only [List.map_cons, List.sum_cons] at ht
    have step : SumAtMost (fun x => if x = k then g k else f x) (t + up k - down k) :=
      h.set k (fun x hx => by simp [hx]) (by simp only [ite_true]; omega)
    refine step.setMany (up := up) (down := down) hn.2 (fun x hx => ?_) (fun x hx => ?_) (by omega)
    · by_cases e : x = k
      · simp [e]
      · simp only [e, ite_false]; exact hg x (by simp [e, hx])
    · have e : x ≠ k := fun e => hn.1 (e ▸ hx)
      simp only [e, ite_false]; exact hk x (by simp [hx])

end SumAtMost
end Clarity
