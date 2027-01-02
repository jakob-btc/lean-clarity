/-!
# Totals over a map

Clarity cannot list a map's keys, so contracts keep a running total beside it. `SumAtMost f t` says that
the entries `f` never add up to more than `t`, over any distinct keys. It needs no list of the keys
in use, and `SumAtMost.set` carries it through a write.

`SumIs f n` says that they add up to exactly `n`, so only finitely many of them aren't 0. `SumIs.set` carries it through a write, and
`Clarity/Sums.lean` has it for the maps of a contract.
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

/-- The values of `f` add up to exactly `n`: only finitely many keys have one, and these are their sum. -/
def SumIs {α : Type} (f : α → Nat) (n : Nat) : Prop := ∃ l : List α, l.Nodup ∧ (∀ k, k ∉ l → f k = 0) ∧ (l.map f).sum = n

namespace SumIs
variable {α β : Type} {f g : α → Nat} {n m : Nat}

theorem sum_le {l : List α} (hn : l.Nodup) : ∀ {r : List α}, r.Nodup → (∀ k ∈ r, k ∉ l → f k = 0) → (r.map f).sum ≤ (l.map f).sum := by
  classical
  induction l with
  | nil => intro r _ h; have : ∀ r : List α, (∀ k ∈ r, f k = 0) → (r.map f).sum = 0 := by intro r; induction r <;> simp_all
           rw [this r (by simpa using h)]; exact Nat.zero_le _
  | cons a l ih =>
    intro r hr h
    have hn := List.nodup_cons.1 hn
    have := ih hn.2 (hr.erase a) fun k hk hl => h k (List.mem_of_mem_erase hk) (by
      simp only [List.mem_cons, not_or]; exact ⟨(hr.mem_erase_iff.1 hk).1, hl⟩)
    by_cases ha : a ∈ r
    · rw [((List.perm_cons_erase ha).map f).sum_nat, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; omega
    · rw [List.erase_of_not_mem ha] at this; rw [List.map_cons, List.sum_cons]; omega

theorem atMost (h : SumIs f n) : SumAtMost f n := by
  obtain ⟨l, hl, h0, rfl⟩ := h
  exact fun r hr => sum_le hl hr fun k _ hk => h0 k hk
theorem unique (h : SumIs f n) (h' : SumIs f m) : n = m := by
  obtain ⟨l, hl, _, rfl⟩ := id h; obtain ⟨r, hr, _, rfl⟩ := id h'
  exact Nat.le_antisymm (h'.atMost l hl) (h.atMost r hr)
theorem zero (h : ∀ k, f k = 0) : SumIs f 0 := ⟨[], by simp, fun k _ => h k, rfl⟩
theorem one (h : SumIs f n) (k : α) : f k ≤ n := h.atMost.one k
theorem two (h : SumIs f n) {a b : α} (hab : a ≠ b) : f a + f b ≤ n := by simpa using h.atMost [a, b] (by simp [hab])

/-- After changing the entry at `k`, the sum has changed by as much. -/
theorem set (h : SumIs f n) (k : α) (hg : ∀ x, x ≠ k → g x = f x) (hm : n + g k = m + f k) : SumIs g m := by
  classical
  have hm' : m = n + g k - f k := by omega
  rw [hm']; clear hm' hm
  obtain ⟨l, hl, h0, rfl⟩ := h
  have hk : k ∉ l.erase k := fun hm => (hl.mem_erase_iff.1 hm).1 rfl
  refine ⟨k :: l.erase k, List.nodup_cons.2 ⟨hk, hl.erase k⟩, fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, not_or] at hx
    rw [hg x hx.1]; exact h0 x fun hm => hx.2 (hl.mem_erase_iff.2 ⟨hx.1, hm⟩)
  · have rest : ((l.erase k).map g).sum = ((l.erase k).map f).sum := by
      congr 1; exact List.map_congr_left fun x hx => hg x fun e => hk (e ▸ hx)
    rw [List.map_cons, List.sum_cons, rest]
    by_cases hm : k ∈ l
    · rw [((List.perm_cons_erase hm).map f).sum_nat, List.map_cons, List.sum_cons]; omega
    · rw [List.erase_of_not_mem hm, h0 k hm]; omega

/-- The same sum over other names for the keys. -/
theorem via {f : β → Nat} {g : α → Nat} (i : α → β) (r : β → α) (h : SumIs g n) (hr : ∀ a, g a ≠ 0 → r (i a) = a) (hf : ∀ a, g a ≠ 0 → f (i a) = g a)
    (h0 : ∀ b, f b ≠ 0 → ∃ a, g a ≠ 0 ∧ i a = b) : SumIs f n := by
  classical
  obtain ⟨l, hl, h1, rfl⟩ := h
  have nz : ∀ a ∈ l.filter (fun a => g a ≠ 0), g a ≠ 0 := fun a ha => by simpa using (List.mem_filter.1 ha).2
  refine ⟨(l.filter (fun a => g a ≠ 0)).map i, ?_, fun b hb => ?_, ?_⟩
  · have : ∀ l : List α, l.Nodup → (∀ a ∈ l, g a ≠ 0) → (l.map i).Nodup := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        intro hn hz
        have hn := List.nodup_cons.1 hn
        refine List.nodup_cons.2 ⟨fun hm => ?_, ih hn.2 fun a ha => hz a (by simp [ha])⟩
        obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
        have := (hr a (hz a (by simp))).symm.trans ((congrArg r e.symm).trans (hr c (hz c (by simp [hc]))))
        exact hn.1 (this ▸ hc)
    exact this _ (hl.filter _) nz
  · by_cases hz : f b = 0
    · exact hz
    · obtain ⟨a, ha, rfl⟩ := h0 b hz
      refine absurd (List.mem_map_of_mem (List.mem_filter.2 ⟨?_, by simpa using ha⟩)) hb
      exact Classical.byContradiction fun hn => ha (h1 a hn)
  · clear hl h1 h0
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : g a = 0
      · simp only [List.map_cons, List.sum_cons, ha, Nat.zero_add]; rw [← ih (fun a h => nz a (by simp_all))]; simp [ha]
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        simp only [List.map_cons, List.sum_cons, hf a ha]
        rw [ih fun a h => nz a (by simp_all)]
end SumIs


/-- The same keys, each once. -/
theorem exists_nodup {α : Type} (l : List α) : ∃ r : List α, r.Nodup ∧ ∀ k, k ∈ l → k ∈ r := by
  classical
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨r, hr, h⟩ := ih
    by_cases ha : a ∈ r
    · exact ⟨r, hr, by simpa [ha] using h⟩
    · exact ⟨a :: r, List.nodup_cons.2 ⟨ha, hr⟩, fun k hk => by rcases List.mem_cons.1 hk with rfl | hk <;> simp [*]⟩

open Classical in
/-- The sum of all values of `f`, if there is one. -/
noncomputable def total {α : Type} (f : α → Nat) : Nat := if h : ∃ t, SumIs f t then h.choose else 0

end Clarity
