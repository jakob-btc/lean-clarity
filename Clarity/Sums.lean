import Clarity.Parts

/-!
# The sum over a map

`s.sumOf c "balances" g` is the sum of `g key value` over all entries that a map has in the state `s`. `sumOf_setMap` says what a write does to
it, for a map with finitely many entries (`s.Finite c "balances"`), which each write keeps. `State.sums` says that it is the sum, as `SumIs`.

`SumOf w p f types s n` says that what the function `f` of contract `p` returns adds up to exactly `n` over all arguments. `w.saying` is a world where
a function returns a given number. With the two, the proofs that `clarity prove` writes say what a property with a `sum-of-` function means.
-/
namespace Clarity

namespace State
/-- What `g` makes of the entry for `k`, and 0 if there is none. -/
def entry (s : State) (c : Principal) (n : String) (g : Value → Value → Nat) (k : Value) : Nat := if s.hasMap c n k = true then g k (s.mapOf c n k) else 0

/-- The map has finitely many entries. It does on any chain: it starts with none, and each write adds one at most. -/
def Finite (s : State) (c : Principal) (n : String) : Prop := ∃ l : List Value, ∀ k, k ∉ l → s.hasMap c n k = false

/-- The sum of `g key value` over all entries of a map, if it has finitely many. -/
noncomputable def sumOf (s : State) (c : Principal) (n : String) (g : Value → Value → Nat) : Nat := total (s.entry c n g)

variable {s : State} {c c' : Principal} {n n' : String} {g : Value → Value → Nat}
/-- It is the sum. -/
theorem sums (h : s.Finite c n) (g) : SumIs (s.entry c n g) (s.sumOf c n g) := by
  have : ∃ t, SumIs (s.entry c n g) t := by
    obtain ⟨l, h⟩ := h
    obtain ⟨r, hr, hl⟩ := exists_nodup l
    exact ⟨_, r, hr, fun k hk => by simp [entry, h k fun hm => hk (hl k hm)], rfl⟩
  rw [sumOf, total, dite_eq_left this]; exact this.choose_spec
@[clar_state] theorem finite_setMap {k ov} : (s.setMap c n k ov).Finite c' n' = s.Finite c' n' := by
  refine propext ⟨fun ⟨l, h⟩ => ⟨k :: l, fun x hx => ?_⟩, fun ⟨l, h⟩ => ⟨k :: l, fun x hx => ?_⟩⟩ <;>
    (simp only [List.mem_cons, not_or] at hx; have := h x hx.2; simp_all [hasMap_setMap])
/-- **What a write does to the sum.** -/
@[clar_state] theorem sumOf_setMap {k ov} (h : s.Finite c n) : (s.setMap c n k ov).sumOf c n g =
    s.sumOf c n g + (if ov.isSome then g k (ov.getD .none) else 0) - (if s.hasMap c n k then g k (s.mapOf c n k) else 0) := by
  refine (sums (s := s.setMap c n k ov) (by rw [finite_setMap]; exact h) g).unique ?_
  have := (sums h g).one k
  have := (sums h g).set (g := (s.setMap c n k ov).entry c n g) k (fun x hx => by simp [entry, hasMap_setMap, mapOf_setMap, hx]) (Nat.sub_add_cancel (by omega)).symm
  simpa [entry, hasMap_setMap, mapOf_setMap] using this
@[clar_state] theorem sumOf_setMap_ne {k ov} (h : ¬(c' = c ∧ n' = n)) : (s.setMap c n k ov).sumOf c' n' g = s.sumOf c' n' g := by
  have : (s.setMap c n k ov).entry c' n' g = s.entry c' n' g := by
    funext x; have h' : ¬(c' = c ∧ n' = n ∧ x = k) := fun e => h ⟨e.1, e.2.1⟩
    simp only [entry, hasMap_setMap, mapOf_setMap, ite_eq_right h']
  simp only [sumOf, this]
@[clar_state] theorem sums_setVar {v} : (s.setVar c n v).sumOf = s.sumOf ∧ (s.setVar c n v).Finite = s.Finite := ⟨rfl, rfl⟩
@[clar_state] theorem sums_setNft {k v} : (s.setNft c n k v).sumOf = s.sumOf ∧ (s.setNft c n k v).Finite = s.Finite := ⟨rfl, rfl⟩
/-- Nothing but the maps matters. -/
theorem sums_parts {t : State} (h : t.map = s.map) : t.sumOf = s.sumOf ∧ t.Finite = s.Finite := by
  have e : t.entry = s.entry := by funext c n g k; simp only [entry, hasMap, mapOf, h]; rfl
  constructor
  · funext c n g; simp only [sumOf, e]
  · funext c n; simp only [Finite, hasMap, h]
@[clar_state] theorem sums_setFt {t p a} : (s.setFt c t p a).sumOf = s.sumOf ∧ (s.setFt c t p a).Finite = s.Finite := sums_parts rfl
@[clar_state] theorem sums_setSupply {t a} : (s.setSupply c t a).sumOf = s.sumOf ∧ (s.setSupply c t a).Finite = s.Finite := sums_parts rfl
@[clar_state] theorem sums_move {p t a} : (s.move p c t a).sumOf = s.sumOf ∧ (s.move p c t a).Finite = s.Finite := sums_parts rfl
@[clar_state] theorem sums_clear : s.clearMoved.sumOf = s.sumOf ∧ s.clearMoved.Finite = s.Finite := sums_parts rfl
@[clar_state] theorem sums_add {t} : (s.addMoved t).sumOf = s.sumOf ∧ (s.addMoved t).Finite = s.Finite := sums_parts rfl
@[clar_state] theorem sums_log {v} : (s.log v).sumOf = s.sumOf ∧ (s.log v).Finite = s.Finite := sums_parts rfl
/-- No entry is more than the sum. -/
theorem entry_le (h : s.Finite c n) (g) (k) (hk : s.hasMap c n k = true) : g k (s.mapOf c n k) ≤ s.sumOf c n g := by
  simpa [entry, hk] using (sums h g).one k
/-- Nor are two different ones together. -/
theorem entry_two (h : s.Finite c n) (g) {a b} (hab : a ≠ b) (ha : s.hasMap c n a = true) (hb : s.hasMap c n b = true) :
    g a (s.mapOf c n a) + g b (s.mapOf c n b) ≤ s.sumOf c n g := by
  simpa [entry, ha, hb] using (sums h g).two hab
theorem finite_of_none (h : ∀ k, s.map c n k = none) : s.Finite c n := ⟨[], fun k _ => by simp [hasMap, h]⟩
theorem sumOf_none (h : ∀ k, s.map c n k = none) : s.sumOf c n g = 0 := (sums (finite_of_none h) g).unique (.zero fun k => by simp [entry, hasMap, h])
end State

/-! ## What a function adds up to -/

/-- **The function `f` of `p` adds up to `n`**: in the state `s` it returns an unsigned number for all arguments of these types, without changing
anything, and the sum of these numbers is `n`. -/
def SumOf (w : World) (p : Principal) (f : String) (types : List Shape) (s : State) (n : Nat) : Prop :=
  ∃ value : List Value → Nat, SumIs value n ∧ ∀ args,
    if args.length = types.length ∧ takes types args = true then callN w 13 false ⟨p, p, p⟩ p f args s = .ok (.uint (value args)) s else value args = 0

theorem SumOf.unique {w p f types s n m} (h : SumOf w p f types s n) (h' : SumOf w p f types s m) : n = m := by
  obtain ⟨v, hv, h⟩ := h; obtain ⟨u, hu, h'⟩ := h'
  have : v = u := by
    funext args; have h := h args; have h' := h' args
    split at h <;> simp_all
  exact (this ▸ hv).unique hu

/-- `k` for all arguments of these types. -/
def forTyped : List Shape → (List Value → Prop) → Prop
  | [], k => k []
  | t :: ts, k => t.each fun v => forTyped ts fun vs => k (v :: vs)
theorem forTyped_use : ∀ {ts : List Shape} {k : List Value → Prop}, forTyped ts k → ∀ {vs}, vs.length = ts.length → takes ts vs = true → k vs
  | [], _, h, [], _, _ => h
  | [], _, _, _ :: _, hn, _ => by cases hn
  | _ :: _, _, _, [], hn, _ => by cases hn
  | _ :: ts, k, h, v :: vs, hn, ht => by
    simp only [takes, Bool.and_eq_true] at ht
    exact forTyped_use (k := fun vs => k (v :: vs)) (Shape.each_use h ht.1) (by simpa using hn) ht.2

/-- If a function only looks at one entry of a map, whose key holds all its arguments, it adds up to the sum over that map. `key` makes the key
from the arguments, and `back` gets them from the key. -/
theorem SumOf.of {w : World} {p c : Principal} {f m : String} {types : List Shape} {t u : Shape} {g : Value → Value → Nat} (key : List Value → Value) (back : Value → List Value)
    (ht : w.mapType c m = some (t, u))
    (run : ∀ s, w.Typed s → forTyped types fun args => back (key args) = args ∧ callN w 13 false ⟨p, p, p⟩ p f args s = .ok (.uint (s.entry c m g (key args))) s)
    (keys : t.each fun k => ∀ v, g k v ≠ 0 → (back k).length = types.length ∧ takes types (back k) = true ∧ key (back k) = k)
    {s : State} (h : w.Typed s) (fin : s.Finite c m) : SumOf w p f types s (s.sumOf c m g) := by
  classical
  let ok (args : List Value) : Prop := args.length = types.length ∧ takes types args = true
  have hk : ∀ k, s.entry c m g k ≠ 0 → ok (back k) ∧ key (back k) = k := fun k hk => by
    cases e : s.map c m k with
    | none => simp [State.entry, State.hasMap, e] at hk
    | some v =>
      have hg : g k v ≠ 0 := by simpa [State.entry, State.hasMap, State.mapOf, e] using hk
      have := Shape.each_use keys (h.maps c m t u k v ht e).1 v hg
      exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  refine ⟨fun args => if ok args then s.entry c m g (key args) else 0, ?_, fun args => ?_⟩
  · refine SumIs.via back key (State.sums fin g) (fun k h => (hk k h).2) (fun k h => ?_) fun args ha => ?_
    · simp only [(hk k h).1, (hk k h).2, ite_true]
    · by_cases ho : ok args
      · simp only [ho, ite_true] at ha
        exact ⟨key args, ha, (forTyped_use (run s h) ho.1 ho.2).1⟩
      · simp [ho] at ha
  · by_cases ho : ok args
    · rw [ite_eq_left (by exact ho)]; simp only [ho, ite_true]; exact (forTyped_use (run s h) ho.1 ho.2).2
    · rw [ite_eq_right (by exact ho)]; simp only [ho, ite_false]

/-- The same contracts, but these functions just return these numbers. -/
def World.saying (w : World) (sums : List ((Principal × String) × Nat)) : World :=
  w.map fun c => { c with fns := c.fns.map fun (f, fd) => (f, match sums.find? (·.1 = (c.id, f)) with | some (_, n) => { fd with body := .lit (.uint n) } | none => fd) }

theorem Same.sumOf {cells : List Cell} {s t : State} {c : Principal} {n : String} (h : Same cells s t) (hc : .map c n ∈ cells) (g) : t.sumOf c n g = s.sumOf c n g := by
  have e : t.entry c n g = s.entry c n g := by funext k; simp only [State.entry, State.hasMap, State.mapOf, h.map c n hc]; rfl
  simp only [State.sumOf, e]
theorem Same.finite {cells : List Cell} {s t : State} {c : Principal} {n : String} (h : Same cells s t) (hc : .map c n ∈ cells) : t.Finite c n = s.Finite c n := by
  simp only [State.Finite, State.hasMap, h.map c n hc]
theorem Later.sums {s t : State} (h : Later s t) : t.sumOf = s.sumOf ∧ t.Finite = s.Finite := State.sums_parts h.storage.2.1
theorem Blank.finite {w : World} {s : State} {c : Principal} {n : String} (h : Blank w s) (hc : c ∈ w.ids) : s.Finite c n := State.finite_of_none (h.map c hc n)
theorem Blank.sumOf {w : World} {s : State} {c : Principal} {n : String} {g} (h : Blank w s) (hc : c ∈ w.ids) : s.sumOf c n g = 0 := State.sumOf_none (h.map c hc n)
end Clarity
