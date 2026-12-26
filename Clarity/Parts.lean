import Clarity.Always

/-!
# Values in parts

A value of a known type is made of parts: `Shape.expand t v` builds `v` again from numbers, addresses and so on. In what is read from
storage and in arguments, everything is then known but these parts, and a run doesn't have to look at different cases for them.
-/
namespace Clarity

namespace Value
def nat : Value → Nat | .uint n => n | _ => 0
def num : Value → Int | .int n => n | _ => 0
def flag : Value → Bool | .bool b => b | _ => false
def who : Value → Principal | .principal p => p | _ => .standard 0
def bytes : Value → List Nat | .buff b => b | _ => []
def text : Value → String | .ascii s | .utf8 s => s | _ => ""
def elems : Value → List Value | .list l => l | _ => []
def has : Value → Bool | .some _ => true | _ => false
def fine : Value → Bool | .ok _ => true | _ => false
def inner : Value → Value | .some v | .ok v | .err v => v | v => v
/-- The value of field number `i`. -/
def part (i : Nat) : Value → Value | .tuple fs => ((fs[i]?).map (·.2)).getD .none | _ => .none

@[clar_auto] theorem nat_uint (n) : (Value.uint n).nat = n := rfl
@[clar_auto] theorem num_int (n) : (Value.int n).num = n := rfl
@[clar_auto] theorem flag_bool (n) : (Value.bool n).flag = n := rfl
@[clar_auto] theorem who_principal (n) : (Value.principal n).who = n := rfl
@[clar_auto] theorem bytes_buff (n) : (Value.buff n).bytes = n := rfl
@[clar_auto] theorem text_ascii (n) : (Value.ascii n).text = n := rfl
@[clar_auto] theorem text_utf8 (n) : (Value.utf8 n).text = n := rfl
@[clar_auto] theorem elems_list (n) : (Value.list n).elems = n := rfl
@[clar_auto] theorem has_some (n) : (Value.some n).has = true := rfl
@[clar_auto] theorem has_none : Value.none.has = false := rfl
@[clar_auto] theorem fine_ok (n) : (Value.ok n).fine = true := rfl
@[clar_auto] theorem fine_err (n) : (Value.err n).fine = false := rfl
@[clar_auto] theorem inner_some (n) : (Value.some n).inner = n := rfl
@[clar_auto] theorem inner_ok (n) : (Value.ok n).inner = n := rfl
@[clar_auto] theorem inner_err (n) : (Value.err n).inner = n := rfl
@[clar_auto] theorem part_zero (n v fs) : (Value.tuple ((n, v) :: fs)).part 0 = v := rfl
@[clar_auto] theorem part_succ (x fs) (i : Nat) : (Value.tuple (x :: fs)).part (i + 1) = (Value.tuple fs).part i := rfl
end Value

namespace Shape
mutual
def expand : Shape → Value → Value
  | .uint, v => .uint v.nat
  | .int, v => .int v.num
  | .bool, v => .bool v.flag
  | .principal, v => .principal v.who
  | .trait _, v => .principal v.who
  | .buff _, v => .buff v.bytes
  | .ascii _, v => .ascii v.text
  | .utf8 _, v => .utf8 v.text
  | .opt t, v => if v.has = true then .some (t.expand v.inner) else .none
  | .resp t u, v => if v.fine = true then .ok (t.expand v.inner) else .err (u.expand v.inner)
  | .list _ _, v => .list v.elems
  | .field n t r, v => .tuple ((n, t.expand (v.part 0)) :: r.fields 1 v)
  | .nil, _ => .tuple []
def fields : Shape → Nat → Value → List (String × Value)
  | .field n t r, i, v => (n, t.expand (v.part i)) :: r.fields (i + 1) v
  | _, _, _ => []
end

mutual
theorem expand_eq : ∀ (t : Shape) (v : Value), t.holds v = true → t.expand v = v
  | .uint, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.nat]
  | .int, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.num]
  | .bool, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.flag]
  | .principal, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.who]
  | .trait _, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.who]
  | .buff _, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.bytes]
  | .ascii _, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.text]
  | .utf8 _, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.text]
  | .opt t, v, h => by
    cases v with
    | some v => simp only [holds] at h; simp [expand, Value.has, Value.inner, expand_eq t v h]
    | none => simp [expand, Value.has]
    | _ => simp [holds, holdsFields] at h
  | .resp t u, v, h => by
    cases v with
    | ok v => simp only [holds] at h; simp [expand, Value.fine, Value.inner, expand_eq t v h]
    | err v => simp only [holds] at h; simp [expand, Value.fine, Value.inner, expand_eq u v h]
    | _ => simp [holds, holdsFields] at h
  | .list _ _, v, h => by cases v <;> simp_all [holds, holdsFields, expand, Value.elems]
  | .field n t r, v, h => by
    cases v with
    | tuple fs => rcases fs with _ | ⟨⟨m, x⟩, fs⟩
                  · simp [holds_tuple, holdsFields] at h
                  · simp only [holds_tuple, holdsFields, Bool.and_eq_true, decide_eq_true_eq] at h
                    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
                    have e := fields_eq r fs h2 [(n, x)]
                    simp only [List.length_singleton, List.singleton_append] at e
                    simp only [expand, e]
                    simp [Value.part, expand_eq t x h1]
    | _ => simp [holds] at h
  | .nil, v, h => by
    cases v with
    | tuple fs => cases fs <;> simp_all [holds, holdsFields, expand]
    | _ => simp [holds] at h
theorem fields_eq : ∀ (t : Shape) (fs : List (String × Value)), t.holdsFields fs = true → ∀ pre : List (String × Value),
    t.fields pre.length (.tuple (pre ++ fs)) = fs
  | .field n t r, fs, h, pre => by
    rcases fs with _ | ⟨⟨m, x⟩, fs⟩
    · simp [holdsFields] at h
    · simp only [holdsFields, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      have e := fields_eq r fs h2 (pre ++ [(n, x)])
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at e
      simp only [fields, e]
      simp [Value.part, expand_eq t x h1]
  | .nil, fs, h, _ => by cases fs <;> simp_all [holdsFields, fields]
  | .uint, fs, h, _ | .int, fs, h, _ | .bool, fs, h, _ | .principal, fs, h, _ | .trait _, fs, h, _ | .buff _, fs, h, _ | .ascii _, fs, h, _
  | .utf8 _, fs, h, _ | .opt _, fs, h, _ | .resp _ _, fs, h, _ | .list _ _, fs, h, _ => by simp [holdsFields] at h
end

/-- `k` for each value of the type. -/
def each : Shape → (Value → Prop) → Prop
  | .uint, k => ∀ n : Nat, k (.uint n)
  | .int, k => ∀ n : Int, k (.int n)
  | .bool, k => ∀ b : Bool, k (.bool b)
  | .principal, k => ∀ p : Principal, k (.principal p)
  | t, k => ∀ v : Value, t.holds (t.expand v) = true → k (t.expand v)

theorem each_use {t : Shape} {k : Value → Prop} (h : t.each k) {v : Value} (hv : t.holds v = true) : k v := by
  cases t with
  | uint => obtain ⟨n, rfl⟩ := holds_uint.1 hv; exact h n
  | int => obtain ⟨n, rfl⟩ := holds_int.1 hv; exact h n
  | bool => obtain ⟨n, rfl⟩ := holds_bool.1 hv; exact h n
  | principal => obtain ⟨n, rfl⟩ := holds_principal.1 hv; exact h n
  | _ => exact expand_eq _ v hv ▸ h v ((expand_eq _ v hv).symm ▸ hv)
end Shape

/-- `k` for each way to give arguments of these types to parameters with these names. -/
def forArgs : List String → List Shape → (List (String × Value) → Prop) → Prop
  | [], _, k => k []
  | n :: ns, t :: ts, k => t.each fun v => forArgs ns ts fun env => k ((n, v) :: env)
  | n :: ns, [], k => ∀ v : Value, forArgs ns [] fun env => k ((n, v) :: env)

theorem forArgs_use : ∀ {ns : List String} {ts : List Shape} {k : List (String × Value) → Prop}, forArgs ns ts k → ∀ {vs env}, bindParams ns vs = some env →
    takes ts vs = true → k env
  | [], _, _, h, [], _, hb, _ => by cases hb; exact h
  | [], _, _, _, _ :: _, _, hb, _ => by cases hb
  | _ :: _, _, _, _, [], _, hb, _ => by cases hb
  | n :: ns, t :: ts, k, h, v :: vs, env, hb, ht => by
    simp only [bindParams, Option.map_eq_some_iff] at hb
    obtain ⟨env, hb, rfl⟩ := hb
    simp only [takes, Bool.and_eq_true] at ht
    exact forArgs_use (k := fun env => k ((n, v) :: env)) (Shape.each_use h ht.1) hb ht.2
  | n :: ns, [], k, h, v :: vs, env, hb, ht => by
    simp only [bindParams, Option.map_eq_some_iff] at hb
    obtain ⟨env, hb, rfl⟩ := hb
    exact forArgs_use (k := fun env => k ((n, v) :: env)) (h v) hb rfl

/-- A call keeps `P` if it does for each way to give it arguments of its types. -/
theorem openCall_then {W : World} {h : Caller} {inter : Bool} {ctx : Ctx} {p : Principal} {f : String} {args : List Value} {s : State} {P : State → Prop} {fd : FnDef}
    (hf : W.find p f = some fd) (hk : forArgs fd.params fd.types fun env => (closeCall fd.kind s (eval ⟨h, W.fit⟩ (callee inter ctx p) env fd.body s)).Then P) :
    (openCall W h inter ctx p f args s).Then P := by
  unfold openCall; rw [hf]; dsimp only
  repeat' first | trivial | split
  exact forArgs_use hk ‹_› ‹_›

/-! ## What storage holds, in parts -/

namespace State
def varOf (s : State) (c : Principal) (n : String) : Value := (s.var c n).getD .none
def hasMap (s : State) (c : Principal) (n : String) (k : Value) : Bool := (s.map c n k).isSome
def mapOf (s : State) (c : Principal) (n : String) (k : Value) : Value := (s.map c n k).getD .none
def hasNft (s : State) (c : Principal) (n : String) (k : Value) : Bool := (s.nft c n k).isSome
def nftOf (s : State) (c : Principal) (n : String) (k : Value) : Principal := (s.nft c n k).getD (.standard 0)

variable (s u : State) (c c' p p' : Principal) (n n' t : String) (v k k' i : Value) (ov : Option Value) (o : Option Principal) (a : Nat)

@[clar_state] theorem varOf_setVar : (s.setVar c n v).varOf c' n' = if c' = c ∧ n' = n then v else s.varOf c' n' := by
  simp only [varOf, setVar]; split <;> rfl
@[clar_state] theorem hasMap_setMap : (s.setMap c n k ov).hasMap c' n' k' = if c' = c ∧ n' = n ∧ k' = k then ov.isSome else s.hasMap c' n' k' := by
  simp only [hasMap, setMap]; split <;> rfl
@[clar_state] theorem mapOf_setMap : (s.setMap c n k ov).mapOf c' n' k' = if c' = c ∧ n' = n ∧ k' = k then ov.getD .none else s.mapOf c' n' k' := by
  simp only [mapOf, setMap]; split <;> rfl
@[clar_state] theorem hasNft_setNft : (s.setNft c n k o).hasNft c' n' k' = if c' = c ∧ n' = n ∧ k' = k then o.isSome else s.hasNft c' n' k' := by
  simp only [hasNft, setNft]; split <;> rfl
@[clar_state] theorem nftOf_setNft : (s.setNft c n k o).nftOf c' n' k' = if c' = c ∧ n' = n ∧ k' = k then o.getD (.standard 0) else s.nftOf c' n' k' := by
  simp only [nftOf, setNft]; split <;> rfl

@[clar_state] theorem parts_setVar : (s.setVar c n v).hasMap = s.hasMap ∧ (s.setVar c n v).mapOf = s.mapOf ∧ (s.setVar c n v).hasNft = s.hasNft ∧ (s.setVar c n v).nftOf = s.nftOf := ⟨rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_setMap : (s.setMap c n k ov).varOf = s.varOf ∧ (s.setMap c n k ov).hasNft = s.hasNft ∧ (s.setMap c n k ov).nftOf = s.nftOf := ⟨rfl, rfl, rfl⟩
@[clar_state] theorem parts_setNft : (s.setNft c n k o).varOf = s.varOf ∧ (s.setNft c n k o).hasMap = s.hasMap ∧ (s.setNft c n k o).mapOf = s.mapOf := ⟨rfl, rfl, rfl⟩
/-- These states have the same variables, maps and NFTs. -/
abbrev SameParts (s t : State) : Prop := t.varOf = s.varOf ∧ t.hasMap = s.hasMap ∧ t.mapOf = s.mapOf ∧ t.hasNft = s.hasNft ∧ t.nftOf = s.nftOf
@[clar_state] theorem parts_setFt : SameParts s (s.setFt c t p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_setSupply : SameParts s (s.setSupply c t a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_setStx : SameParts s (s.setStx p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_setStxSupply : SameParts s (s.setStxSupply a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_move : SameParts s (s.move p c t a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_moveNft : SameParts s (s.moveNft p c t i) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_moveStx : SameParts s (s.moveStx p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_log : SameParts s (s.log v) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_clearMoved : SameParts s s.clearMoved := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state] theorem parts_addMoved : SameParts s (s.addMoved u) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- None of these writes changes the blocks. -/
abbrev SameBlocks (s t : State) : Prop := t.time = s.time ∧ t.height = s.height ∧ t.burnHeight = s.burnHeight ∧ t.tenureHeight = s.tenureHeight ∧ t.chain = s.chain
@[clar_state, clar_auto] theorem blocks_setVar : SameBlocks s (s.setVar c n v) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setMap : SameBlocks s (s.setMap c n k ov) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setNft : SameBlocks s (s.setNft c n k o) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setFt : SameBlocks s (s.setFt c t p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setSupply : SameBlocks s (s.setSupply c t a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setStx : SameBlocks s (s.setStx p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_setStxSupply : SameBlocks s (s.setStxSupply a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_move : SameBlocks s (s.move p c t a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_moveNft : SameBlocks s (s.moveNft p c t i) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_moveStx : SameBlocks s (s.moveStx p a) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_log : SameBlocks s (s.log v) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_clearMoved : SameBlocks s (s.clearMoved) := ⟨rfl, rfl, rfl, rfl, rfl⟩
@[clar_state, clar_auto] theorem blocks_addMoved : SameBlocks s (s.addMoved u) := ⟨rfl, rfl, rfl, rfl, rfl⟩
end State

theorem World.varType_append {w o : World} {p : Principal} {n : String} {t : Shape} (h : w.varType p n = some t) : (w ++ o).varType p n = some t := by
  induction w with
  | nil => cases h
  | cons c w ih =>
    simp only [World.varType, List.cons_append, World.contract] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]; exact h
    · rw [ite_eq_right e]; exact ih h

namespace World.Typed
variable {w : World} {s : State} (h : w.Typed s)
include h
theorem read_var {p : Principal} {n : String} {t : Shape} (ht : w.varType p n = some t) : s.var p n = some (t.expand (s.varOf p n)) := by
  obtain ⟨v, hv⟩ := h.set p n t ht
  rw [State.varOf, hv, Option.getD_some, Shape.expand_eq _ _ (h.vars p n t v ht hv)]
theorem read_map {p : Principal} {n : String} {t u : Shape} (ht : w.mapType p n = some (t, u)) (k : Value) :
    s.map p n k = if s.hasMap p n k = true then some (u.expand (s.mapOf p n k)) else none := by
  cases hv : s.map p n k with
  | none => simp [State.hasMap, hv]
  | some v => simp [State.hasMap, State.mapOf, hv, Shape.expand_eq _ _ (h.maps p n t u k v ht hv).2]
theorem setVar' {p : Principal} {n : String} {v : Value} {t : Shape} (ht : w.varType p n = some t) (hv : t.holds v = true) : w.Typed (s.setVar p n v) :=
  h.setVar fun t' ht' => by cases ht.symm.trans ht'; exact hv
theorem setMap' {p : Principal} {n : String} {k : Value} {o : Option Value} {t u : Shape} (ht : w.mapType p n = some (t, u))
    (hv : ∀ v, o = some v → t.holds k = true ∧ u.holds v = true) : w.Typed (s.setMap p n k o) :=
  h.setMap fun t' u' v ht' ho => by cases ht.symm.trans ht'; exact hv v ho
theorem setNft' {p : Principal} {n : String} {i : Value} {o : Option Principal} {t : Shape} (ht : w.nftType p n = some t)
    (hv : ∀ q, o = some q → t.holds i = true) : w.Typed (s.setNft p n i o) :=
  h.setNft fun t' q ht' ho => by cases ht.symm.trans ht'; exact hv q ho
/-- What is read has the declared type, in parts. -/
theorem fact_var {p : Principal} {n : String} {t : Shape} (ht : w.varType p n = some t) : t.holds (t.expand (s.varOf p n)) = true := by
  obtain ⟨v, hv⟩ := h.set p n t ht
  have := h.vars p n t v ht hv
  rw [State.varOf, hv, Option.getD_some, Shape.expand_eq _ _ this]; exact this
theorem fact_map {p : Principal} {n : String} {t u : Shape} (ht : w.mapType p n = some (t, u)) (k : Value) (hm : s.hasMap p n k = true) :
    u.holds (u.expand (s.mapOf p n k)) = true := by
  cases hv : s.map p n k with
  | none => simp [State.hasMap, hv] at hm
  | some v => have := (h.maps p n t u k v ht hv).2; simp only [State.mapOf, hv, Option.getD_some, Shape.expand_eq _ _ this]; exact this
end World.Typed
theorem State.read_nft (s : State) (p : Principal) (n : String) (k : Value) : s.nft p n k = if s.hasNft p n k = true then some (s.nftOf p n k) else none := by
  cases hv : s.nft p n k <;> simp [State.hasNft, State.nftOf, hv]

end Clarity
