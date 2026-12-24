import Clarity.Invariant

/-!
# Storage holds values of its declared types

The VM checks each value that a contract stores against the type it declared, and so does the model. So in a world that uses its storage
as declared (`World.asDeclared`, which `clarity_world w` proves as `w.declared`), no transaction can store anything else: `World.Typed.transact`. It holds
once the contracts are deployed (`World.typed_deployed`), so a theorem can assume it.

`World.Typed.var` and `World.Fits.map` say what that means for one variable or map entry. `clar_typed` turns it into the value's
parts: a `uint` is `.uint n` for some `n`, and a tuple has just its fields.
-/
namespace Clarity

/-- What is in storage has its declared type. -/
structure World.Fits (w : World) (s : State) : Prop where
  vars : ∀ p n t v, w.varType p n = some t → s.var p n = some v → t.holds v = true
  maps : ∀ p n t u k v, w.mapType p n = some (t, u) → s.map p n k = some v → t.holds k = true ∧ u.holds v = true
  nfts : ∀ p n t i o, w.nftType p n = some t → s.nft p n i = some o → t.holds i = true

/-- The same, and every data variable is set. -/
structure World.Typed (w : World) (s : State) : Prop extends w.Fits s where
  set : ∀ p n t, w.varType p n = some t → ∃ v, s.var p n = some v

namespace World
variable {w : World} {s t : State}

theorem Typed.var (h : w.Typed s) (p : Principal) (n : String) {t : Shape} (ht : w.varType p n = some t) :
    ∃ v, s.var p n = some v ∧ t.holds v = true :=
  let ⟨v, hv⟩ := h.set p n t ht; ⟨v, hv, h.vars p n t v ht hv⟩

theorem Fits.map (h : w.Fits s) (p : Principal) (n : String) {t u : Shape} (ht : w.mapType p n = some (t, u)) (k : Value) :
    s.map p n k = none ∨ ∃ v, s.map p n k = some v ∧ u.holds v = true := by
  cases hk : s.map p n k with
  | none => exact .inl rfl
  | some v => exact .inr ⟨v, rfl, (h.maps p n t u k v ht hk).2⟩

theorem Fits.congr (h : w.Fits s) (h1 : t.var = s.var) (h2 : t.map = s.map) (h3 : t.nft = s.nft) : w.Fits t :=
  ⟨by rw [h1]; exact h.vars, by rw [h2]; exact h.maps, by rw [h3]; exact h.nfts⟩
theorem Typed.congr (h : w.Typed s) (h1 : t.var = s.var) (h2 : t.map = s.map) (h3 : t.nft = s.nft) : w.Typed t :=
  ⟨h.toFits.congr h1 h2 h3, by rw [h1]; exact h.set⟩

theorem Fits.setVar (h : w.Fits s) {p : Principal} {n : String} {v : Value} (hv : ∀ t, w.varType p n = some t → t.holds v = true) :
    w.Fits (s.setVar p n v) := by
  refine ⟨fun p' n' t v' ht hv' => ?_, h.maps, h.nfts⟩
  simp only [State.setVar] at hv'
  split at hv'
  · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases hv'; exact hv t ht
  · exact h.vars p' n' t v' ht hv'
theorem Typed.setVar (h : w.Typed s) {p : Principal} {n : String} {v : Value} (hv : ∀ t, w.varType p n = some t → t.holds v = true) :
    w.Typed (s.setVar p n v) := by
  refine ⟨h.toFits.setVar hv, fun p' n' t ht => ?_⟩
  simp only [State.setVar]; split
  · exact ⟨v, rfl⟩
  · exact h.set p' n' t ht

theorem Fits.setMap (h : w.Fits s) {p : Principal} {n : String} {k : Value} {o : Option Value}
    (hv : ∀ t u v, w.mapType p n = some (t, u) → o = some v → t.holds k = true ∧ u.holds v = true) : w.Fits (s.setMap p n k o) := by
  refine ⟨h.vars, fun p' n' t u k' v' ht hv' => ?_, h.nfts⟩
  simp only [State.setMap] at hv'
  split at hv'
  · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact hv t u v' ht hv'
  · exact h.maps p' n' t u k' v' ht hv'

theorem Fits.setNft (h : w.Fits s) {p : Principal} {n : String} {i : Value} {o : Option Principal}
    (hv : ∀ t q, w.nftType p n = some t → o = some q → t.holds i = true) : w.Fits (s.setNft p n i o) := by
  refine ⟨h.vars, h.maps, fun p' n' t i' q ht hq => ?_⟩
  simp only [State.setNft] at hq
  split at hq
  · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact hv t q ht hq
  · exact h.nfts p' n' t i' q ht hq

theorem Typed.setMap (h : w.Typed s) {p : Principal} {n : String} {k : Value} {o : Option Value}
    (hv : ∀ t u v, w.mapType p n = some (t, u) → o = some v → t.holds k = true ∧ u.holds v = true) : w.Typed (s.setMap p n k o) :=
  ⟨h.toFits.setMap hv, h.set⟩
theorem Typed.setNft (h : w.Typed s) {p : Principal} {n : String} {i : Value} {o : Option Principal}
    (hv : ∀ t q, w.nftType p n = some t → o = some q → t.holds i = true) : w.Typed (s.setNft p n i o) :=
  ⟨h.toFits.setNft hv, h.set⟩

theorem fits_kept (w : World) : KeptIf w.opAsDeclared w.Fits where
  clear _ h := h.congr rfl rfl rfl
  add _ _ h := h.congr rfl rfl rfl
  op ctx o vs s hq h := by
    by_cases hw : ∀ c ∈ o.writes ctx.self, ¬(∃ p n, c = .var p n) ∧ ¬(∃ p n, c = .map p n) ∧ ¬∃ p n, c = .nft p n
    · -- no typed storage is written
      refine (evalOp_leaves (.changedOnly (o.writes ctx.self)) (fun _ => id) .refl).imp fun t ht => h.congr ?_ ?_ ?_
      · funext c n; exact ht.var c n fun hc => (hw _ hc).1 ⟨_, _, rfl⟩
      · funext c n; exact ht.map c n fun hc => (hw _ hc).2.1 ⟨_, _, rfl⟩
      · funext c n; exact ht.nft c n fun hc => (hw _ hc).2.2 ⟨_, _, rfl⟩
    · cases o
      case varSet n t =>
        simp only [opAsDeclared, decide_eq_true_eq] at hq
        unfold evalOp; split <;> try trivial
        rename_i e; cases e
        split
        · exact h.setVar fun t' ht => by rw [hq] at ht; cases ht; assumption
        · exact h
      case mapSet n k v | mapInsert n k v =>
        simp only [opAsDeclared, decide_eq_true_eq] at hq
        unfold evalOp; split <;> try trivial
        rename_i e; cases e
        split
        · rename_i hh
          first
          | exact h.setMap fun t' u' v' ht hv => by rw [hq] at ht; cases ht; cases hv; exact hh
          | (split
             · exact h
             · exact h.setMap fun t' u' v' ht hv => by rw [hq] at ht; cases ht; cases hv; exact hh)
        · exact h
      case mapDelete n k =>
        unfold evalOp; split <;> try trivial
        split
        · split
          · exact h.setMap fun _ _ _ _ hv => by cases hv
          · exact h
        · exact h
      case nftMint n t | nftTransfer n t =>
        simp only [opAsDeclared, decide_eq_true_eq] at hq
        unfold evalOp; split <;> try trivial
        rename_i e; cases e
        split
        · rename_i hh
          repeat' split
          all_goals first
            | exact h
            | exact h.setNft fun t' _ ht _ => by rw [hq] at ht; cases ht; exact hh
            | exact (h.setNft fun t' _ ht _ => by rw [hq] at ht; cases ht; exact hh).congr rfl rfl rfl
        · exact h
      case nftBurn n t =>
        unfold evalOp; split <;> try trivial
        repeat' split
        all_goals first
          | exact h
          | exact (h.setNft fun _ _ _ hv => by cases hv).congr rfl rfl rfl
      all_goals
        refine absurd (fun c hc => ?_) hw
        first
          | (simp only [Op.writes, List.not_mem_nil] at hc; done)
          | (simp only [Op.writes, List.mem_singleton] at hc; subst hc; simp)
          | (simp only [Op.writes, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp)

/-- These variables are set. Nothing ever unsets one. -/
def Sets (l : List (Principal × String)) (s : State) : Prop := ∀ x ∈ l, ∃ v, s.var x.1 x.2 = some v

theorem Sets.setVar {l : List (Principal × String)} (h : Sets l s) (p : Principal) (n : String) (v : Value) : Sets l (s.setVar p n v) := by
  intro x hx
  simp only [State.setVar]; split
  · exact ⟨v, rfl⟩
  · exact h x hx

theorem sets_kept (l : List (Principal × String)) : Kept (Sets l) where
  clear _ h := h
  add _ _ h := h
  var _ _ _ _ h := h.setVar _ _ _
  op ctx o vs s h := by
    by_cases hw : ∀ c ∈ o.writes ctx.self, ¬∃ p n, c = .var p n
    · refine (evalOp_leaves (.changedOnly (o.writes ctx.self)) (fun _ => id) .refl).imp fun t ht x hx => ?_
      rw [ht.var _ _ fun hc => hw _ hc ⟨_, _, rfl⟩]; exact h x hx
    · cases o
      case varSet n t =>
        unfold evalOp; split <;> try trivial
        rename_i e; cases e
        split
        · exact h.setVar _ _ _
        · exact h
      all_goals
        refine absurd (fun c hc => ?_) hw
        first
          | (simp only [Op.writes, List.not_mem_nil] at hc; done)
          | (simp only [Op.writes, List.mem_singleton] at hc; subst hc; simp)
          | (simp only [Op.writes, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp)

theorem typed_kept (w : World) : KeptIf w.opAsDeclared w.Typed where
  clear _ h := h.congr rfl rfl rfl
  add _ _ h := h.congr rfl rfl rfl
  op ctx o vs s hq h := by
    have h1 := (fits_kept w).op ctx o vs s hq h.toFits
    have h2 (p n) (t : Shape) (ht : w.varType p n = some t) : (evalOp ctx o vs s).Leaves (Sets [(p, n)]) :=
      (sets_kept _).op ctx o vs s fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h.set p n t ht
    revert h1 h2
    cases evalOp ctx o vs s <;> intro h1 h2 <;> first
      | exact ⟨h1, fun p n t ht => h2 p n t ht _ (.head _)⟩
      | trivial

section
variable (hw : w.asDeclared = true)
include hw

theorem asDeclared.ops : w.allOps w.opAsDeclared = true := by
  simp only [asDeclared, Bool.and_eq_true] at hw; exact hw.1.1

/-- **No call can put a value of another type into storage**, whoever makes it, with any arguments, and however it ends. -/
theorem Typed.call (h : w.Typed s) (d : Nat) (ctx : Ctx) (p : Principal) (f : String) (args : List Value) :
    (callN w d true ctx p f args s).Leaves w.Typed :=
  callN_keepsIf (typed_kept w) (asDeclared.ops hw) d _ _ _ _ _ s (.inl rfl) h

/-- Nor can a transaction. -/
theorem Typed.transact (h : w.Typed s) (d : Nat) (sender p : Principal) (f : String) (args : List Value) :
    w.Typed ((Clarity.transact w d sender p f args s).result s).2 := transact_keepsIf (typed_kept w) (asDeclared.ops hw) h

theorem contract_mem {c : Contract} (hc : c ∈ w) : w.contract c.id = some c := by
  simp only [asDeclared, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hn := hw.1.2
  clear hw
  induction w with
  | nil => cases hc
  | cons a w ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [contract]
    · simp only [contract, ite_eq_right (hn.1 c hc)]; exact ih hc hn.2

theorem asDeclared.init {c : Contract} (hc : c ∈ w) : ∀ x ∈ c.init, x.2.all (w.opAsDeclared c.id) = true := by
  simp only [asDeclared, Bool.and_eq_true] at hw
  have := List.all_eq_true.1 hw.2 c hc
  simp only [Bool.and_eq_true] at this
  exact List.all_eq_true.1 this.1

/-- Deploying a contract of the world stores only values of their declared types. -/
theorem Fits.deploy (h : w.Fits s) (d : Nat) {c : Contract} (hc : c ∈ w) : (Clarity.deploy w d c s).Leaves w.Fits :=
  deploy_keepsIf (fits_kept w) (asDeclared.ops hw) (asDeclared.init hw hc) (fun s n v hv h => h.setVar fun t ht => by
    rw [varType, contract_mem hw hc] at ht
    simp only [Option.bind_some] at ht
    rw [ht] at hv; exact hv) h
end

/-- Deploy these contracts, one after the other. -/
def deployAll (w : World) (d : Nat) : List Contract → State → Out Unit
  | [], s => .ok () s
  | c :: cs, s => (deploy w d c s).bind fun _ s => deployAll w d cs s

theorem go_sets {d : Nat} {c : Contract} : ∀ {xs : List (Option String × Expr)} {s t : State}, deploy.go w d c xs s = .ok () t →
    ∀ n, (∃ x ∈ xs, x.1 = some n) → ∃ v, t.var c.id n = some v
  | [], _, _, _, _, ⟨_, hx, _⟩ => by cases hx
  | (m, e) :: xs, s, t, h, n, ⟨x, hx, hn⟩ => by
    simp only [deploy.go] at h
    generalize eval _ _ _ e s = r at h
    cases r with
    | ok v u =>
      simp only [Out.bind] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · simp only at hn; subst hn
        simp only at h
        split at h
        · have := deployGo_keeps (sets_kept [(c.id, n)]) (w := w) (d := d) (c := c) xs (u.setVar c.id n v)
            (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨v, by simp [State.setVar]⟩)
          rw [h] at this
          exact this _ (.head _)
        · cases h
      · cases m with
        | none => exact go_sets h n ⟨x, hx', hn⟩
        | some m =>
          simp only at h
          split at h
          · exact go_sets h n ⟨x, hx', hn⟩
          · cases h
    | _ => simp [Out.bind] at h

theorem deploy_sets {d : Nat} {c : Contract} (h : deploy w d c s = .ok () t) {n : String} (hn : ∃ x ∈ c.init, x.1 = some n) :
    ∃ v, t.var c.id n = some v := by
  unfold deploy at h
  cases hg : deploy.go w d c c.init s with
  | ok u r => rw [hg] at h; cases h; exact go_sets hg n hn
  | _ => rw [hg] at h; cases h

theorem deployAll_typed (hw : w.asDeclared = true) {d : Nat} : ∀ {cs : List Contract} {s t : State}, (∀ c ∈ cs, c ∈ w) → w.Fits s →
    deployAll w d cs s = .ok () t → w.Fits t ∧ (∀ l, Sets l s → Sets l t) ∧ ∀ c ∈ cs, ∀ n, (∃ x ∈ c.init, x.1 = some n) → ∃ v, t.var c.id n = some v
  | [], _, _, _, h, e => by cases e; exact ⟨h, fun _ => id, fun _ hc => by cases hc⟩
  | c :: cs, s, t, hc, h, e => by
    simp only [deployAll] at e
    have h1 := h.deploy hw d (hc c (.head _))
    have h2 := fun l hl => deploy_keeps (sets_kept l) (w := w) (d := d) (c := c) (s := s) hl
    cases hd : deploy w d c s with
    | ok a u =>
      rw [hd] at e h1 h2
      have ⟨i1, i2, i3⟩ := deployAll_typed hw (fun x hx => hc x (.tail _ hx)) h1 e
      refine ⟨i1, fun l hl => i2 l (h2 l hl), fun x hx n hn => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact i2 [(x.id, n)] (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact deploy_sets hd hn) _ (.head _)
      · exact i3 x hx n hn
    | _ => rw [hd] at e; cases e

theorem contract_some {p : Principal} {c : Contract} : ∀ {w : World}, w.contract p = some c → c ∈ w ∧ c.id = p
  | [], h => by cases h
  | a :: w, h => by
    simp only [contract] at h
    split at h
    · cases h; exact ⟨.head _, by simp_all⟩
    · exact ⟨.tail _ (contract_some h).1, (contract_some h).2⟩

/-- **Once all its contracts are deployed, a world's storage has its declared types**, if there was nothing else in it before. -/
theorem typed_deployed (hw : w.asDeclared = true) {d : Nat} (h : w.Fits s) (hd : deployAll w d w s = .ok () t) : w.Typed t := by
  have ⟨h1, _, h3⟩ := deployAll_typed hw (fun _ => id) h hd
  refine ⟨h1, fun p n t ht => ?_⟩
  simp only [varType, Option.bind_eq_some_iff] at ht
  obtain ⟨c, hc, hl⟩ := ht
  obtain ⟨hm, rfl⟩ := contract_some hc
  refine h3 c hm n ?_
  simp only [asDeclared, Bool.and_eq_true] at hw
  have := List.all_eq_true.1 hw.2 c hm
  simp only [Bool.and_eq_true] at this
  simpa using List.all_eq_true.1 this.2 _ (lookup_mem hl)

theorem Fits.empty : w.Fits Parse.emptyState := by
  constructor <;> intros <;> rename_i h <;> cases h

end World

/-- Whatever holds of a call with arguments of the declared types holds of every call, if it holds of one that changes nothing. -/
theorem callN_takes {w : World} {s : State} {P : State → Prop} {d : Nat} {ctx : Ctx} {p : Principal} {f : String} {args : List Value}
    (hs : P s) (h : ∀ fd, w.find p f = some fd → fd.params.length = args.length → takes fd.types args = true →
      (callN w d true ctx p f args s).Leaves P) : (callN w d true ctx p f args s).Leaves P := by
  cases d with
  | zero => rw [callN_zero]; trivial
  | succ d =>
    cases hf : w.find p f with
    | none => rw [callN_succ, hf]; trivial
    | some fd =>
      cases hb : bindParams fd.params args with
      | none =>
        rw [callN_succ, hf]; dsimp only
        split
        · trivial
        · rw [hb]; trivial
      | some env =>
        cases ht : takes fd.types args with
        | true => exact h fd hf (bindParams_length hb) ht
        | false =>
          rw [callN_succ, hf]; dsimp only
          split
          · trivial
          · rw [hb]; simp only [ht, Bool.false_eq_true, ite_false]; exact hs

/-! ## What a value of a type looks like -/
namespace Shape
variable {v : Value}

theorem holds_tuple {t : Shape} {fs : List (String × Value)} : t.holds (.tuple fs) = t.holdsFields fs := by cases t <;> simp [holds]

@[clar_typed] theorem holds_uint : Shape.uint.holds v = true ↔ ∃ n, v = .uint n := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_int : Shape.int.holds v = true ↔ ∃ n, v = .int n := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_bool : Shape.bool.holds v = true ↔ ∃ b, v = .bool b := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_principal : Shape.principal.holds v = true ↔ ∃ p, v = .principal p := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_buff {n : Nat} : (Shape.buff n).holds v = true ↔ ∃ b, v = .buff b ∧ b.length ≤ n := by
  cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_ascii {n : Nat} : (Shape.ascii n).holds v = true ↔ ∃ b, v = .ascii b ∧ b.length ≤ n := by
  cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_utf8 {n : Nat} : (Shape.utf8 n).holds v = true ↔ ∃ b, v = .utf8 b ∧ b.length ≤ n := by
  cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_opt {t : Shape} : (Shape.opt t).holds v = true ↔ v = .none ∨ ∃ x, v = .some x ∧ t.holds x = true := by
  cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_resp {t u : Shape} : (Shape.resp t u).holds v = true ↔
    (∃ x, v = .ok x ∧ t.holds x = true) ∨ ∃ x, v = .err x ∧ u.holds x = true := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_list {n : Nat} {t : Shape} : (Shape.list n t).holds v = true ↔
    ∃ l, v = .list l ∧ l.length ≤ n ∧ t.holdsAll l = true := by cases v <;> simp [holds, holdsFields]
@[clar_typed] theorem holds_field {n : String} {t r : Shape} : (Shape.field n t r).holds v = true ↔
    ∃ x fs, v = .tuple ((n, x) :: fs) ∧ t.holds x = true ∧ r.holds (.tuple fs) = true := by
  cases v with
  | tuple fs => rcases fs with _ | ⟨⟨m, x⟩, fs⟩
                · simp [holds_tuple, holdsFields]
                · simp only [holds_tuple, holdsFields, Bool.and_eq_true, decide_eq_true_eq]
                  constructor
                  · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨x, fs, rfl, h1, h2⟩
                  · rintro ⟨y, gs, e, h1, h2⟩; cases e; exact ⟨⟨rfl, h1⟩, h2⟩
  | _ => simp [holds]
@[clar_typed] theorem holds_nil : Shape.nil.holds v = true ↔ v = .tuple [] := by
  cases v with
  | tuple fs => cases fs <;> simp [holds, holdsFields]
  | _ => simp [holds]
/-- A list of numbers. -/
theorem holdsAll_uint : ∀ {l : List Value}, Shape.uint.holdsAll l = true → ∃ ns : List Nat, l = ns.map .uint
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    simp only [holdsAll, Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ := holds_uint.1 h.1
    obtain ⟨ns, rfl⟩ := holdsAll_uint h.2
    exact ⟨n :: ns, rfl⟩
end Shape

end Clarity
