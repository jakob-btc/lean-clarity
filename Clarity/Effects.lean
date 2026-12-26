import Clarity.Proof
import Clarity.Cells

/-!
# What a function can change

`changesOnly w p f cells` follows the source of `f`, and of everything it calls, looking for a write outside `cells`. If it
finds none, `callN_changesOnly` proves that no call to `f` changes anything else: whoever calls it, with any arguments, in any
state, however it ends. Nothing is run, so one `decide` covers a function that would be long to run symbolically.

It takes both sides of every `if` and `match`, except where constants decide which. So when a function passes a constant to a
helper, only the helper's branch for that constant counts. A call through a trait may reach any function in the world with
that name and number of arguments, but not a contract outside it.
-/
namespace Clarity

/-! ## Why that is enough -/

namespace ChangedOnly
variable {cells : List Cell} {s t u : State}

theorem refl : ChangedOnly cells s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    rfl, rfl, rfl, rfl, rfl⟩

theorem trans (a : ChangedOnly cells s t) (b : ChangedOnly cells t u) : ChangedOnly cells s u where
  var c n h := (b.var c n h).trans (a.var c n h)
  map c n h := (b.map c n h).trans (a.map c n h)
  ft c n h := (b.ft c n h).trans (a.ft c n h)
  supply c n h := (b.supply c n h).trans (a.supply c n h)
  nft c n h := (b.nft c n h).trans (a.nft c n h)
  stx h := (b.stx h).trans (a.stx h)
  stxSupply h := (b.stxSupply h).trans (a.stxSupply h)
  block := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := a.block
    obtain ⟨b1, b2, b3, b4, b5⟩ := b.block
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem mono {cells' : List Cell} (a : ChangedOnly cells s t) (h : ∀ c ∈ cells, c ∈ cells') : ChangedOnly cells' s t :=
  ⟨fun c n hn => a.var c n (hn ∘ h _), fun c n hn => a.map c n (hn ∘ h _), fun c n hn => a.ft c n (hn ∘ h _),
    fun c n hn => a.supply c n (hn ∘ h _), fun c n hn => a.nft c n (hn ∘ h _), fun hn => a.stx (hn ∘ h _),
    fun hn => a.stxSupply (hn ∘ h _), a.block⟩

theorem setVar {c n v} (h : .var c n ∈ cells) : ChangedOnly cells s (s.setVar c n v) :=
  { refl (s := s) with
    var := fun c' n' hn => by
      simp [State.setVar, show ¬(c' = c ∧ n' = n) from fun e => hn (e.1 ▸ e.2 ▸ h)] }
theorem setMap {c n k v} (h : .map c n ∈ cells) : ChangedOnly cells s (s.setMap c n k v) :=
  { refl (s := s) with
    map := fun c' n' hn => funext fun k' => by
      simp [State.setMap, show ¬(c' = c ∧ n' = n ∧ k' = k) from fun e => hn (e.1 ▸ e.2.1 ▸ h)] }
theorem setFt {c n p a} (h : .ft c n ∈ cells) : ChangedOnly cells s (s.setFt c n p a) :=
  { refl (s := s) with
    ft := fun c' n' hn => funext fun p' => by
      simp [State.setFt, show ¬(c' = c ∧ n' = n ∧ p' = p) from fun e => hn (e.1 ▸ e.2.1 ▸ h)] }
theorem setSupply {c n a} (h : .supply c n ∈ cells) : ChangedOnly cells s (s.setSupply c n a) :=
  { refl (s := s) with
    supply := fun c' n' hn => by
      simp [State.setSupply, show ¬(c' = c ∧ n' = n) from fun e => hn (e.1 ▸ e.2 ▸ h)] }
theorem setNft {c n i o} (h : .nft c n ∈ cells) : ChangedOnly cells s (s.setNft c n i o) :=
  { refl (s := s) with
    nft := fun c' n' hn => funext fun i' => by
      simp [State.setNft, show ¬(c' = c ∧ n' = n ∧ i' = i) from fun e => hn (e.1 ▸ e.2.1 ▸ h)] }
theorem setStx {p a} (h : .stx ∈ cells) : ChangedOnly cells s (s.setStx p a) :=
  { refl (s := s) with stx := fun hn => absurd h hn }
theorem setStxSupply {a} (h : .stx ∈ cells) : ChangedOnly cells s (s.setStxSupply a) :=
  { refl (s := s) with stxSupply := fun hn => absurd h hn }

/-- Events and the record of moved tokens don't count as changes. -/
theorem move {o c n a} (h : ChangedOnly cells s t) : ChangedOnly cells s (t.move o c n a) := { h with }
theorem moveNft {o c n i} (h : ChangedOnly cells s t) : ChangedOnly cells s (t.moveNft o c n i) := { h with }
theorem moveStx {o a} (h : ChangedOnly cells s t) : ChangedOnly cells s (t.moveStx o a) := { h with }
theorem log {v} (h : ChangedOnly cells s t) : ChangedOnly cells s (t.log v) := { h with }
theorem clearMoved (h : ChangedOnly cells s t) : ChangedOnly cells s t.clearMoved := { h with }
theorem addMoved {m} (h : ChangedOnly cells s t) : ChangedOnly cells s (t.addMoved m) := { h with }
end ChangedOnly

/-- However a run ends, only `cells` changed since `s`. -/
abbrev Out.Keeps {α : Type} (cells : List Cell) (s : State) (x : Out α) : Prop := x.Leaves (ChangedOnly cells s)

/-- A relation between the states before and after a run that holds if only `cells` changed, and carries over from one step to
the next. -/
structure Tracks (cells : List Cell) (R : State → State → Prop) : Prop where
  only : ∀ {s t}, ChangedOnly cells s t → R s t
  trans : ∀ {s t u}, R s t → R t u → R s u

theorem Tracks.changedOnly (cells : List Cell) : Tracks cells (ChangedOnly cells) := ⟨id, .trans⟩

namespace Tracks
variable {cells : List Cell} {R : State → State → Prop} {s t u : State}
theorem refl (hR : Tracks cells R) : R s s := hR.only .refl
theorem next (hR : Tracks cells R) (h : R s t) (c : ChangedOnly cells t u) : R s u := hR.trans h (hR.only c)
end Tracks

theorem Out.Leaves.imp {α : Type} {P Q : State → Prop} {x : Out α} (h : x.Leaves P) (hi : ∀ s, P s → Q s) : x.Leaves Q := by
  cases x <;> first | exact hi _ h | trivial

theorem Out.Leaves.bind {α β : Type} {P Q : State → Prop} {x : Out α} {f : α → State → Out β} (hx : x.Leaves P)
    (hf : ∀ a t, x = .ok a t → P t → (f a t).Leaves Q) (hi : ∀ s, P s → Q s) : (x.bind f).Leaves Q := by
  cases x <;> first | exact hf _ _ rfl hx | exact hi _ hx | trivial

namespace Out.Leaves
variable {α β : Type} {cells : List Cell} {R : State → State → Prop} {s : State} (hR : Tracks cells R)

theorem step {P : State → Prop} {x : Out α} {f : α → State → Out β} (hx : x.Leaves P)
    (hf : ∀ a t, P t → (f a t).Leaves P) : (x.bind f).Leaves P := hx.bind (fun a t _ => hf a t) fun _ => id

include hR
theorem closeCall {r : Out Value} {k : FnKind} (h : r.Leaves (R s)) : (closeCall k s r).Leaves (R s) := by
  have := hR.refl (s := s)
  cases r with
  | ok v t | ret v t => cases k <;> first
      | exact h
      | exact this
      | (cases v <;> first | exact h | exact this | trivial)
  | abort e t => cases k <;> first | exact h | exact this
  | stuck => trivial

theorem closeAsContract {r : Out Value} {o as t s0} (h : r.Leaves (R s0)) (ht : R s0 t) :
    (closeAsContract o as t r).Leaves (R s0) := by
  cases r <;> simp only [Clarity.closeAsContract] <;> first
    | trivial
    | (split
       · exact hR.next h (.addMoved .refl)
       · split
         · exact ht
         · exact hR.next h (.addMoved .refl))
end Out.Leaves

theorem arith_leaves {P : State → Prop} {o} : ∀ (vs : List Value) (a : Nat) (s : State), P s → (arith o a vs s).Leaves P
  | [], _, _, h => h
  | v :: vs, a, s, h => by
    cases v <;> first
      | trivial
      | (rw [arith]
         refine Out.Leaves.step ?_ fun r t ht => arith_leaves vs r t ht
         cases o <;> simp only [step] <;> first | trivial | ((repeat' split) <;> exact h))

theorem arithInt_leaves {P : State → Prop} {o} : ∀ (vs : List Value) (a : Int) (s : State), P s → (arithInt o a vs s).Leaves P
  | [], _, _, h => h
  | v :: vs, a, s, h => by
    cases v <;> first
      | trivial
      | (rw [arithInt]
         refine Out.Leaves.step ?_ fun r t ht => arithInt_leaves vs r t ht
         cases o <;> simp only [stepInt, fits] <;> first | trivial | ((repeat' split) <;> exact h))

theorem evalOp_leaves {cells : List Cell} {R : State → State → Prop} (hR : Tracks cells R) {ctx : Ctx} {o : Op} {vs : List Value}
    {s0 s : State} (hw : ∀ c ∈ o.writes ctx.self, c ∈ cells) (h : R s0 s) : (evalOp ctx o vs s).Leaves (R s0) := by
  unfold evalOp
  split
  all_goals simp only [Op.writes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  all_goals try (repeat' split)
  all_goals first
    | trivial
    | exact h
    | exact arith_leaves _ _ _ h
    | exact arithInt_leaves _ _ _ h
    | exact hR.next h (.log .refl)
    | exact hR.next h (.setVar hw)
    | exact hR.next h (.setMap hw)
    | exact hR.next h (((ChangedOnly.setFt hw).trans (.setFt hw)).move)
    | exact hR.next h ((ChangedOnly.setSupply hw.2).trans (.setFt hw.1))
    | exact hR.next h (((ChangedOnly.setSupply hw.2).trans (.setFt hw.1)).move)
    | exact hR.next h (.setNft hw)
    | exact hR.next h (ChangedOnly.setNft hw).moveNft
    | exact hR.next h ((ChangedOnly.setStx hw).trans (.setStx hw)).moveStx
    | exact hR.next h ((ChangedOnly.setStx hw).trans (.setStxSupply hw)).moveStx

theorem find_some {w : World} {p : Principal} {f : String} {fd : FnDef} (h : w.find p f = some fd) :
    ∃ c ∈ w, c.id = p ∧ lookup c.fns f = some fd := by
  induction w with
  | nil => simp [World.find] at h
  | cons c w ih =>
    rw [World.find] at h
    split at h
    · exact ⟨c, by simp, by simp_all, h⟩
    · obtain ⟨c', h1, h2⟩ := ih h; exact ⟨c', by simp [h1], h2⟩

/-- What is known is true. -/
def Known.Of (k : Known) (env : List (String × Value)) : Prop := ∀ n v, lookup k n = some (some v) → lookup env n = some v

theorem Known.Of.cons {k : Known} {env n o v} (h : k.Of env) (hv : ∀ x, o = some x → v = x) : Known.Of ((n, o) :: k) ((n, v) :: env) := by
  intro m x
  rw [lookup, lookup]
  split
  · intro e; rw [hv x (by simpa using e)]
  · exact h m x

/-- What is known about the arguments is true. Nothing is claimed about missing ones. -/
def Agree : List (Option Value) → List Value → Prop
  | o :: os, v :: vs => (∀ x, o = some x → v = x) ∧ Agree os vs
  | _, _ => True

theorem Agree.bindParams : ∀ {ps : List String} {os : List (Option Value)} {vs : List Value} {env}, Agree os vs →
    bindParams ps vs = some env → Known.Of (ps.zip os) env
  | [], _, _, _, _, _ => by intro n v h; simp [lookup] at h
  | _ :: _, [], _, _, _, _ => by intro n v h; simp [lookup] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [Clarity.bindParams] at h
  | p :: ps, o :: os, v :: vs, env, ha, h => by
    simp only [Clarity.bindParams, Option.map_eq_some_iff] at h
    obtain ⟨env', h, rfl⟩ := h
    exact (Agree.bindParams ha.2 h).cons ha.1

theorem value_eval {h : Handler} {ctx : Ctx} {k : Known} {env} (hk : k.Of env) : ∀ (e : Expr) (v : Value) (s : State),
    e.value k = some v → eval h ctx env e s = .ok v s
  | .lit _, _, _, hv => by cases hv; rfl
  | .var n, v, s, hv => by
    rw [Expr.value] at hv
    split at hv
    · subst hv; rw [eval, hk n v ‹_›]
    · cases hv
  | .op .isEq [a, b], v, s, hv => by
    rw [Expr.value] at hv
    split at hv
    · rename_i x y ha hb
      cases hv
      rw [eval, evalArgs, value_eval hk a x s ha]
      show ((evalArgs h ctx env [b] s).bind _).bind _ = _
      rw [evalArgs, value_eval hk b y s hb]
      show Out.ok (Value.bool (decide (x = y) && true)) s = _
      rw [Bool.and_true]
    · cases hv
  | .ite c a b, v, s, hv => by
    rw [Expr.value] at hv
    split at hv
    · rw [eval, value_eval hk c _ s ‹_›]; exact value_eval hk a v s hv
    · rw [eval, value_eval hk c _ s ‹_›]; exact value_eval hk b v s hv
    · cases hv

theorem value_ok {h : Handler} {ctx : Ctx} {k : Known} {env} (hk : k.Of env) {e : Expr} {s t : State} {v : Value}
    (he : eval h ctx env e s = .ok v t) : ∀ x, e.value k = some x → v = x := by
  intro x hx
  rw [value_eval hk e x s hx] at he
  cases he; rfl

theorem args_agree {h : Handler} {ctx : Ctx} {k : Known} {env} (hk : k.Of env) : ∀ (es : List Expr) (s t : State)
    (vs : List Value), evalArgs h ctx env es s = .ok vs t → Agree (es.map (·.value k)) vs
  | [], _, _, _, _ => trivial
  | e :: es, s, t, vs, he => by
    rw [evalArgs] at he
    cases h1 : eval h ctx env e s with
    | ok v u =>
      rw [h1] at he
      change (evalArgs h ctx env es u).bind _ = _ at he
      cases h2 : evalArgs h ctx env es u with
      | ok ws u' => rw [h2] at he; cases he; exact ⟨value_ok hk h1, args_agree hk es u _ ws h2⟩
      | _ => rw [h2] at he; cases he
    | _ => rw [h1] at he; cases he

theorem bindParams_length : ∀ {ps : List String} {vs : List Value} {env}, bindParams ps vs = some env → ps.length = vs.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by
    simp only [bindParams, Option.map_eq_some_iff] at h
    obtain ⟨_, h, _⟩ := h
    simp [bindParams_length h]
  | [], _ :: _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h

theorem evalArgs_length {h : Handler} {ctx : Ctx} {env} : ∀ (es : List Expr) (s t : State) (vs : List Value),
    evalArgs h ctx env es s = .ok vs t → vs.length = es.length
  | [], _, _, _, he => by cases he; rfl
  | e :: es, s, t, vs, he => by
    rw [evalArgs] at he
    cases h1 : eval h ctx env e s with
    | ok v u =>
      rw [h1] at he
      change (evalArgs h ctx env es u).bind _ = _ at he
      cases h2 : evalArgs h ctx env es u with
      | ok ws u' => rw [h2] at he; cases he; simp [evalArgs_length es u _ ws h2]
      | _ => rw [h2] at he; cases he
    | _ => rw [h1] at he; cases he

/-- The run is in none of the contracts `avoid`, and acts for none of them. -/
def Ctx.Outside (avoid : List Principal) (ctx : Ctx) : Prop :=
  ctx.sender ∉ avoid ∧ ctx.caller ∉ avoid ∧ ctx.self ∉ avoid

/-- What calls must satisfy: one that `sub` accepts keeps `R`. One to a missing function, or with the wrong number of arguments,
has no answer. -/
def HandlerKeeps (w : World) (avoid : List Principal) (R : State → State → Prop)
    (sub : Principal → String → List (Option Value) → Bool) (h : Caller) : Prop :=
  ∀ inter ctx p f os args s, ctx.Outside avoid →
    (∀ fd, w.find p f = some fd → fd.params.length = args.length → sub p f os = true) → Agree os args →
    inter = true ∨ ctx.self = p → (h inter ctx p f args s).Leaves (R s)

section
variable {w : World} {closed : Bool} {cells : List Cell} {avoid : List Principal} {R : State → State → Prop}
  {sub : Principal → String → List (Option Value) → Bool} {h : Caller} {fit : TraitId → Principal → String → Fit}
  (hR : Tracks cells R) (hh : HandlerKeeps w avoid R sub h) {s0 : State}
include hR hh

theorem HandlerKeeps.from {inter ctx p f os args s} (ho : ctx.Outside avoid)
    (hf : ∀ fd, w.find p f = some fd → fd.params.length = args.length → sub p f os = true) (ha : Agree os args)
    (hi : inter = true ∨ ctx.self = p) (hs : R s0 s) : (h inter ctx p f args s).Leaves (R s0) :=
  (hh inter ctx p f os args s ho hf ha hi).imp fun _ => hR.trans hs

theorem foldVals_leaves {ctx : Ctx} (ho : ctx.Outside avoid) {f : String} (hf : sub ctx.self f [] = true) :
    ∀ (vs : List Value) (a : Value) (s : State), R s0 s → (foldVals h ctx f vs a s).Leaves (R s0)
  | [], _, _, hs => hs
  | _ :: vs, _, _, hs => (hh.from hR ho (fun _ _ _ => hf) trivial (.inr rfl) hs).step fun a t ht => foldVals_leaves ho hf vs a t ht

theorem mapVals_leaves {ctx : Ctx} (ho : ctx.Outside avoid) {f : String} (hf : sub ctx.self f [] = true) :
    ∀ (rows : List (List Value)) (s : State), R s0 s → (mapVals h ctx f rows s).Leaves (R s0)
  | [], _, hs => hs
  | _ :: rows, _, hs => (hh.from hR ho (fun _ _ _ => hf) trivial (.inr rfl) hs).step fun _ t ht =>
      (mapVals_leaves ho hf rows t ht).step fun _ _ hu => hu

theorem filterVals_leaves {ctx : Ctx} (ho : ctx.Outside avoid) {f : String} (hf : sub ctx.self f [] = true) :
    ∀ (vs : List Value) (s : State), R s0 s → (filterVals h ctx f vs s).Leaves (R s0)
  | [], _, hs => hs
  | _ :: vs, _, hs => (hh.from hR ho (fun _ _ _ => hf) trivial (.inr rfl) hs).step fun _ t ht => by
      split
      · exact (filterVals_leaves ho hf vs t ht).step fun _ _ hu => hu
      · trivial

set_option linter.unusedSectionVars false in
mutual
theorem eval_leaves (ctx : Ctx) (ho : ctx.Outside avoid) (k : Known) (env : List (String × Value)) (hk : k.Of env) : ∀ (e : Expr) (s : State),
    e.inside w closed cells sub ctx.self k = true → R s0 s → (eval ⟨h, fit⟩ ctx env e s).Leaves (R s0)
  | .lit _, _, _, hs => hs
  | .var n, s, _, hs => by rw [eval]; split <;> first | exact hs | trivial
  | .let1 n a b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    exact (eval_leaves ctx ho k env hk a s hi.1 hs).bind (Q := R s0) (fun v t he ht =>
      eval_leaves ctx ho _ _ (hk.cons (value_ok hk he)) b t hi.2 ht) fun _ => id
  | .seq a b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    exact (eval_leaves ctx ho k env hk a s hi.1 hs).step fun v t ht => eval_leaves ctx ho k _ hk b t hi.2 ht
  | .ite a b c, s, hi, hs => by
    rw [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.1 hs).bind (Q := R s0) (fun v t he ht => ?_) fun _ => id
    have hv := value_ok hk he
    have hi := hi.2
    split at hi
    · rw [hv _ ‹_›]; exact eval_leaves ctx ho k _ hk b t hi ht
    · rw [hv _ ‹_›]; exact eval_leaves ctx ho k _ hk c t hi ht
    · rw [Bool.and_eq_true] at hi
      split
      · split
        · exact eval_leaves ctx ho k _ hk b t hi.1 ht
        · exact eval_leaves ctx ho k _ hk c t hi.2 ht
      · trivial
  | .ret a, s, hi, hs => by
    simp only [Expr.inside] at hi
    exact (eval_leaves ctx ho k env hk a s hi hs).step fun v t ht => ht
  | .op o es, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hi
    exact (evalArgs_leaves ctx ho k env hk es s hi.2 hs).step fun v t ht => evalOp_leaves hR hi.1 ht
  | .tuple ns es, s, hi, hs => by
    simp only [Expr.inside] at hi
    exact (evalArgs_leaves ctx ho k env hk es s hi hs).step fun v t ht => ht
  | .tryE a, s, hi, hs => by
    simp only [Expr.inside] at hi
    refine (eval_leaves ctx ho k env hk a s hi hs).step fun v t ht => ?_
    split <;> first | exact ht | trivial
  | .unwrapE a b, s, hi, hs | .unwrapErrE a b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.1 hs).step fun v t ht => ?_
    refine (eval_leaves ctx ho k env hk b t hi.2 ht).step fun u t' hu => ?_
    split <;> first | exact hu | trivial
  | .matchOpt a n b c, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.1.1 hs).bind (Q := R s0) (fun v t he ht => ?_) fun _ => id
    have hv := value_ok hk he
    have hb := hi.2
    split
    · split at hb
      · exact absurd (hv _ ‹_›) (by simp)
      · exact eval_leaves ctx ho _ _ (hk.cons (by simp)) b t hb ht
    · exact eval_leaves ctx ho k _ hk c t hi.1.2 ht
    · trivial
  | .matchRes a n b m c, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.1.1 hs).step fun v t ht => ?_
    split <;> first
      | exact eval_leaves ctx ho _ _ (hk.cons (by simp)) b t hi.1.2 ht
      | exact eval_leaves ctx ho _ _ (hk.cons (by simp)) c t hi.2 ht
      | trivial
  | .call f es, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    exact (evalArgs_leaves ctx ho k env hk es s hi.1 hs).bind (Q := R s0) (fun v t he ht =>
      hh.from hR ho (fun _ _ _ => hi.2) (args_agree hk es s t v he) (.inr rfl) ht) fun _ => id
  | .callContract p f es, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    exact (evalArgs_leaves ctx ho k env hk es s hi.1 hs).bind (Q := R s0) (fun v t he ht =>
      hh.from hR ho (fun _ _ _ => hi.2) (args_agree hk es s t v he) (.inl rfl) ht) fun _ => id
  | .callTrait x _ f es, s, hi, hs => by
    rw [Expr.inside, Bool.and_eq_true] at hi
    rw [eval]; split
    · rename_i p hp
      refine (evalArgs_leaves ctx ho k env hk es s hi.1 hs).bind (Q := R s0) (fun v t he ht => ?_) fun _ => id
      split
      · exact ht
      refine Fit.close_leaves _ (hh.from hR ho ?_ (args_agree hk es s t v he) (.inl rfl) ht) ht
      intro fd hf hn
      have hi := hi.2
      split at hi
      · rename_i q hq
        have e := hk x _ hq
        rw [hp] at e
        cases e
        exact hi
      · simp only [Bool.and_eq_true, List.all_eq_true] at hi
        obtain ⟨c, hc, rfl, hl⟩ := find_some hf
        have := hi.2 c hc
        simpa [hl, hn, evalArgs_length es s t v he] using this
    · trivial
  | .asContract ks es b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (evalArgs_leaves ctx ho k env hk es s hi.1 hs).step fun v t ht => ?_
    split
    · exact (eval_leaves { ctx with sender := ctx.self, caller := ctx.self } ⟨ho.2.2, ho.2.2, ho.2.2⟩ k env hk b _ hi.2 (hR.next ht (.clearMoved .refl))).closeAsContract hR ht
    · trivial
  | .restrict o ks es b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk o s hi.1.1 hs).step fun p u hu => (evalArgs_leaves ctx ho k env hk es u hi.1.2 hu).step fun v t ht => ?_
    split
    · exact (eval_leaves ctx ho k env hk b _ hi.2 (hR.next ht (.clearMoved .refl))).closeAsContract hR ht
    · trivial
  | .asSelf b, s, hi, hs => by
    rw [Expr.inside] at hi
    exact eval_leaves { ctx with sender := ctx.self, caller := ctx.self } ⟨ho.2.2, ho.2.2, ho.2.2⟩ k env hk b s hi hs
  | .fold f a b, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.1.2 hs).step fun l t ht => (eval_leaves ctx ho k env hk b t hi.2 ht).step fun i u hu => ?_
    split
    · exact foldVals_leaves hR hh ho hi.1.1 _ _ _ hu
    · trivial
  | .map f es, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (evalArgs_leaves ctx ho k env hk es s hi.2 hs).step fun l t ht => ?_
    split
    · exact (mapVals_leaves hR hh ho hi.1 _ _ ht).step fun _ _ hu => hu
    · trivial
  | .filter f a, s, hi, hs => by
    simp only [Expr.inside, Bool.and_eq_true] at hi
    refine (eval_leaves ctx ho k env hk a s hi.2 hs).step fun l t ht => ?_
    split
    · exact (filterVals_leaves hR hh ho hi.1 _ _ ht).step fun _ _ hu => hu
    · trivial
theorem evalArgs_leaves (ctx : Ctx) (ho : ctx.Outside avoid) (k : Known) (env : List (String × Value)) (hk : k.Of env) : ∀ (es : List Expr) (s : State),
    insideAll w closed cells sub ctx.self k es = true → R s0 s → (evalArgs ⟨h, fit⟩ ctx env es s).Leaves (R s0)
  | [], _, _, hs => hs
  | e :: es, s, hi, hs => by
    simp only [insideAll, Bool.and_eq_true] at hi
    exact (eval_leaves ctx ho k env hk e s hi.1 hs).step fun _ t ht =>
      (evalArgs_leaves ctx ho k env hk es t hi.2 ht).step fun _ _ hu => hu
end
end

/-- Each trusted function keeps `R` when it is called from outside `avoid`. -/
def Limits.Trust (l : Limits) (w : World) (R : State → State → Prop) : Prop :=
  ∀ p f, (p, f) ∈ l.trusted → ∀ d inter ctx args s, ctx.Outside l.avoid → inter = true ∨ ctx.self = p →
    (callN w d inter ctx p f args s).Leaves (R s)

unseal callN in
theorem callN_leaves {w : World} {l : Limits} {R : State → State → Prop} (hR : Tracks l.cells R) (ht : l.Trust w R) :
    ∀ n d, HandlerKeeps w l.avoid R (callInside w l n) (callN w d)
  | _, 0 => fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  | n, d + 1 => fun inter ctx p f os args s ho hf ha hi => by
    by_cases htr : (p, f) ∈ l.trusted
    · exact ht p f htr (d + 1) inter ctx args s ho hi
    show Out.Leaves (R s) (match w.find p f with | none => _ | some fd => _)
    split
    · trivial
    · rename_i fd hfd
      split
      · trivial
      · split
        · trivial
        · rename_i env henv
          split
          case isFalse => exact hR.refl
          have hb := hf fd hfd (bindParams_length henv)
          cases n with
          | zero => exact absurd hb Bool.false_ne_true
          | succ n =>
            simp only [callInside, hfd, List.contains_iff_mem, htr, Bool.or_eq_true, false_and, false_or, Bool.and_eq_true,
              Bool.not_eq_true', ← Bool.not_eq_true] at hb
            have hself : (callee inter ctx p).self = p := by
              unfold callee; split
              · rfl
              · exact hi.resolve_left ‹_›
            have ho' : (callee inter ctx p).Outside l.avoid := by
              refine ⟨?_, ?_, by rw [hself]; exact hb.1⟩ <;> unfold callee <;> split
              · exact ho.1
              · exact ho.1
              · exact ho.2.2
              · exact ho.2.1
            exact (eval_leaves hR (callN_leaves hR ht n d) _ ho' _ _ (ha.bindParams henv) _ _ (by rw [hself]; exact hb.2) hR.refl).closeCall hR

/-- `callN_changesOnly`, also for a check made with `closedWorld := true`. Then it says something only for trait arguments
that name contracts of `w`: for any other the model has no answer, although the chain runs that contract. -/
theorem callN_changesOnly' {w : World} {p : Principal} {f : String} {cells : List Cell} {closedWorld : Bool}
    (h : changesOnly w p f cells closedWorld = true)
    (d : Nat) (ctx : Ctx) (args : List Value) (s : State) : (callN w d true ctx p f args s).Keeps cells s :=
  callN_leaves (l := { cells, closedWorld }) (.changedOnly cells) (fun _ _ h => absurd h (by simp)) 30 d true ctx p f [] args s
    ⟨by simp, by simp, by simp⟩ (fun _ _ _ => h) trivial (.inl rfl)

/-- **A function that passes `changesOnly` changes only those cells**, for every caller, argument and state. -/
theorem callN_changesOnly {w : World} {p : Principal} {f : String} {cells : List Cell} (h : changesOnly w p f cells = true)
    (d : Nat) (ctx : Ctx) (args : List Value) (s : State) : (callN w d true ctx p f args s).Keeps cells s :=
  callN_changesOnly' h d ctx args s

/-- **A function that passes `staysWithin` keeps `R`**, for a caller outside `avoid`, if the trusted functions do and `R` allows
any change to `cells`. -/
theorem callN_staysWithin {w : World} {p : Principal} {f : String} {l : Limits} (h : staysWithin w p f l = true)
    {R : State → State → Prop} (hR : Tracks l.cells R) (ht : l.Trust w R) (d : Nat) (ctx : Ctx) (ho : ctx.Outside l.avoid)
    (args : List Value) (s : State) : (callN w d true ctx p f args s).Leaves (R s) :=
  callN_leaves hR ht 30 d true ctx p f [] args s ho (fun _ _ _ => h) trivial (.inl rfl)

end Clarity
