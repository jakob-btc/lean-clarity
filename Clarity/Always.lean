import Clarity.Typed
import Clarity.Depth

/-!
# What holds after any calls

`Reached w o s` says that `s` is a state that the chain can get to: the contracts `w` were deployed, and then anyone called anything, any
number of times, while time passed. `o` are all other contracts, of which nothing is known. They may call the ones in `w` at any time, also
while one of these waits for them.

`Reached.always` proves a property `I` of all these states from one step at a time: `I` holds after deployment, it only depends on
some `cells` of `w`, time doesn't break it, and neither does any public function of `w`, on its own. For calls to `o` on the way,
a function has to restore `I` first. The proof of a function can then take it that `I` still holds when `o` returns.

`ReachedStx.always` does the same for a property that also depends on the STX of some contracts of `w`, such as that a vault holds what it
has recorded. Others can only raise that balance: STX leaves an account only when it is `tx-sender`. Stacking is what this leaves out, see `ReachedStx`.

`Reached` starts with nothing stored for any contract of `w`. If some of them were on the chain before the others, `Joins` is the deployment of the
new ones, `After` is what comes after it, and `Joins.always` does what `ReachedStx.always` does. `After.rule` compares a state with any later one.

**A run for which the model has no answer (`stuck`) counts as one that changes nothing**, although the VM may go on. `clar_keep` warns where this
happens in a function of `w`.
-/
namespace Clarity

/-- If the run goes on, `P` holds of the state it leaves. After an abort nothing goes on, and the transaction changes nothing. Of a run for
which the model has no answer (`stuck`), this says nothing. -/
def Out.Then {α : Type} (P : State → Prop) : Out α → Prop
  | .ok _ s | .ret _ s => P s
  | .abort _ _ | .stuck _ => True

namespace Out.Then
variable {α β : Type} {P Q : State → Prop}

theorem step {x : Out α} {f : α → State → Out β} (hx : x.Then P) (hf : ∀ a t, P t → (f a t).Then P) : (x.bind f).Then P := by
  cases x <;> first | exact hf _ _ hx | exact hx | trivial
theorem of_leaves {x : Out α} (h : x.Leaves P) : x.Then P := by cases x <;> first | exact h | trivial
theorem imp {x : Out α} (h : x.Then P) (hi : ∀ s, P s → Q s) : x.Then Q := by cases x <;> first | exact hi _ h | trivial
theorem upto {x y : Out α} (h : x.Upto y) (hy : y.Then P) : x.Then P := by
  rcases h with ⟨w, rfl⟩ | rfl
  · trivial
  · exact hy
theorem result {x : Out Value} {s : State} (h : x.Then P) (hs : P s) : P (x.result s).2 := by cases x <;> first | exact h | exact hs

theorem closeCall {r : Out Value} {k : FnKind} {s : State} (h : r.Then P) (hs : P s) : (closeCall k s r).Then P := by
  cases r with
  | ok v t | ret v t => cases k <;> first
      | exact h
      | exact hs
      | (cases v <;> first | exact h | exact hs | trivial)
  | abort | stuck => trivial
theorem close_fit {r : Out Value} {s : State} (k : Fit) (hr : r.Then P) : (k.close r s).Then P := by
  cases k with
  | declared => exact hr
  | differs | unknown => trivial
  | fits t => exact hr.step fun v t ht => by split <;> first | exact ht | trivial
theorem closeAs (hA : ∀ s m, P s → P (s.addMoved m)) {r : Out Value} {o as s} (h : r.Then P) (hs : P s) : (closeAsContract o as s r).Then P := by
  cases r <;> simp only [closeAsContract] <;> first
    | trivial
    | (split
       · first | exact hA _ _ h | trivial
       · split
         · exact hs
         · first | exact hA _ _ h | trivial)
end Out.Then

/-! ## Expressions that can do no harm -/

/-- What an expression may do: the built-ins, the functions of its own contract, those of contracts it names, and those that it calls through a
trait. `act`: whether it may act as its contract. -/
structure Mild where
  op : Op → Bool
  own : String → Bool
  other : Principal → String → Bool
  any : String → Bool
  act : Bool

mutual
def Expr.mild (m : Mild) : Expr → Bool
  | .lit _ | .var _ => true
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b => a.mild m && b.mild m
  | .fold f a b => m.own f && a.mild m && b.mild m
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.mild m && b.mild m && c.mild m
  | .ret a | .tryE a => a.mild m
  | .asSelf a => m.act && a.mild m
  | .filter f a => m.own f && a.mild m
  | .op o es => m.op o && mildAll m es
  | .tuple _ es => mildAll m es
  | .call f es | .map f es => m.own f && mildAll m es
  | .callContract p f es => m.other p f && mildAll m es
  | .callTrait _ _ f es => m.any f && mildAll m es
  | .asContract _ es b => m.act && mildAll m es && b.mild m
  | .restrict o _ es b => o.mild m && mildAll m es && b.mild m
def mildAll (m : Mild) : List Expr → Bool
  | [] => true
  | e :: es => e.mild m && mildAll m es
end

/-- What `m` allows keeps `P`, in the contract `me` and for the senders `who`. -/
structure Mild.Keeps (m : Mild) (me : Principal) (who : Principal → Prop) (h : Caller) (P : State → Prop) : Prop where
  op : ∀ ctx o vs s, ctx.self = me → who ctx.sender → m.op o = true → P s → (evalOp ctx o vs s).Then P
  clear : ∀ s, P s → P s.clearMoved
  add : ∀ s t, P s → P (s.addMoved t)
  own : ∀ ctx f vs s, ctx.self = me → who ctx.sender → m.own f = true → P s → (h false ctx me f vs s).Then P
  other : ∀ ctx p f vs s, ctx.self = me → who ctx.sender → m.other p f = true → P s → (h true ctx p f vs s).Then P
  any : ∀ ctx p f vs s, ctx.self = me → who ctx.sender → m.any f = true → p ≠ me → P s → (h true ctx p f vs s).Then P
  act : m.act = true → who me

section
variable {m : Mild} {me : Principal} {who : Principal → Prop} {h : Caller} {fit : TraitId → Principal → String → Fit} {P : State → Prop} (hm : m.Keeps me who h P)
set_option linter.unusedSectionVars false
include hm

theorem foldVals_then (ctx : Ctx) (hc : ctx.self = me) (hw : who ctx.sender) (f : String) (hf : m.own f = true) : ∀ (vs : List Value) (a : Value) (s : State),
    P s → (foldVals h ctx f vs a s).Then P
  | [], _, _, hs => hs
  | _ :: vs, _, _, hs => (hc ▸ hm.own _ _ _ _ hc hw hf hs).step fun a t ht => foldVals_then ctx hc hw f hf vs a t ht
theorem mapVals_then (ctx : Ctx) (hc : ctx.self = me) (hw : who ctx.sender) (f : String) (hf : m.own f = true) : ∀ (rows : List (List Value)) (s : State),
    P s → (mapVals h ctx f rows s).Then P
  | [], _, hs => hs
  | _ :: rows, _, hs => (hc ▸ hm.own _ _ _ _ hc hw hf hs).step fun _ t ht => (mapVals_then ctx hc hw f hf rows t ht).step fun _ _ hu => hu
theorem filterVals_then (ctx : Ctx) (hc : ctx.self = me) (hw : who ctx.sender) (f : String) (hf : m.own f = true) : ∀ (vs : List Value) (s : State),
    P s → (filterVals h ctx f vs s).Then P
  | [], _, hs => hs
  | _ :: vs, _, hs => (hc ▸ hm.own _ _ _ _ hc hw hf hs).step fun _ t ht => by
      split
      · exact (filterVals_then ctx hc hw f hf vs t ht).step fun _ _ hu => hu
      · trivial

mutual
theorem eval_then (ctx : Ctx) (hc : ctx.self = me) (hw : who ctx.sender) (env : List (String × Value)) : ∀ (e : Expr) (s : State), e.mild m = true → P s →
    (eval ⟨h, fit⟩ ctx env e s).Then P
  | .lit _, _, _, hs => hs
  | .var _, _, _, hs => by rw [eval]; split <;> first | exact hs | trivial
  | .let1 _ a b, s, he, hs | .seq a b, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env a s he.1 hs).step fun _ t ht => eval_then ctx hc hw _ b t he.2 ht
  | .ret a, s, he, hs => (eval_then ctx hc hw env a s he hs).step fun _ _ ht => ht
  | .ite a b c, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env a s he.1.1 hs).step fun _ t ht => by
      split
      · split
        · exact eval_then ctx hc hw env b t he.1.2 ht
        · exact eval_then ctx hc hw env c t he.2 ht
      · trivial
  | .op _ es, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (evalArgs_then ctx hc hw env es s he.2 hs).step fun _ _ ht => hm.op _ _ _ _ hc hw he.1 ht
  | .tuple _ es, s, he, hs => (evalArgs_then ctx hc hw env es s he hs).step fun _ _ ht => ht
  | .tryE a, s, he, hs => (eval_then ctx hc hw env a s he hs).step fun _ _ ht => by split <;> first | exact ht | trivial
  | .unwrapE a b, s, he, hs | .unwrapErrE a b, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env a s he.1 hs).step fun _ t ht => (eval_then ctx hc hw env b t he.2 ht).step fun _ _ hu => by
      split <;> first | exact hu | trivial
  | .matchOpt a _ b c, s, he, hs | .matchRes a _ b _ c, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env a s he.1.1 hs).step fun _ t ht => by
      split <;> first
        | exact eval_then ctx hc hw _ b t he.1.2 ht
        | exact eval_then ctx hc hw _ c t he.2 ht
        | trivial
  | .call _ es, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (evalArgs_then ctx hc hw env es s he.2 hs).step fun _ _ ht => hc ▸ hm.own _ _ _ _ hc hw he.1 ht
  | .callContract _ _ es, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (evalArgs_then ctx hc hw env es s he.2 hs).step fun _ _ ht => hm.other _ _ _ _ _ hc hw he.1 ht
  | .callTrait _ _ _ es, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    rw [eval]; split
    · exact (evalArgs_then ctx hc hw env es s he.2 hs).step fun _ _ ht => by
        split
        · trivial
        · exact Out.Then.close_fit _ (hm.any _ _ _ _ _ hc hw he.1 (hc ▸ ‹_›) ht)
    · trivial
  | .asContract _ es b, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    have hw' : who ctx.self := by rw [hc]; exact hm.act he.1.1
    exact (evalArgs_then ctx hc hw env es s he.1.2 hs).step fun _ t ht => by
      split
      · exact Out.Then.closeAs hm.add (eval_then { ctx with sender := ctx.self, caller := ctx.self } hc hw' env b _ he.2 (hm.clear _ ht)) ht
      · trivial
  | .restrict o _ es b, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env o s he.1.1 hs).step fun _ t ht => (evalArgs_then ctx hc hw env es t he.1.2 ht).step fun _ u hu => by
      split
      · exact Out.Then.closeAs hm.add (eval_then ctx hc hw env b _ he.2 (hm.clear _ hu)) hu
      · trivial
  | .asSelf b, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    have hw' : who ctx.self := by rw [hc]; exact hm.act he.1
    exact eval_then { ctx with sender := ctx.self, caller := ctx.self } hc hw' env b s he.2 hs
  | .fold _ l i, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env l s he.1.2 hs).step fun _ t ht => (eval_then ctx hc hw env i t he.2 ht).step fun _ _ hu => by
      split
      · exact foldVals_then hm ctx hc hw _ he.1.1 _ _ _ hu
      · trivial
  | .map _ ls, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (evalArgs_then ctx hc hw env ls s he.2 hs).step fun _ _ ht => by
      split
      · exact (mapVals_then hm ctx hc hw _ he.1 _ _ ht).step fun _ _ hu => hu
      · trivial
  | .filter _ l, s, he, hs => by
    simp only [Expr.mild, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env l s he.2 hs).step fun _ _ ht => by
      split
      · exact (filterVals_then hm ctx hc hw _ he.1 _ _ ht).step fun _ _ hu => hu
      · trivial
theorem evalArgs_then (ctx : Ctx) (hc : ctx.self = me) (hw : who ctx.sender) (env : List (String × Value)) : ∀ (es : List Expr) (s : State), mildAll m es = true → P s →
    (evalArgs ⟨h, fit⟩ ctx env es s).Then P
  | [], _, _, hs => hs
  | e :: es, s, he, hs => by
    simp only [mildAll, Bool.and_eq_true] at he
    exact (eval_then ctx hc hw env e s he.1 hs).step fun _ t ht => (evalArgs_then ctx hc hw env es t he.2 ht).step fun _ _ hu => hu
end
end

mutual
theorem Expr.all_mono {q r : Op → Bool} (h : ∀ o, q o = true → r o = true) : ∀ e : Expr, e.all q = true → e.all r = true
  | .lit _, _ | .var _, _ => rfl
  | .let1 _ a b, he | .seq a b, he | .unwrapE a b, he | .unwrapErrE a b, he | .fold _ a b, he => by
    simp only [Expr.all, Bool.and_eq_true] at he ⊢; exact ⟨a.all_mono h he.1, b.all_mono h he.2⟩
  | .ite a b c, he | .matchOpt a _ b c, he | .matchRes a _ b _ c, he => by
    simp only [Expr.all, Bool.and_eq_true] at he ⊢; exact ⟨⟨a.all_mono h he.1.1, b.all_mono h he.1.2⟩, c.all_mono h he.2⟩
  | .ret a, he | .tryE a, he | .asSelf a, he | .filter _ a, he => by simp only [Expr.all] at he ⊢; exact a.all_mono h he
  | .op _ es, he => by simp only [Expr.all, Bool.and_eq_true] at he ⊢; exact ⟨h _ he.1, allArgs_mono h es he.2⟩
  | .tuple _ es, he | .call _ es, he | .callContract _ _ es, he | .callTrait _ _ _ es, he | .map _ es, he => by
    simp only [Expr.all] at he ⊢; exact allArgs_mono h es he
  | .asContract _ es b, he => by simp only [Expr.all, Bool.and_eq_true] at he ⊢; exact ⟨allArgs_mono h es he.1, b.all_mono h he.2⟩
  | .restrict o _ es b, he => by
    simp only [Expr.all, Bool.and_eq_true] at he ⊢; exact ⟨⟨o.all_mono h he.1.1, allArgs_mono h es he.1.2⟩, b.all_mono h he.2⟩
theorem allArgs_mono {q r : Op → Bool} (h : ∀ o, q o = true → r o = true) : ∀ es : List Expr, allArgs q es = true → allArgs r es = true
  | [], _ => rfl
  | e :: es, he => by simp only [allArgs, Bool.and_eq_true] at he ⊢; exact ⟨e.all_mono h he.1, allArgs_mono h es he.2⟩
end

/-- One that allows everything. -/
def Mild.all : Mild := ⟨fun _ => true, fun _ => true, fun _ _ => true, fun _ => true, true⟩
mutual
theorem Expr.mild_all : ∀ e : Expr, e.mild .all = true
  | .lit _ | .var _ => rfl
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => by simp [Expr.mild, a.mild_all, b.mild_all]; try rfl
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => by simp [Expr.mild, a.mild_all, b.mild_all, c.mild_all]
  | .ret a | .tryE a | .asSelf a | .filter _ a => by simp [Expr.mild, a.mild_all]; try rfl
  | .op _ es | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => by simp [Expr.mild, mildAll_all es]; try rfl
  | .asContract _ es b => by simp [Expr.mild, mildAll_all es, b.mild_all]; rfl
  | .restrict o _ es b => by simp [Expr.mild, o.mild_all, mildAll_all es, b.mild_all]
theorem mildAll_all : ∀ es : List Expr, mildAll .all es = true
  | [] => rfl
  | e :: es => by simp [mildAll, e.mild_all, mildAll_all es]
end

/-! ## Calls with the others left open -/

/-- A call, with `h` for the calls in it. -/
def openCall (W : World) (h : Caller) : Caller := fun inter ctx p f args s =>
  match W.find p f with
  | none => .stuck (.illTyped "no such function")
  | some fd =>
    if inter = true ∧ fd.kind = .priv then .stuck (.illTyped "private function") else
    match bindParams fd.params args with
    | none => .stuck (.illTyped "argument count")
    | some env =>
      if takes fd.types args = true then closeCall fd.kind s (eval ⟨h, W.fit⟩ (callee inter ctx p) env fd.body s)
      else .abort .check s

/-- Calls that run the contracts `ids`, down to `n` calls deep. All others are up to `base`. -/
def within (W : World) (ids : List Principal) (base : Caller) : Nat → Caller
  | 0 => base
  | n + 1 => fun inter ctx p f args s =>
    if inter = true ∧ p ∉ ids then base inter ctx p f args s else openCall W (within W ids base n) inter ctx p f args s

theorem callN_open (W : World) (d : Nat) : callN W (d + 1) = openCall W (callN W d) := by
  funext inter ctx p f args s; rw [callN_succ]; rfl

theorem openCall_upto {W : World} {h g : Caller} (hh : ∀ i c p f vs s, (h i c p f vs s).Upto (g i c p f vs s)) (i c p f vs s) :
    (openCall W h i c p f vs s).Upto (openCall W g i c p f vs s) := by
  unfold openCall
  repeat' first | exact .rfl | split
  exact closeCall_upto (eval_upto hh ..)

theorem callN_upto_le (W : World) {d e : Nat} (h : d ≤ e) (i c p f vs s) : (callN W d i c p f vs s).Upto (callN W e i c p f vs s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact callN_upto W d k i c p f vs s

theorem within_upto (W : World) (ids : List Principal) (D : Nat) : ∀ (n d : Nat), d ≤ D → ∀ i c p f vs s,
    (callN W d i c p f vs s).Upto (within W ids (callN W D) n i c p f vs s)
  | 0, d, hd, i, c, p, f, vs, s => callN_upto_le W hd ..
  | n + 1, d, hd, i, c, p, f, vs, s => by
    unfold within; split
    · exact callN_upto_le W hd ..
    · cases d with
      | zero => rw [callN_zero]; exact .stuck
      | succ d => rw [callN_open]; exact openCall_upto (within_upto W ids D n d (by omega)) ..

theorem find_append {w o : World} {p : Principal} {f : String} {fd : FnDef} (h : w.find p f = some fd) : (w ++ o).find p f = some fd := by
  induction w with
  | nil => cases h
  | cons c w ih =>
    simp only [List.cons_append, World.find] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]; exact h
    · rw [ite_eq_right e]; exact ih h
theorem find_ours {w o : World} {p : Principal} {f : String} (h : p ∈ w.map (·.id)) : (w ++ o).find p f = w.find p f := by
  induction w with
  | nil => cases h
  | cons c w ih =>
    simp only [List.cons_append, World.find]
    split
    · rfl
    · rename_i e; exact ih ((List.mem_cons.1 h).resolve_left e)

/-! ## Source checks next to other contracts -/

section
variable {w w' : World} {cells : List Cell} {sub sub' : Principal → String → List (Option Value) → Bool} {self : Principal}

mutual
/-- What a source check accepts, it also accepts in another world, if that holds for the calls in it. Not for a closed world: there, a trait
argument may name more contracts. -/
theorem Expr.inside_mono (h : ∀ p f vs, sub p f vs = true → sub' p f vs = true) :
    ∀ (e : Expr) (k : Known), e.inside w false cells sub self k = true → e.inside w' false cells sub' self k = true
  | .lit _, _, _ | .var _, _, _ => rfl
  | .ret e, k, he | .tryE e, k, he | .asSelf e, k, he => by simp only [Expr.inside] at he ⊢; exact e.inside_mono h _ he
  | .let1 _ a b, k, he | .seq a b, k, he | .unwrapE a b, k, he | .unwrapErrE a b, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨a.inside_mono h _ he.1, b.inside_mono h _ he.2⟩
  | .ite a b c, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢
    refine ⟨a.inside_mono h _ he.1, ?_⟩
    have := he.2
    split <;> rename_i e <;> simp only [e] at this ⊢
    · exact b.inside_mono h _ this
    · exact c.inside_mono h _ this
    · simp only [Bool.and_eq_true] at this ⊢; exact ⟨b.inside_mono h _ this.1, c.inside_mono h _ this.2⟩
  | .matchOpt a n b c, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢
    refine ⟨⟨a.inside_mono h _ he.1.1, c.inside_mono h _ he.1.2⟩, ?_⟩
    have := he.2
    split
    · rfl
    · split at this
      · rename_i e _ e'; exact absurd e' e
      · exact b.inside_mono h _ this
  | .matchRes a n b m c, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨⟨a.inside_mono h _ he.1.1, b.inside_mono h _ he.1.2⟩, c.inside_mono h _ he.2⟩
  | .op o es, k, he => by simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨he.1, insideAll_mono h es _ he.2⟩
  | .tuple _ es, k, he => by simp only [Expr.inside] at he ⊢; exact insideAll_mono h es _ he
  | .call f es, k, he | .callContract _ f es, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨insideAll_mono h es _ he.1, h _ _ _ he.2⟩
  | .callTrait x t f es, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢
    refine ⟨insideAll_mono h es _ he.1, ?_⟩
    have := he.2
    split at this
    · exact h _ _ _ this
    · simp at this
  | .asContract _ es b, k, he => by simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨insideAll_mono h es _ he.1, b.inside_mono h _ he.2⟩
  | .restrict a _ es b, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨⟨a.inside_mono h _ he.1.1, insideAll_mono h es _ he.1.2⟩, b.inside_mono h _ he.2⟩
  | .fold f a b, k, he => by
    simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨⟨h _ _ _ he.1.1, a.inside_mono h _ he.1.2⟩, b.inside_mono h _ he.2⟩
  | .map f es, k, he => by simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨h _ _ _ he.1, insideAll_mono h es _ he.2⟩
  | .filter f a, k, he => by simp only [Expr.inside, Bool.and_eq_true] at he ⊢; exact ⟨h _ _ _ he.1, a.inside_mono h _ he.2⟩
theorem insideAll_mono (h : ∀ p f vs, sub p f vs = true → sub' p f vs = true) :
    ∀ (es : List Expr) (k : Known), insideAll w false cells sub self k es = true → insideAll w' false cells sub' self k es = true
  | [], _, _ => rfl
  | e :: es, k, he => by simp only [insideAll, Bool.and_eq_true] at he ⊢; exact ⟨e.inside_mono h _ he.1, insideAll_mono h es _ he.2⟩
end
end

/-- What stays within its limits in `w` calls nothing outside `w`, so it also does with other contracts next to these. -/
theorem callInside_append {w o : World} {l : Limits} (hl : l.closedWorld = false) :
    ∀ n p f vs, callInside w l n p f vs = true → callInside (w ++ o) l n p f vs = true
  | 0, _, _, _, h => by cases h
  | n + 1, p, f, vs, h => by
    simp only [callInside, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    cases hf : w.find p f with
    | none => rw [hf] at h; simp at h
    | some fd =>
      rw [hf] at h; rw [find_append hf]
      refine h.imp id fun h => ⟨h.1, ?_⟩
      have := h.2
      rw [hl] at this ⊢
      exact Expr.inside_mono (callInside_append hl n) _ _ this

/-- **A function that passes `changesOnly` in `w` changes only those cells next to any other contracts `o`**, of which nothing is known. -/
theorem callN_changesOnly_append {w : World} {p : Principal} {f : String} {cells : List Cell} (h : changesOnly w p f cells = true) (o : World)
    (d : Nat) (ctx : Ctx) (args : List Value) (s : State) : (callN (w ++ o) d true ctx p f args s).Keeps cells s :=
  callN_changesOnly (callInside_append rfl _ _ _ _ h) d ctx args s

/-! ## The cells that a property depends on -/

def Cell.owner : Cell → Option Principal
  | .var p _ | .map p _ | .ft p _ | .supply p _ | .nft p _ => some p
  | .stx => none

/-- `t` has the same in these cells as `s`, and the block is the same. -/
structure Same (cells : List Cell) (s t : State) : Prop where
  var : ∀ c n, .var c n ∈ cells → t.var c n = s.var c n
  map : ∀ c n, .map c n ∈ cells → t.map c n = s.map c n
  ft : ∀ c n, .ft c n ∈ cells → t.ft c n = s.ft c n
  supply : ∀ c n, .supply c n ∈ cells → t.supply c n = s.supply c n
  nft : ∀ c n, .nft c n ∈ cells → t.nft c n = s.nft c n
  stx : .stx ∈ cells → t.stx = s.stx
  stxSupply : .stx ∈ cells → t.stxSupply = s.stxSupply
  block : t.time = s.time ∧ t.height = s.height ∧ t.burnHeight = s.burnHeight ∧ t.tenureHeight = s.tenureHeight ∧ t.chain = s.chain

theorem ChangedOnly.same {cells changed : List Cell} {s t : State} (h : ChangedOnly changed s t) (hd : ∀ c ∈ cells, c ∉ changed) : Same cells s t :=
  ⟨fun c n hc => h.var c n (hd _ hc), fun c n hc => h.map c n (hd _ hc), fun c n hc => h.ft c n (hd _ hc), fun c n hc => h.supply c n (hd _ hc),
    fun c n hc => h.nft c n (hd _ hc), fun hc => h.stx (hd _ hc), fun hc => h.stxSupply (hd _ hc), h.block⟩

/-- A property of the storage of `w`: it only depends on these cells, which are its own. -/
structure About (w : World) (cells : List Cell) (I : State → Prop) : Prop where
  own : ∀ c ∈ cells, ∃ p ∈ w.map (·.id), c.owner = some p
  same : ∀ s t, Same cells s t → I s → I t

/-- From `s` to `t`, the STX of these accounts hasn't gone down. -/
def StxKept (held : List Principal) (s t : State) : Prop := ∀ p ∈ held, s.stx p ≤ t.stx p

/-- As `About`, for a property that also depends on the STX of the accounts `held`: it stays true if these get more. -/
structure AboutStx (w : World) (cells : List Cell) (held : List Principal) (I : State → Prop) : Prop where
  own : ∀ c ∈ cells, ∃ p ∈ w.map (·.id), c.owner = some p
  same : ∀ s t, Same cells s t → StxKept held s t → I s → I t

theorem About.toStx {w : World} {cells : List Cell} {I : State → Prop} (h : About w cells I) : AboutStx w cells [] I :=
  ⟨h.own, fun s t hs _ => h.same s t hs⟩

/-- No built-in takes STX from an account that isn't `tx-sender`. -/
theorem evalOp_stxKept {held : List Principal} {ctx : Ctx} {o : Op} {vs : List Value} {s : State} (hw : ctx.sender ∉ held) :
    (evalOp ctx o vs s).Leaves (StxKept held s) := by
  by_cases hx : Cell.stx ∈ o.writes ctx.self
  · cases o <;> simp [Op.writes] at hx
    all_goals
      unfold evalOp
      split
      all_goals try contradiction
      all_goals (repeat' split)
      all_goals first
        | trivial
        | exact fun _ _ => Nat.le_refl _
        | (intro p hp
           have : p ≠ ctx.sender := fun e => hw (e ▸ hp)
           simp_all [State.setStx, State.setStxSupply, State.moveStx]
           try (split <;> simp_all))
  · exact (evalOp_leaves (.changedOnly (o.writes ctx.self)) (fun _ => id) .refl).imp fun t ht p _ => by rw [ht.stx hx]; exact Nat.le_refl _

/-- What is kept: the storage has its declared types, and the property holds. -/
structure Holds (w : World) (I : State → Prop) (s : State) : Prop where
  typed : w.Typed s
  holds : I s

/-- Calls keep it, from any contract and for these senders. -/
def CallsKeep (who : Principal → Prop) (J : State → Prop) (h : Caller) : Prop :=
  ∀ ctx p f args s, who ctx.sender → J s → (h true ctx p f args s).Then J

/-- As `CallsKeep`, for calls that don't come from an account in `out`. -/
def CallsKeepWithout (out : List Principal) (who : Principal → Prop) (J : State → Prop) (h : Caller) : Prop :=
  ∀ ctx p f args s, ctx.self ∉ out → who ctx.sender → J s → (h true ctx p f args s).Then J

theorem World.contract_ids {w : World} {p : Principal} {c : Contract} (h : w.contract p = some c) : p ∈ w.map (·.id) := by
  obtain ⟨hm, rfl⟩ := World.contract_some h; exact List.mem_map_of_mem hm

/-- What a contract outside `w` does leaves the cells of `w` alone. -/
theorem not_written {w : World} {self : Principal} (hs : self ∉ w.map (·.id)) {o : Op} : ∀ c, (∃ p ∈ w.map (·.id), c.owner = some p) → c ∉ o.writes self := by
  have owner : ∀ c ∈ o.writes self, c.owner = some self ∨ c.owner = none := by
    intro c hc; cases o <;> simp [Op.writes] at hc <;> first | (subst hc; simp [Cell.owner]) | (rcases hc with rfl | rfl <;> simp [Cell.owner])
  rintro c ⟨p, hp, e⟩ hm
  rcases owner c hm with e' | e' <;> rw [e] at e' <;> cases e'
  exact hs hp

theorem World.Fits.outside {w : World} {self : Principal} (hs : self ∉ w.map (·.id)) {o : Op} {s t : State} (h : w.Fits s)
    (hc : ChangedOnly (o.writes self) s t) : w.Fits t := by
  refine ⟨fun p n t' v ht hv => ?_, fun p n t' u k v ht hv => ?_, fun p n t' i q ht hv => ?_⟩
  · have hp : p ∈ w.map (·.id) := by simp only [World.varType, Option.bind_eq_some_iff] at ht; exact contract_ids ht.choose_spec.1
    rw [hc.var p n (not_written hs _ ⟨p, hp, rfl⟩)] at hv; exact h.vars p n t' v ht hv
  · have hp : p ∈ w.map (·.id) := by simp only [World.mapType, Option.bind_eq_some_iff] at ht; exact contract_ids ht.choose_spec.1
    rw [hc.map p n (not_written hs _ ⟨p, hp, rfl⟩)] at hv; exact h.maps p n t' u k v ht hv
  · have hp : p ∈ w.map (·.id) := by simp only [World.nftType, Option.bind_eq_some_iff] at ht; exact contract_ids ht.choose_spec.1
    rw [hc.nft p n (not_written hs _ ⟨p, hp, rfl⟩)] at hv; exact h.nfts p n t' i q ht hv

theorem Holds.outside {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} (hI : AboutStx w cells held I) {self : Principal} (hs : self ∉ w.map (·.id)) {o : Op}
    {s t : State} (h : Holds w I s) (hc : ChangedOnly (o.writes self) s t) (hk : StxKept held s t) : Holds w I t := by
  refine ⟨⟨h.typed.toFits.outside hs hc, fun p n t' ht => ?_⟩, hI.same s t (hc.same fun c hm => not_written hs c (hI.own c hm)) hk h.holds⟩
  have hp : p ∈ w.map (·.id) := by simp only [World.varType, Option.bind_eq_some_iff] at ht; exact World.contract_ids ht.choose_spec.1
  rw [hc.var p n (not_written hs _ ⟨p, hp, rfl⟩)]; exact h.typed.set p n t' ht

theorem Holds.quiet {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} (hI : AboutStx w cells held I) {s t : State} (h : Holds w I s) (hc : ChangedOnly [] s t) : Holds w I t :=
  ⟨h.typed.congr (by funext p n; exact hc.var p n (by simp)) (by funext p n; exact hc.map p n (by simp)) (by funext p n; exact hc.nft p n (by simp)),
    hI.same s t (hc.same (by simp)) (fun p _ => by rw [hc.stx (by simp)]; exact Nat.le_refl _) h.holds⟩

/-! ## Functions that can't touch the property -/

abbrev World.ids (w : World) : List Principal := w.map (·.id)

/-- What a function of contract `p` may do that is in the list `fns`: write none of the `cells`, and call no others of `w`. -/
def quietly (w : World) (cells : List Cell) (act : Bool) (fns : List Fn) (p : Principal) : Mild where
  op o := w.opAsDeclared p o && (o.writes p).all (· ∉ cells)
  own f := decide ((p, f) ∈ fns)
  other q f := decide (q ∉ w.ids) || decide ((q, f) ∈ fns)
  any f := w.ids.all fun q => decide (q = p) || (w.find q f).isNone || decide ((q, f) ∈ fns)
  act := act

/-- None of these functions writes to the `cells`, nor does anything that they call in `w`. -/
def allQuiet (w : World) (cells : List Cell) (act : Bool) (fns : List Fn) : Bool :=
  fns.all fun (p, f) => match w.find p f with
    | some fd => fd.body.mild (quietly w cells act fns p)
    | none => false

theorem Holds.op {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} (hI : AboutStx w cells held I) {ctx : Ctx} {o : Op} {vs : List Value} {s : State}
    (hd : w.opAsDeclared ctx.self o = true) (hc : ∀ c ∈ o.writes ctx.self, c ∉ cells) (hw : ctx.sender ∉ held) (h : Holds w I s) : (evalOp ctx o vs s).Then (Holds w I) := by
  have h1 := (World.typed_kept w).op ctx o vs s hd h.typed
  have h2 : (evalOp ctx o vs s).Leaves (ChangedOnly (o.writes ctx.self) s) := evalOp_leaves (.changedOnly _) (fun _ => id) .refl
  have h3 := evalOp_stxKept (o := o) (vs := vs) (s := s) hw
  generalize evalOp ctx o vs s = r at h1 h2 h3
  cases r <;> first
    | exact ⟨h1, hI.same _ _ (h2.same fun c hm hw => hc c hw hm) h3 h.holds⟩
    | trivial

theorem quiet_keeps {w o : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {out : List Principal} {who : Principal → Prop} (hI : AboutStx w cells held I)
    (hn : ∀ p, who p → p ∉ held) (apart : ∀ p ∈ w.ids, p ∉ out) {act : Bool}
    (ha : act = true → ∀ p, p ∉ out → who p) {fns : List Fn} (hq : allQuiet w cells act fns = true) : ∀ d, (∀ e < d, CallsKeepWithout out who (Holds w I) (callN (w ++ o) e)) →
    ∀ (inter : Bool) (ctx : Ctx) (p : Principal) (f : String) (args : List Value) (s : State), (inter = true ∨ ctx.self = p) → (p, f) ∈ fns → who ctx.sender → Holds w I s →
      (callN (w ++ o) d inter ctx p f args s).Then (Holds w I) := by
  intro d
  induction d with
  | zero => intros; rw [callN_zero]; trivial
  | succ d ih =>
    intro hh inter ctx p f args s hi hm hs hJ
    have hf := List.all_eq_true.1 hq _ hm
    simp only at hf
    split at hf <;> try contradiction
    rename_i fd hfd
    have ih := ih fun e he => hh e (by omega)
    have hp : p ∉ out := by obtain ⟨c, hc, rfl, _⟩ := find_some hfd; exact apart _ (List.mem_map_of_mem hc)
    rw [callN_open]; unfold openCall; rw [find_append hfd]
    dsimp only
    repeat' first | trivial | split
    refine Out.Then.closeCall ?_ hJ
    have hc : (callee inter ctx p).self = p := by cases inter <;> simp_all [callee]
    have hs' : who (callee inter ctx p).sender := by cases inter <;> exact hs
    refine eval_then (m := quietly w cells act fns p) (me := p) (who := who) (P := Holds w I) ?_ _ hc hs' _ _ s hf hJ
    refine ⟨fun ctx o vs s hc hs ho h => ?_, fun s h => h.quiet hI (.clearMoved .refl), fun s t h => h.quiet hI (.addMoved .refl),
      fun ctx f vs s hc hs hf h => ih _ _ _ _ _ _ (.inr hc) (of_decide_eq_true hf) hs h, fun ctx q g vs s hc hs hg h => ?_, fun ctx q g vs s hc hs hg hn h => ?_, fun h => ha h p hp⟩
    · simp only [quietly, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
      subst hc; exact h.op hI ho.1 ho.2 (hn _ hs)
    · simp only [quietly, Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with _ | hg
      · exact hh d (by omega) _ _ _ _ _ (hc ▸ hp) hs h
      · exact ih _ _ _ _ _ _ (.inl rfl) hg hs h
    · exact hh d (by omega) _ _ _ _ _ (hc ▸ hp) hs h

/-- Every public function of `w` that isn't in `quiet` keeps the property, if the calls in it to others do. -/
def Steps (w : World) (depth : Nat) (who : Principal → Prop) (I : State → Prop) (quiet : List Fn) : Prop :=
  ∀ (o : World) (D : Nat), CallsKeep who (Holds w I) (callN (w ++ o) D) → ∀ c ∈ w, ∀ x ∈ c.fns, x.2.kind = .pub → (c.id, x.1) ∉ quiet → ∀ ctx args s,
    who ctx.sender → Holds w I s → (openCall (w ++ o) (within (w ++ o) w.ids (callN (w ++ o) D) depth) true ctx c.id x.1 args s).Then (Holds w I)

/-- As `Steps`, where no call comes from an account in `out`: enough for what only these accounts can do. -/
def StepsWithout (out : List Principal) (w : World) (depth : Nat) (who : Principal → Prop) (I : State → Prop) (quiet : List Fn) : Prop :=
  ∀ (o : World) (D : Nat), (∀ p ∈ w.ids, p ∉ out) → CallsKeepWithout out who (Holds w I) (callN (w ++ o) D) → ∀ c ∈ w, ∀ x ∈ c.fns, x.2.kind = .pub →
    (c.id, x.1) ∉ quiet → ∀ ctx args s, ctx.self ∉ out → who ctx.sender → Holds w I s →
      (openCall (w ++ o) (within (w ++ o) w.ids (callN (w ++ o) D) depth) true ctx c.id x.1 args s).Then (Holds w I)

theorem Steps.without {w : World} {depth : Nat} {who : Principal → Prop} {I : State → Prop} {quiet : List Fn} (h : Steps w depth who I quiet) :
    StepsWithout [] w depth who I quiet :=
  fun o D _ keep c hc x hx hk hq ctx args s _ => h o D (fun ctx p f args s => keep ctx p f args s List.not_mem_nil) c hc x hx hk hq ctx args s

/-- **If each public function of `w` keeps the property when its caller isn't in `out`, so does every call to any contract in which none of `out`
takes part**, however these call each other: no contract in `out` exists for this call (`apart`), and it comes from someone else. -/
theorem callN_withoutStx {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {out : List Principal} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → p ∉ out → who p) (ha : act = true → ∀ p, p ∉ out → who p) (hq : allQuiet w cells act quiet = true) (step : StepsWithout out w depth who I quiet) (o : World) (apart : ∀ c ∈ w ++ o, c.id ∉ out) : ∀ (D : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String) (args : List Value)
      (s : State), (inter = true ∨ p ∉ w.map (·.id) ∧ ctx.self = p) → ctx.self ∉ out → who ctx.sender → Holds w I s → (callN (w ++ o) D inter ctx p f args s).Then (Holds w I) := by
  have own : ∀ p ∈ w.ids, p ∉ out := fun p h => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact apart c (List.mem_append_left _ hc)
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih => cases D with
  | zero => intros; rw [callN_zero]; trivial
  | succ D =>
    have all : ∀ e < D + 1, CallsKeepWithout out who (Holds w I) (callN (w ++ o) e) := fun e he ctx p f args s h0 h1 h2 => ih e he true ctx p f args s (.inl rfl) h0 h1 h2
    replace ih := ih D (by omega)
    intro inter ctx p f args s hi hb hs hJ
    by_cases hm : inter = true ∧ (p, f) ∈ quiet
    · exact quiet_keeps hI hn own ha hq (D + 1) all _ _ _ _ _ _ (.inl hm.1) hm.2 hs hJ
    rw [callN_open]
    by_cases hp : p ∈ w.map (·.id)
    · obtain rfl : inter = true := hi.resolve_right fun h => h.1 hp
      cases hf : w.find p f with
      | none => unfold openCall; rw [find_ours hp, hf]; trivial
      | some fd =>
        obtain ⟨c, hc, rfl, hl⟩ := find_some hf
        cases hk : fd.kind with
        | priv => unfold openCall; rw [find_ours hp, hf]; simp [hk, Out.Then]
        | readOnly =>
          unfold openCall; rw [find_ours hp, hf]
          dsimp only
          repeat' first | trivial | split
          rw [hk]; generalize eval _ _ _ _ _ = r
          cases r <;> first | exact hJ | trivial
        | pub =>
          exact .upto (openCall_upto (within_upto (w ++ o) (w.map (·.id)) D depth D (Nat.le_refl _)) ..)
            (step o D own (all D (by omega)) c hc _ (lookup_mem hl) hk (fun h => hm ⟨rfl, h⟩) ctx args s hb hs hJ)
    · unfold openCall
      split
      · trivial
      rename_i fd hf
      have ho : p ∉ out := by obtain ⟨c, hc, rfl, _⟩ := find_some hf; exact apart c hc
      repeat' first | trivial | split
      refine Out.Then.closeCall ?_ hJ
      have hc : (callee inter ctx p).self = p := by cases inter <;> simp_all [callee]
      have hs' : who (callee inter ctx p).sender := by cases inter <;> exact hs
      refine eval_then (m := .all) (me := p) (who := who) (P := Holds w I) ?_ _ hc hs' _ _ s (Expr.mild_all _) hJ
      refine ⟨fun ctx o vs s hc hs _ h => .of_leaves ?_, fun s h => h.quiet hI (.clearMoved .refl), fun s t h => h.quiet hI (.addMoved .refl),
        fun ctx f vs s hc hs _ h => ih _ _ _ _ _ _ (.inr ⟨hp, hc⟩) (hc ▸ ho) hs h, fun ctx q f vs s hc hs _ h => ih _ _ _ _ _ _ (.inl rfl) (hc ▸ ho) hs h,
        fun ctx q f vs s hc hs _ _ h => ih _ _ _ _ _ _ (.inl rfl) (hc ▸ ho) hs h, fun _ => hw p hp ho⟩
      have h1 : (evalOp ctx o vs s).Leaves (ChangedOnly (o.writes ctx.self) s) := evalOp_leaves (.changedOnly _) (fun _ => id) .refl
      have h2 := evalOp_stxKept (o := o) (vs := vs) (s := s) (hn _ hs)
      generalize evalOp ctx o vs s = r at h1 h2
      cases r <;> first | exact h.outside hI hp (hc ▸ h1) h2 | trivial

/-- **If each public function of `w` keeps the property, so does every call to any contract**, however these call each other. A call to
others is only covered if its sender isn't one of `held` (`hn`), as it could spend that account's STX. -/
theorem callN_alwaysStx {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet) (o : World)
    (D : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String) (args : List Value) (s : State) (hi : inter = true ∨ p ∉ w.map (·.id) ∧ ctx.self = p)
    (hs : who ctx.sender) (h : Holds w I s) : (callN (w ++ o) D inter ctx p f args s).Then (Holds w I) :=
  callN_withoutStx hI hn (fun p h _ => hw p h) (fun h p _ => ha h p) hq step.without o (fun _ _ => List.not_mem_nil) D inter ctx p f args s hi List.not_mem_nil hs h

/-- `callN_alwaysStx` for a property that doesn't depend on STX. -/
theorem callN_always {w : World} {cells : List Cell} {I : State → Prop} {depth : Nat} {who : Principal → Prop} (hI : About w cells I)
    {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet) (o : World) : ∀ (D : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String) (args : List Value)
      (s : State), (inter = true ∨ p ∉ w.map (·.id) ∧ ctx.self = p) → who ctx.sender → Holds w I s → (callN (w ++ o) D inter ctx p f args s).Then (Holds w I) :=
  callN_alwaysStx hI.toStx (fun _ _ => List.not_mem_nil) hw ha hq step o

/-! ## Everything that the chain can get to -/

/-- Nothing is stored for these contracts yet. -/
structure Blank (w : World) (s : State) : Prop where
  var : ∀ p ∈ w.ids, ∀ n, s.var p n = none
  map : ∀ p ∈ w.ids, ∀ n k, s.map p n k = none
  ft : ∀ p ∈ w.ids, ∀ n q, s.ft p n q = 0
  supply : ∀ p ∈ w.ids, ∀ n, s.supply p n = 0
  nft : ∀ p ∈ w.ids, ∀ n i, s.nft p n i = none

/-- The contracts of `w` that aren't in `new`. -/
def World.without (w new : World) : World := w.filter fun c => decide (c.id ∉ new.ids)

theorem World.without_self (w : World) : w.without w = [] := by
  simp only [World.without, List.filter_eq_nil_iff, decide_eq_true_eq, Classical.not_not]
  exact fun c hc => List.mem_map_of_mem hc

theorem World.contract_without {w new : World} {p : Principal} (hp : p ∉ new.ids) : (w.without new).contract p = w.contract p := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [World.without, List.filter_cons, World.contract] at ih ⊢
    split <;> split <;> simp_all [World.contract]

theorem World.Typed.nil {s : State} : World.Typed [] s := by
  constructor
  · constructor <;> intros <;> rename_i h _ <;> cases h
  · intro _ _ _ h; cases h

section
variable {w o : World} (hw : w.asDeclared = true) (ho : ∀ c ∈ o, c.id ∉ w.ids)
include hw ho

theorem deploy_fits {c : Contract} (hc : c ∈ w) (d : Nat) {s : State} (h : w.Fits s) : (deploy (w ++ o) d c s).Leaves w.Fits := by
  let q : Principal → Op → Bool := fun p op => decide (p ∉ w.ids) || w.opAsDeclared p op
  have hq : ∀ p op, w.opAsDeclared p op = true → q p op = true := fun p op h => by simp [q, h]
  have all : (w ++ o).allOps q = true := by
    simp only [World.allOps, List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun c hc => List.all_eq_true.2 fun f hf => ?_, List.all_eq_true.2 fun c hc => List.all_eq_true.2 fun f hf => ?_⟩
    · exact Expr.all_mono (fun op => hq _ _) _ (List.all_eq_true.1 (List.all_eq_true.1 (World.asDeclared.ops hw) c hc) f hf)
    · exact Expr.all_mono (q := fun _ => true) (fun op _ => by simp only [q, Bool.or_eq_true, decide_eq_true_eq]; exact .inl (ho c hc)) _ (Expr.all_true _)
  have kept : KeptIf q w.Fits := ⟨fun ctx op vs s ho h => by
      by_cases hp : ctx.self ∈ w.ids
      · exact (World.fits_kept w).op ctx op vs s ((by simpa only [q, Bool.or_eq_true, decide_eq_true_eq] using ho : ctx.self ∉ w.ids ∨ _).resolve_left fun h => h hp) h
      · exact (evalOp_leaves (.changedOnly (op.writes ctx.self)) (fun _ => id) .refl).imp fun t ht => h.outside hp ht,
    (World.fits_kept w).clear, (World.fits_kept w).add⟩
  refine deploy_keepsIf kept all (fun x hx => Expr.all_mono (fun op => hq _ _) _ (World.asDeclared.init hw hc x hx)) (fun s n v hv h => h.setVar fun t ht => ?_) h
  rw [World.varType, World.contract_mem hw hc] at ht
  simp only [Option.bind_some] at ht
  rw [ht] at hv; exact hv

/-- Once the contracts `new` of `w` are deployed, the storage of all of `w` has its declared types, if that of the others had before. -/
theorem joined_typed {new : World} (hn : ∀ c ∈ new, c ∈ w) {d : Nat} {s t : State} (before : (w.without new).Typed s) (hb : Blank new s)
    (h : World.deployAll (w ++ o) d new s = .ok () t) : w.Typed t := by
  -- a declared type belongs to a contract that was there before, or to a new one, for which nothing is stored yet
  have split {α : Type} {p : Principal} {g : Contract → Option α} {x : α} (hx : (w.contract p).bind g = some x) :
      ((w.without new).contract p).bind g = some x ∨ p ∈ new.ids := by
    by_cases hp : p ∈ new.ids
    · exact .inr hp
    · rw [World.contract_without hp]; exact .inl hx
  have fits : w.Fits s := by
    refine ⟨fun p n t v ht hv => ?_, fun p n t u k v ht hv => ?_, fun p n t i q ht hv => ?_⟩
    · rcases split ht with ht | hp
      · exact before.vars p n t v ht hv
      · rw [hb.var p hp] at hv; cases hv
    · rcases split ht with ht | hp
      · exact before.maps p n t u k v ht hv
      · rw [hb.map p hp] at hv; cases hv
    · rcases split ht with ht | hp
      · exact before.nfts p n t i q ht hv
      · rw [hb.nft p hp] at hv; cases hv
  have go : ∀ cs s, (∀ c ∈ cs, c ∈ w) → w.Fits s → World.deployAll (w ++ o) d cs s = .ok () t →
      w.Fits t ∧ (∀ l, World.Sets l s → World.Sets l t) ∧ ∀ c ∈ cs, ∀ n, (∃ x ∈ c.init, x.1 = some n) → ∃ v, t.var c.id n = some v := by
    intro cs
    induction cs with
    | nil => intro s _ h e; cases e; exact ⟨h, fun _ => id, fun _ hc => by cases hc⟩
    | cons c cs ih =>
      intro s hc h e
      simp only [World.deployAll] at e
      have h1 := deploy_fits hw ho (hc c (.head _)) d h
      have h2 := fun l hl => deploy_keeps (World.sets_kept l) (w := w ++ o) (d := d) (c := c) (s := s) hl
      cases hd : deploy (w ++ o) d c s with
      | ok a u =>
        rw [hd] at e h1 h2
        have ⟨i1, i2, i3⟩ := ih u (fun x hx => hc x (.tail _ hx)) h1 e
        refine ⟨i1, fun l hl => i2 l (h2 l hl), fun x hx n hn => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact i2 [(x.id, n)] (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact World.deploy_sets hd hn) _ (.head _)
        · exact i3 x hx n hn
      | _ => rw [hd] at e; cases e
  have ⟨h1, h2, h3⟩ := go new s hn fits h
  refine ⟨h1, fun p n t' ht => ?_⟩
  rcases split ht with ht | hp
  · exact h2 [(p, n)] (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact before.set p n t' ht) _ (.head _)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    simp only [World.varType, World.contract_mem hw (hn c hc), Option.bind_some] at ht
    simp only [World.asDeclared, Bool.and_eq_true] at hw
    have := List.all_eq_true.1 hw.2 c (hn c hc)
    simp only [Bool.and_eq_true] at this
    exact h3 c hc n (by simpa using List.all_eq_true.1 this.2 _ (lookup_mem ht))

/-- Once `w` is deployed, its storage has the declared types. -/
theorem deployed_typed {d : Nat} {s t : State} (hb : Blank w s) (h : World.deployAll (w ++ o) d w s = .ok () t) : w.Typed t :=
  joined_typed hw ho (fun _ => id) (World.without_self w ▸ .nil) hb h
end

/-! Deployment, with calls to `w` opened as in a transaction. -/

/-- The top-level expressions of a contract, run by `sender`. -/
def runInit (W : World) (h : Caller) (sender me : Principal) (vars : List (String × Shape)) : List (Option String × Expr) → State → Out Unit
  | [], s => .ok () s
  | (n, e) :: rest, s => (eval ⟨h, W.fit⟩ ⟨sender, sender, me⟩ [] e s).bind fun v s => match n with
    | none => runInit W h sender me vars rest s
    | some n => if (lookup vars n).all (·.holds v) = true then runInit W h sender me vars rest (s.setVar me n v) else .abort .check s
def settle (s : State) : Out Unit → Out Unit
  | .abort e _ => .abort e s
  | .ret v _ => .ret v s
  | r => r

theorem deploy_eq (W : World) (d : Nat) (c : Contract) (s : State) :
    deploy W d c s = settle s (runInit W (callN W d) (.standard (principalCode c.id)) c.id c.decls.vars c.init s) := by
  have go : ∀ xs s, deploy.go W d c xs s = runInit W (callN W d) (.standard (principalCode c.id)) c.id c.decls.vars xs s := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih => intro s; obtain ⟨n, e⟩ := x; cases n <;> simp only [deploy.go, runInit, deploy.sender, ih]
  unfold deploy settle; rw [go]
  cases runInit W (callN W d) (.standard (principalCode c.id)) c.id c.decls.vars c.init s <;> rfl

theorem runInit_upto {W : World} {h g : Caller} (hh : ∀ i c p f vs s, (h i c p f vs s).Upto (g i c p f vs s)) (sender me : Principal) (vars) : ∀ xs s,
    (runInit W h sender me vars xs s).Upto (runInit W g sender me vars xs s)
  | [], _ => .rfl
  | (n, e) :: xs, s => (eval_upto hh _ _ e s).bind fun v t => by
      cases n with
      | none => exact runInit_upto hh sender me vars xs t
      | some n => dsimp only; split <;> first | exact runInit_upto hh sender me vars xs _ | exact .rfl

/-- Deploy these, one after the other. Each is given by its id, its variables and its top-level expressions. -/
def runDeploy (W : World) (h : Caller) : List (Principal × List (String × Shape) × List (Option String × Expr)) → State → Out Unit
  | [], s => .ok () s
  | (p, vars, init) :: cs, s => (settle s (runInit W h (.standard (principalCode p)) p vars init s)).bind fun _ s => runDeploy W h cs s

theorem deployAll_upto (w : World) (W : World) (d n : Nat) (s : State) :
    (World.deployAll W d w s).Upto (runDeploy W (within W w.ids (callN W d) n) (w.map fun c => (c.id, c.decls.vars, c.init)) s) := by
  suffices ∀ cs s, (World.deployAll W d cs s).Upto (runDeploy W (within W w.ids (callN W d) n) (cs.map fun c => (c.id, c.decls.vars, c.init)) s) from this w s
  intro cs
  induction cs with
  | nil => intro s; exact .rfl
  | cons c cs ih =>
    intro s
    simp only [World.deployAll, List.map_cons, runDeploy, deploy_eq]
    refine Out.Upto.bind ?_ fun _ t => ih t
    rcases runInit_upto (within_upto W w.ids d n d (Nat.le_refl d)) (.standard (principalCode c.id)) c.id c.decls.vars c.init s with ⟨x, h⟩ | h
    · rw [h]; exact .stuck
    · rw [h]; exact .rfl

/-- Between two transactions: time doesn't go back, and accounts may have got other amounts of STX. -/
structure Later (s t : State) : Prop where
  storage : t.var = s.var ∧ t.map = s.map ∧ t.ft = s.ft ∧ t.supply = s.supply ∧ t.nft = s.nft
  time : s.time ≤ t.time
  height : s.height ≤ t.height
  burnHeight : s.burnHeight ≤ t.burnHeight
  tenureHeight : s.tenureHeight ≤ t.tenureHeight
  balanced : Balanced t

/-- What a chain can get to on which `w` was deployed, one after the other, and that has the other contracts `o`. More of them can be deployed
later (`deploy`), and their top-level code can call `w`. -/
inductive Reached (w o : World) : State → Prop
  | deployed {s t d} : Blank w s → Balanced s → World.deployAll (w ++ o) d w s = .ok () t → Reached w o t
  | call {s} (d : Nat) (sender p : Principal) (f : String) (args : List Value) : Reached w o s → sender ∉ w.ids →
      Reached w o ((transact (w ++ o) d sender p f args s).result s).2
  | later {s t} : Reached w o s → Later s t → Reached w o t
  | deploy {s t d} {c : Contract} : Reached w o s → c.id ∉ w.ids → .standard (principalCode c.id) ∉ w.ids → deploy (w ++ o) d c s = .ok () t →
      Reached w o t

theorem World.Typed.later {w : World} {s t : State} (h : w.Typed s) (l : Later s t) : w.Typed t := h.congr l.storage.1 l.storage.2.1 l.storage.2.2.2.2

/-- As `Reached`, but between two transactions the STX of the contracts `held` doesn't go down.

`Later` lets every balance change, which covers mining and stacking. A contract's STX does go down without a call to it if the contract has
delegated it for stacking: what is locked can't be spent, and isn't part of the balance. **So this is an assumption about the contracts in `held`:
that they don't stack.** It is a fact for a contract that never calls the stacking contract, nor lets another one act for it. -/
inductive ReachedStx (held : List Principal) (w o : World) : State → Prop
  | deployed {s t d} : Blank w s → Balanced s → World.deployAll (w ++ o) d w s = .ok () t → ReachedStx held w o t
  | call {s} (d : Nat) (sender p : Principal) (f : String) (args : List Value) : ReachedStx held w o s → sender ∉ w.ids →
      ReachedStx held w o ((transact (w ++ o) d sender p f args s).result s).2
  | later {s t} : ReachedStx held w o s → Later s t → StxKept held s t → ReachedStx held w o t
  | deploy {s t d} {c : Contract} : ReachedStx held w o s → c.id ∉ w.ids → .standard (principalCode c.id) ∉ w.ids → deploy (w ++ o) d c s = .ok () t →
      ReachedStx held w o t

theorem Reached.toStx {w o : World} {s : State} (h : Reached w o s) : ReachedStx [] w o s := by
  induction h with
  | deployed h1 h2 h3 => exact .deployed h1 h2 h3
  | call d sender p f args _ hs ih => exact .call d sender p f args ih hs
  | later _ l ih => exact .later ih l fun _ h => by cases h
  | deploy _ h1 h2 h3 ih => exact .deploy ih h1 h2 h3

/-- `new`, which is part of `w`, is deployed on a chain that already has the rest of `w`: `s` is before, `t` after.

Of the rest, this only takes what the VM ensures: its storage has the declared types, and balances add up to at most the supply. Anything else may
have happened to it. `new` may already have some of its tokens, as anyone can send them to an address without a contract. All of `new` is
deployed with nothing in between. If there were calls or blocks in between, use this once for each contract. -/
structure Joins (w new o : World) (s t : State) : Prop where
  before : (w.without new).Typed s
  fresh : Blank new s
  balanced : Balanced s
  deployed : ∃ d, World.deployAll (w ++ o) d new s = .ok () t

/-- What the chain can get to from `s` on, as in `ReachedStx`, however `w` got there. `held` can be empty. -/
inductive After (held : List Principal) (w o : World) (s : State) : State → Prop
  | refl : After held w o s s
  | call {t} (d : Nat) (sender p : Principal) (f : String) (args : List Value) : After held w o s t → sender ∉ w.ids →
      After held w o s ((transact (w ++ o) d sender p f args t).result t).2
  | later {t u} : After held w o s t → Later t u → StxKept held t u → After held w o s u
  | deploy {t u d} {c : Contract} : After held w o s t → c.id ∉ w.ids → .standard (principalCode c.id) ∉ w.ids → deploy (w ++ o) d c t = .ok () u →
      After held w o s u

theorem Balanced.deployAll {W : World} {d : Nat} : ∀ {cs : List Contract} {s t : State}, Balanced s → World.deployAll W d cs s = .ok () t → Balanced t
  | [], _, _, h, e => by cases e; exact h
  | c :: cs, s, t, h, e => by
    simp only [World.deployAll] at e
    have := h.deploy (w := W) (d := d) (c := c)
    cases hd : Clarity.deploy W d c s <;> rw [hd] at e this <;> first | exact Balanced.deployAll this e | cases e

/-- Then the storage of all of `w` has its declared types. -/
theorem Joins.typed {w new o : World} {s t : State} (hd : w.asDeclared = true) (ho : ∀ c ∈ o, c.id ∉ w.ids) (hn : ∀ c ∈ new, c ∈ w)
    (h : Joins w new o s t) : w.Typed t :=
  h.deployed.elim fun _ => joined_typed hd ho hn h.before h.fresh

/-- `ReachedStx` is the case in which all of `w` is new. -/
theorem ReachedStx.iff {held : List Principal} {w o : World} {u : State} : ReachedStx held w o u ↔ ∃ s t, Joins w w o s t ∧ After held w o t u := by
  constructor
  · intro h
    induction h with
    | deployed hb h1 h2 => exact ⟨_, _, ⟨World.without_self w ▸ .nil, hb, h1, _, h2⟩, .refl⟩
    | call d sender p f args _ hs ih => obtain ⟨s, t, j, a⟩ := ih; exact ⟨s, t, j, .call d sender p f args a hs⟩
    | later _ l k ih => obtain ⟨s, t, j, a⟩ := ih; exact ⟨s, t, j, .later a l k⟩
    | deploy _ h1 h2 h3 ih => obtain ⟨s, t, j, a⟩ := ih; exact ⟨s, t, j, .deploy a h1 h2 h3⟩
  · rintro ⟨s, t, ⟨-, hb, h1, d, h2⟩, a⟩
    induction a with
    | refl => exact .deployed hb h1 h2
    | call d sender p f args _ hs ih => exact .call d sender p f args ih hs
    | later _ l k ih => exact .later ih l k
    | deploy _ h1 h2 h3 ih => exact .deploy ih h1 h2 h3

/-- Deploying a contract keeps `I`, if none of `out` takes part: neither the contract, nor who deploys it, nor what its top-level code calls. -/
theorem deploy_withoutStx {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {out : List Principal} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → p ∉ out → who p) (ha : act = true → ∀ p, p ∉ out → who p) (hq : allQuiet w cells act quiet = true) (step : StepsWithout out w depth who I quiet) (o : World) (apart : ∀ c ∈ w ++ o, c.id ∉ out)
    (d : Nat) {c : Contract} (hc : c.id ∉ w.ids) (hs : .standard (principalCode c.id) ∉ w.ids)
    (ho : c.id ∉ out) (hb : .standard (principalCode c.id) ∉ out) {s : State} (h : Holds w I s) :
    (deploy (w ++ o) d c s).Then (Holds w I) := by
  have go : ∀ xs s, Holds w I s → (deploy.go (w ++ o) d c xs s).Then (Holds w I) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      obtain ⟨n, e⟩ := x
      intro s h
      simp only [deploy.go]
      refine Out.Then.step (P := Holds w I) ?_ fun v t ht => ?_
      · refine eval_then (m := .all) (me := c.id) (who := who) (P := Holds w I) ?_ _ rfl (hw _ hs hb) _ _ s (Expr.mild_all _) h
        refine ⟨fun ctx o vs s hc' hs _ h => .of_leaves ?_, fun s h => h.quiet hI (.clearMoved .refl), fun s t h => h.quiet hI (.addMoved .refl),
          fun ctx f vs s hc' hs _ h => callN_withoutStx hI hn hw ha hq step o apart d _ _ _ _ _ _ (.inr ⟨hc, hc'⟩) (hc' ▸ ho) hs h,
          fun ctx q f vs s hc' hs _ h => callN_withoutStx hI hn hw ha hq step o apart d _ _ _ _ _ _ (.inl rfl) (hc' ▸ ho) hs h,
          fun ctx q f vs s hc' hs _ _ h => callN_withoutStx hI hn hw ha hq step o apart d _ _ _ _ _ _ (.inl rfl) (hc' ▸ ho) hs h, fun _ => hw _ hc ho⟩
        have h1 : (evalOp ctx o vs s).Leaves (ChangedOnly (o.writes ctx.self) s) := evalOp_leaves (.changedOnly _) (fun _ => id) .refl
        have h2 := evalOp_stxKept (o := o) (vs := vs) (s := s) (hn _ hs)
        generalize evalOp ctx o vs s = r at h1 h2
        cases r <;> first | exact h.outside hI hc (hc' ▸ h1) h2 | trivial
      · cases n with
        | none => exact ih _ ht
        | some n =>
          dsimp only
          split <;> first
            | exact ih _ (ht.outside hI hc (o := .varSet n .uint) (.setVar (by simp [Op.writes])) (fun _ _ => Nat.le_refl _))
            | trivial
  have := go c.init s h
  unfold deploy
  generalize deploy.go _ _ _ _ _ = y at this
  cases y <;> first | exact this | exact h | trivial

/-- Deploying another contract keeps `I`, too. Its top-level code can call anything, also `w`. -/
theorem deploy_always {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet) (o : World)
    (d : Nat) {c : Contract} (hc : c.id ∉ w.ids) (hs : .standard (principalCode c.id) ∉ w.ids) {s : State} (h : Holds w I s) :
    (deploy (w ++ o) d c s).Then (Holds w I) :=
  deploy_withoutStx hI hn (fun p h _ => hw p h) (fun h p _ => ha h p) hq step.without o (fun _ _ => List.not_mem_nil) d hc hs List.not_mem_nil List.not_mem_nil h

/-- **What a transaction can't do if none of `out` takes part in it**: none of these contracts exists for it, and someone else signs it. Each step
may assume that neither its caller nor `tx-sender` is one of them. `out` can depend on the state, such as all accounts that a list in storage names. -/
theorem transact_without {w : World} {cells : List Cell} {I : State → Prop} {depth : Nat} {out : List Principal} (hI : About w cells I) {quiet : List Fn}
    (hq : allQuiet w cells true quiet = true) (step : StepsWithout out w depth (· ∉ out) I quiet) {o : World} (apart : ∀ c ∈ w ++ o, c.id ∉ out)
    {sender : Principal} (hs : sender ∉ out) (d : Nat) (p : Principal) (f : String) (args : List Value) {s : State} (h : Holds w I s) :
    Holds w I ((transact (w ++ o) d sender p f args s).result s).2 := by
  refine Out.Then.result ?_ h
  unfold transact; split
  · exact callN_withoutStx hI.toStx (fun _ _ => List.not_mem_nil) (fun _ _ h => h) (fun _ _ h => h) hq step o apart d _ _ _ _ _ _ (.inl rfl) hs hs h
  · trivial

/-- As `transact_without`, for the deployment of another contract, which can call `w`. -/
theorem deploy_without {w : World} {cells : List Cell} {I : State → Prop} {depth : Nat} {out : List Principal} (hI : About w cells I) {quiet : List Fn}
    (hq : allQuiet w cells true quiet = true) (step : StepsWithout out w depth (· ∉ out) I quiet) {o : World} (apart : ∀ c ∈ w ++ o, c.id ∉ out)
    {c : Contract} (hc : c.id ∉ w.ids) (hs : .standard (principalCode c.id) ∉ w.ids) (ho : c.id ∉ out) (hb : .standard (principalCode c.id) ∉ out)
    (d : Nat) {s : State} (h : Holds w I s) : (deploy (w ++ o) d c s).Then (Holds w I) :=
  deploy_withoutStx hI.toStx (fun _ _ => List.not_mem_nil) (fun _ _ h => h) (fun _ _ h => h) hq step o apart d hc hs ho hb h

/-- **What holds now, holds from now on.** How the contracts got here doesn't matter. -/
theorem After.always {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet)
    (hl : ∀ s t, w.Typed s → Later s t → StxKept held s t → I s → I t) {o : World} {s t : State}
    (h0 : Holds w I s) (hb : Balanced s) (h : After held w o s t) : Holds w I t ∧ Balanced t := by
  induction h with
  | refl => exact ⟨h0, hb⟩
  | call d sender p f args _ hs ih =>
    refine ⟨Out.Then.result ?_ ih.1, ih.2.transact⟩
    unfold transact; split
    · exact callN_alwaysStx hI hn hw ha hq step o d _ _ _ _ _ _ (.inl rfl) (hw _ hs) ih.1
    · trivial
  | later _ l hk ih => exact ⟨⟨ih.1.typed.later l, hl _ _ ih.1.typed l hk ih.1.holds⟩, l.balanced⟩
  | @deploy _ _ d c _ h1 h2 h3 ih =>
    have a := deploy_always hI hn hw ha hq step o d h1 h2 ih.1
    have b := ih.2.deploy (w := w ++ o) (d := d) (c := c)
    rw [h3] at a b; exact ⟨a, b⟩

/-- **What holds between any state and any later one**, such as that something never goes back. `R s t` holds at first, every call keeps it, and so does
time passing. How the contracts got to `s` doesn't matter. -/
theorem After.rule {w : World} {cells : List Cell} {R : State → State → Prop} {depth : Nat} {quiet : List Fn} (about : ∀ s, About w cells (R s))
    (steps : ∀ s, Steps w depth (fun _ => True) (R s) quiet) (later : ∀ s t u, w.Typed t → Later t u → R s t → R s u) (start : ∀ s, w.Typed s → R s s)
    (hq : allQuiet w cells true quiet = true) {o : World} {s t : State} (typed : w.Typed s) (hb : Balanced s) (h : After [] w o s t) : R s t :=
  (After.always (about s).toStx (fun _ _ => List.not_mem_nil) (fun _ _ => trivial) (fun _ _ => trivial) hq (steps s) (fun t u ht l _ => later s t u ht l)
    ⟨typed, start s typed⟩ hb h).1.holds

/-- **What holds in every state that the chain can get to**, if the contracts `new` of `w` were deployed when the others were already there.
`h0` is about the deployment of `new` alone. -/
theorem Joins.always {w new : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet)
    (hl : ∀ s t, w.Typed s → Later s t → StxKept held s t → I s → I t) {o : World}
    (hd : w.asDeclared = true) (ho : ∀ c ∈ o, c.id ∉ w.ids) (part : ∀ c ∈ new, c ∈ w) {s t u : State} (start : Joins w new o s t)
    (h0 : ∀ d, (World.deployAll (w ++ o) d new s).Then I) (h : After held w o t u) : Holds w I u ∧ Balanced u := by
  obtain ⟨d, e⟩ := start.deployed
  have := h0 d; rw [e] at this
  exact After.always hI hn hw ha hq step hl ⟨start.typed hd ho part, this⟩ (start.balanced.deployAll e) h

/-- **What holds in every state that the chain can get to**, also of the STX of the contracts `held`, if they don't stack it. -/
theorem ReachedStx.always {w : World} {cells : List Cell} {held : List Principal} {I : State → Prop} {depth : Nat} {who : Principal → Prop}
    (hI : AboutStx w cells held I) (hn : ∀ p, who p → p ∉ held) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet)
    (hl : ∀ s t, w.Typed s → Later s t → StxKept held s t → I s → I t) {o : World}
    (hd : w.asDeclared = true) (ho : ∀ c ∈ o, c.id ∉ w.ids) (h0 : ∀ d s, Blank w s → (World.deployAll (w ++ o) d w s).Then I) {s : State} (h : ReachedStx held w o s) :
    Holds w I s ∧ Balanced s := by
  obtain ⟨s, t, j, a⟩ := ReachedStx.iff.1 h
  exact j.always hI hn hw ha hq step hl hd ho (fun _ => id) (fun d => h0 d s j.fresh) a

/-- **What holds in every state that the chain can get to.** -/
theorem Reached.always {w : World} {cells : List Cell} {I : State → Prop} {depth : Nat} {who : Principal → Prop} (hI : About w cells I) {act : Bool} {quiet : List Fn}
    (hw : ∀ p, p ∉ w.ids → who p) (ha : act = true → ∀ p, who p) (hq : allQuiet w cells act quiet = true) (step : Steps w depth who I quiet)
    (hl : ∀ s t, w.Typed s → Later s t → I s → I t) {o : World}
    (hd : w.asDeclared = true) (ho : ∀ c ∈ o, c.id ∉ w.ids) (h0 : ∀ d s, Blank w s → (World.deployAll (w ++ o) d w s).Then I) {s : State} (h : Reached w o s) :
    Holds w I s ∧ Balanced s :=
  ReachedStx.always hI.toStx (fun _ _ => List.not_mem_nil) hw ha hq step (fun s t h l _ => hl s t h l) hd ho h0 h.toStx

end Clarity
