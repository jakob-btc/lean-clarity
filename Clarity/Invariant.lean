import Clarity.Effects
import Clarity.Total
import Clarity.Parse

/-!
# What holds for every contract

A property of the state that each built-in keeps is kept by every contract, whatever its code, and by every contract it calls:
`callN_keeps`. No list of functions is needed, and nothing is run.

`Balanced` is one: the balances of each token add up to at most its supply, which fits 128 bits, and the same for STX. A chain without
tokens has it (`Balanced.empty`), and deployments and transactions keep it, so a theorem can assume it. For STX that rests on the
chain: what accounts can spend adds up to at most `stx-liquid-supply`. From it follows, say, that a transfer can't overflow (`Balanced.fits`).
-/
namespace Clarity

/-- Built-ins keep `P`, and so does opening or closing an `as-contract?`, which only touches the record of tokens moved. Deployment
also sets variables. -/
structure Kept (P : State → Prop) : Prop where
  op : ∀ ctx o vs s, P s → (evalOp ctx o vs s).Leaves P
  clear : ∀ s, P s → P s.clearMoved
  add : ∀ s m, P s → P (s.addMoved m)
  var : ∀ s c n v, P s → P (s.setVar c n v)

mutual
/-- `q` holds for every built-in in the expression. -/
def Expr.all (q : Op → Bool) : Expr → Bool
  | .lit _ | .var _ => true
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => a.all q && b.all q
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.all q && b.all q && c.all q
  | .ret a | .tryE a | .asSelf a | .filter _ a => a.all q
  | .op o es => q o && allArgs q es
  | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => allArgs q es
  | .asContract _ es b => allArgs q es && b.all q
  | .restrict o _ es b => o.all q && allArgs q es && b.all q
def allArgs (q : Op → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.all q && allArgs q es
end

/-- `q` holds for every built-in that a function of the world uses, given the contract it is in. -/
def World.allOps (w : World) (q : Principal → Op → Bool) : Bool := w.all fun c => c.fns.all fun f => f.2.body.all (q c.id)

/-- The same for the built-ins that `q` accepts. A property of the contracts' own storage may need that each is used as declared. -/
structure KeptIf (q : Principal → Op → Bool) (P : State → Prop) : Prop where
  op : ∀ ctx o vs s, q ctx.self o = true → P s → (evalOp ctx o vs s).Leaves P
  clear : ∀ s, P s → P s.clearMoved
  add : ∀ s m, P s → P (s.addMoved m)

section
variable {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {h : Caller} {fit : TraitId → Principal → String → Fit} (hh : ∀ inter ctx p f vs s, inter = true ∨ ctx.self = p → P s → (h inter ctx p f vs s).Leaves P)

theorem closeCall_keeps {r : Out Value} {k : FnKind} {s : State} (h : r.Leaves P) (hs : P s) : (closeCall k s r).Leaves P := by
  cases r with
  | ok v t | ret v t => cases k <;> first
      | exact h
      | exact hs
      | (cases v <;> first | exact h | exact hs | trivial)
  | abort e t => cases k <;> first | exact h | exact hs
  | stuck => trivial

theorem closeAsContract_keeps (hA : ∀ s m, P s → P (s.addMoved m)) {r : Out Value} {o as s} (h : r.Leaves P) (hs : P s) : (closeAsContract o as s r).Leaves P := by
  cases r <;> simp only [closeAsContract] <;> first
    | trivial
    | (split
       · exact hA _ _ h
       · split
         · exact hs
         · exact hA _ _ h)

include hh in
theorem foldVals_keeps (ctx : Ctx) (f : String) : ∀ (vs : List Value) (a : Value) (s : State), P s → (foldVals h ctx f vs a s).Leaves P
  | [], _, _, hs => hs
  | _ :: vs, _, _, hs => (hh _ _ _ _ _ _ (.inr rfl) hs).step fun a t ht => foldVals_keeps ctx f vs a t ht

include hh in
theorem mapVals_keeps (ctx : Ctx) (f : String) : ∀ (rows : List (List Value)) (s : State), P s → (mapVals h ctx f rows s).Leaves P
  | [], _, hs => hs
  | _ :: rows, _, hs => (hh _ _ _ _ _ _ (.inr rfl) hs).step fun _ t ht => (mapVals_keeps ctx f rows t ht).step fun _ _ hu => hu

include hh in
theorem filterVals_keeps (ctx : Ctx) (f : String) : ∀ (vs : List Value) (s : State), P s → (filterVals h ctx f vs s).Leaves P
  | [], _, hs => hs
  | _ :: vs, _, hs => (hh _ _ _ _ _ _ (.inr rfl) hs).step fun _ t ht => by
      split
      · exact (filterVals_keeps ctx f vs t ht).step fun _ _ hu => hu
      · trivial

set_option linter.unusedSectionVars false in
include hP hh in
mutual
theorem eval_keeps (ctx : Ctx) (env : List (String × Value)) : ∀ (e : Expr) (s : State), e.all (q ctx.self) = true → P s →
    (eval ⟨h, fit⟩ ctx env e s).Leaves P
  | .lit _, _, _, hs => hs
  | .var _, _, _, hs => by rw [eval]; split <;> first | exact hs | trivial
  | .let1 _ a b, s, he, hs | .seq a b, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env a s he.1 hs).step fun _ t ht => eval_keeps ctx _ b t he.2 ht
  | .ret a, s, he, hs => (eval_keeps ctx env a s he hs).step fun _ _ ht => ht
  | .ite a b c, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env a s he.1.1 hs).step fun _ t ht => by
      split
      · split
        · exact eval_keeps ctx env b t he.1.2 ht
        · exact eval_keeps ctx env c t he.2 ht
      · trivial
  | .op _ es, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (evalArgs_keeps ctx env es s he.2 hs).step fun _ _ ht => hP.op _ _ _ _ he.1 ht
  | .tuple _ es, s, he, hs => (evalArgs_keeps ctx env es s he hs).step fun _ _ ht => ht
  | .tryE a, s, he, hs => (eval_keeps ctx env a s he hs).step fun _ _ ht => by split <;> first | exact ht | trivial
  | .unwrapE a b, s, he, hs | .unwrapErrE a b, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env a s he.1 hs).step fun _ t ht => (eval_keeps ctx env b t he.2 ht).step fun _ _ hu => by
      split <;> first | exact hu | trivial
  | .matchOpt a _ b c, s, he, hs | .matchRes a _ b _ c, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env a s he.1.1 hs).step fun _ t ht => by
      split <;> first
        | exact eval_keeps ctx _ b t he.1.2 ht
        | exact eval_keeps ctx _ c t he.2 ht
        | trivial
  | .call _ es, s, he, hs => (evalArgs_keeps ctx env es s he hs).step fun _ _ ht => hh _ _ _ _ _ _ (.inr rfl) ht
  | .callContract _ _ es, s, he, hs => (evalArgs_keeps ctx env es s he hs).step fun _ _ ht => hh _ _ _ _ _ _ (.inl rfl) ht
  | .callTrait _ _ _ es, s, he, hs => by
    rw [eval]; split
    · exact (evalArgs_keeps ctx env es s he hs).step fun _ _ ht => by
        split
        · exact ht
        · exact Fit.close_leaves _ (hh _ _ _ _ _ _ (.inl rfl) ht) ht
    · trivial
  | .asContract _ es b, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (evalArgs_keeps ctx env es s he.1 hs).step fun _ t ht => by
      split
      · exact closeAsContract_keeps hP.add (eval_keeps _ env b _ he.2 (hP.clear _ ht)) ht
      · trivial
  | .restrict o _ es b, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env o s he.1.1 hs).step fun _ t ht => (evalArgs_keeps ctx env es t he.1.2 ht).step fun _ u hu => by
      split
      · exact closeAsContract_keeps hP.add (eval_keeps ctx env b _ he.2 (hP.clear _ hu)) hu
      · trivial
  | .asSelf b, s, he, hs => eval_keeps _ env b s he hs
  | .fold _ l i, s, he, hs => by
    simp only [Expr.all, Bool.and_eq_true] at he
    exact (eval_keeps ctx env l s he.1 hs).step fun _ t ht => (eval_keeps ctx env i t he.2 ht).step fun _ _ hu => by
      split
      · exact foldVals_keeps hh ctx _ _ _ _ hu
      · trivial
  | .map _ ls, s, he, hs => (evalArgs_keeps ctx env ls s he hs).step fun _ _ ht => by
      split
      · exact (mapVals_keeps hh ctx _ _ _ ht).step fun _ _ hu => hu
      · trivial
  | .filter _ l, s, he, hs => (eval_keeps ctx env l s he hs).step fun _ _ ht => by
      split
      · exact (filterVals_keeps hh ctx _ _ _ ht).step fun _ _ hu => hu
      · trivial
theorem evalArgs_keeps (ctx : Ctx) (env : List (String × Value)) : ∀ (es : List Expr) (s : State), allArgs (q ctx.self) es = true → P s →
    (evalArgs ⟨h, fit⟩ ctx env es s).Leaves P
  | [], _, _, hs => hs
  | e :: es, s, he, hs => by
    simp only [allArgs, Bool.and_eq_true] at he
    exact (eval_keeps ctx env e s he.1 hs).step fun _ t ht => (evalArgs_keeps ctx env es t he.2 ht).step fun _ _ hu => hu
end
end

theorem lookup_mem {α : Type} {n : String} {a : α} : ∀ {l : List (String × α)}, lookup l n = some a → (n, a) ∈ l
  | [], h => by cases h
  | (m, b) :: l, h => by
    simp only [lookup] at h
    split at h
    · cases h; subst_vars; exact .head _
    · exact .tail _ (lookup_mem h)

theorem World.allOps_find {w : World} {q : Principal → Op → Bool} (hw : w.allOps q = true) {p : Principal} {f : String} {fd : FnDef}
    (hf : w.find p f = some fd) : fd.body.all (q p) = true := by
  obtain ⟨c, hc, rfl, hl⟩ := find_some hf
  exact List.all_eq_true.1 (List.all_eq_true.1 hw c hc) _ (lookup_mem hl)

mutual
theorem Expr.all_true : ∀ e : Expr, e.all (fun _ => true) = true
  | .lit _ | .var _ => rfl
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => by simp [Expr.all, a.all_true, b.all_true]
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => by simp [Expr.all, a.all_true, b.all_true, c.all_true]
  | .ret a | .tryE a | .asSelf a | .filter _ a => by simp [Expr.all, a.all_true]
  | .op _ es | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => by simp [Expr.all, allArgs_true es]
  | .asContract _ es b => by simp [Expr.all, allArgs_true es, b.all_true]
  | .restrict o _ es b => by simp [Expr.all, o.all_true, allArgs_true es, b.all_true]
theorem allArgs_true : ∀ es : List Expr, allArgs (fun _ => true) es = true
  | [] => rfl
  | e :: es => by simp [allArgs, e.all_true, allArgs_true es]
end

theorem Kept.if {P : State → Prop} (hP : Kept P) : KeptIf (fun _ _ => true) P := ⟨fun c o v s _ => hP.op c o v s, hP.clear, hP.add⟩

/-- One step of a call: if what it calls keeps `P`, so does the call. -/
theorem callN_step {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {w : World} {d : Nat}
    (hh : ∀ inter ctx p f vs s, inter = true ∨ ctx.self = p → P s → (callN w d inter ctx p f vs s).Leaves P)
    {inter : Bool} {ctx : Ctx} {p : Principal} {f : String} (args : List Value) {s : State}
    (hq : ∀ fd, w.find p f = some fd → fd.body.all (q (callee inter ctx p).self) = true) (hs : P s) :
    (callN w (d + 1) inter ctx p f args s).Leaves P := by
  rw [callN_succ]
  split
  · trivial
  · rename_i hf
    split
    · trivial
    · split
      · trivial
      · split
        · exact closeCall_keeps (eval_keeps hP hh _ _ _ s (hq _ hf) hs) hs
        · exact hs

/-- Whatever a call does in a world whose built-ins `q` accepts, `P` still holds after it, however it ends. Like every call that a
contract makes, one that isn't a `contract-call?` has to stay in the contract. -/
theorem callN_keepsIf {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {w : World} (hw : w.allOps q = true) :
    ∀ (d : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String) (args : List Value) (s : State),
      inter = true ∨ ctx.self = p → P s → (callN w d inter ctx p f args s).Leaves P
  | 0, _, _, _, _, _, _, _, _ => by rw [callN_zero]; trivial
  | d + 1, inter, ctx, p, f, args, s, hi, hs => by
    refine callN_step hP (callN_keepsIf hP hw d) args (fun fd hf => ?_) hs
    have : (callee inter ctx p).self = p := by cases inter <;> simp_all [callee]
    rw [this]; exact World.allOps_find hw hf

theorem World.allOps_true (w : World) : w.allOps (fun _ _ => true) = true := by simp [World.allOps, Expr.all_true]

/-- Whatever a call does, in any world of contracts, `P` still holds after it, however it ends. -/
theorem callN_keeps {P : State → Prop} (hP : Kept P) (w : World) : ∀ (d : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String)
    (args : List Value) (s : State), P s → (callN w d inter ctx p f args s).Leaves P
  | 0, _, _, _, _, _, _, _ => by rw [callN_zero]; trivial
  | d + 1, _, _, _, _, args, _, hs => callN_step hP.if (callN_keepsIf hP.if w.allOps_true d) args (fun fd _ => fd.body.all_true) hs

theorem Out.Leaves.result {P : State → Prop} {x : Out Value} {s : State} (h : x.Leaves P) (hs : P s) : P (x.result s).2 := by
  cases x <;> first | exact h | exact hs

theorem transact_keepsIf {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {w : World} (hw : w.allOps q = true) {d : Nat}
    {sender p : Principal} {f : String} {args : List Value} {s : State} (hs : P s) : P ((transact w d sender p f args s).result s).2 := by
  refine Out.Leaves.result ?_ hs
  unfold transact; split
  · exact callN_keepsIf hP hw d _ _ _ _ _ s (.inl rfl) hs
  · trivial

theorem transact_keeps {P : State → Prop} (hP : Kept P) {w : World} {d : Nat} {sender p : Principal} {f : String} {args : List Value}
    {s : State} (hs : P s) : P ((transact w d sender p f args s).result s).2 := transact_keepsIf hP.if w.allOps_true hs

/-- Nor does deploying a contract, if it sets variables only as `P` allows. -/
theorem deployGo_keepsIf {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {w : World} (hw : w.allOps q = true) {d : Nat}
    {c : Contract} (hv : ∀ s n v, (lookup c.decls.vars n).all (·.holds v) = true → P s → P (s.setVar c.id n v)) :
    ∀ xs s, (∀ x ∈ xs, x.2.all (q c.id) = true) → P s → (deploy.go w d c xs s).Leaves P := by
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    obtain ⟨n, e⟩ := x
    intro s hx hs
    have ih := fun s => ih s fun x h => hx x (.tail _ h)
    refine (eval_keeps hP (callN_keepsIf hP hw d) _ _ e s (hx _ (.head _)) hs).step fun v t ht => ?_
    cases n with
    | none => exact ih t ht
    | some n =>
      dsimp only
      split
      · exact ih _ (hv _ _ _ ‹_› ht)
      · exact ht

theorem deployGo_keeps {P : State → Prop} (hP : Kept P) {w : World} {d : Nat} {c : Contract} (xs) (s : State) (hs : P s) :
    (deploy.go w d c xs s).Leaves P :=
  deployGo_keepsIf hP.if w.allOps_true (fun s n v _ h => hP.var s c.id n v h) xs s (fun x _ => x.2.all_true) hs

theorem deploy_keepsIf {q : Principal → Op → Bool} {P : State → Prop} (hP : KeptIf q P) {w : World} (hw : w.allOps q = true) {d : Nat}
    {c : Contract} (hc : ∀ x ∈ c.init, x.2.all (q c.id) = true)
    (hv : ∀ s n v, (lookup c.decls.vars n).all (·.holds v) = true → P s → P (s.setVar c.id n v)) {s : State} (hs : P s) :
    (deploy w d c s).Leaves P := by
  have := deployGo_keepsIf hP hw (d := d) hv c.init s hc hs
  unfold deploy
  cases h : deploy.go w d c c.init s <;> rw [h] at this <;> first | exact this | exact hs

theorem deploy_keeps {P : State → Prop} (hP : Kept P) {w : World} {d : Nat} {c : Contract} {s : State} (hs : P s) :
    (deploy w d c s).Leaves P :=
  deploy_keepsIf hP.if w.allOps_true (fun x _ => x.2.all_true) (fun s n v _ h => hP.var s c.id n v h) hs

/-! ## Balances -/

/-- The balances of every token add up to at most its supply, which fits 128 bits, and those of STX to at most all there are. -/
structure Balanced (s : State) : Prop where
  ft : ∀ c t, SumAtMost (s.ft c t) (s.supply c t)
  supply : ∀ c t, s.supply c t ≤ maxUint
  stx : SumAtMost s.stx s.stxSupply
  stxSupply : s.stxSupply ≤ maxUint

namespace Balanced
variable {s : State}

/-- Two accounts together have at most the supply, so a transfer between them can't overflow. -/
theorem two (h : Balanced s) (c : Principal) (t : String) {a b : Principal} (hab : a ≠ b) : s.ft c t a + s.ft c t b ≤ s.supply c t := by
  simpa using h.ft c t [a, b] (by simpa using hab)
theorem fits (h : Balanced s) (c : Principal) (t : String) {src dst : Principal} (hab : src ≠ dst) {a : Nat} (ha : a ≤ s.ft c t src) :
    s.ft c t dst + a ≤ maxUint := by
  have := h.two c t hab; have := h.supply c t; omega
theorem stxTwo (h : Balanced s) {a b : Principal} (hab : a ≠ b) : s.stx a + s.stx b ≤ s.stxSupply := by
  simpa using h.stx [a, b] (by simpa using hab)
theorem stxFits (h : Balanced s) {src dst : Principal} (hab : src ≠ dst) {a : Nat} (ha : a ≤ s.stx src) : s.stx dst + a ≤ maxUint := by
  have := h.stxTwo hab; have := h.stxSupply; omega

/-- Only the balances and supplies matter. -/
theorem congr {t : State} (h : Balanced s) (h1 : t.ft = s.ft) (h2 : t.supply = s.supply) (h3 : t.stx = s.stx) (h4 : t.stxSupply = s.stxSupply) :
    Balanced t := ⟨by rw [h1, h2]; exact h.ft, by rw [h2]; exact h.supply, by rw [h3, h4]; exact h.stx, by rw [h4]; exact h.stxSupply⟩

/-- A change of one token: its balances still add up to at most its supply. -/
theorem token {t : State} (h : Balanced s) (c : Principal) (n : String) (h1 : ∀ c' n', ¬(c' = c ∧ n' = n) → t.ft c' n' = s.ft c' n')
    (h2 : ∀ c' n', ¬(c' = c ∧ n' = n) → t.supply c' n' = s.supply c' n') (h3 : t.stx = s.stx) (h4 : t.stxSupply = s.stxSupply)
    (hs : SumAtMost (t.ft c n) (t.supply c n)) (hm : t.supply c n ≤ maxUint) : Balanced t where
  ft c' n' := if e : c' = c ∧ n' = n then by rw [e.1, e.2]; exact hs else by rw [h1 _ _ e, h2 _ _ e]; exact h.ft c' n'
  supply c' n' := if e : c' = c ∧ n' = n then by rw [e.1, e.2]; exact hm else by rw [h2 _ _ e]; exact h.supply c' n'
  stx := by rw [h3, h4]; exact h.stx
  stxSupply := by rw [h4]; exact h.stxSupply
end Balanced

/-- Taking `a` from `src` and giving it to `dst` leaves the total as it was. -/
theorem SumAtMost.transfer {f g : Principal → Nat} {t a : Nat} {src dst : Principal} (h : SumAtMost f t) (hne : src ≠ dst) (ha : a ≤ f src)
    (h1 : g src = f src - a) (h2 : g dst = f dst + a) (h3 : ∀ p, p ≠ src → p ≠ dst → g p = f p) : SumAtMost g t :=
  h.setMany (l := [src, dst]) (up := fun p => if p = dst then a else 0) (down := fun p => if p = src then a else 0)
    (by simpa using hne) (fun x hx => by simp at hx; exact h3 x hx.1 hx.2)
    (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [h1]; simp [hne]; omega
      · rw [h2]; simp [Ne.symm hne])
    (by simp [hne, Ne.symm hne])

theorem balanced_kept : Kept Balanced where
  var _ _ _ _ h := h.congr rfl rfl rfl rfl
  clear _ h := h.congr rfl rfl rfl rfl
  add _ _ h := h.congr rfl rfl rfl rfl
  op ctx o vs s h := by
    by_cases hw : ∀ c ∈ o.writes ctx.self, (∃ p n, c = .var p n) ∨ (∃ p n, c = .map p n) ∨ ∃ p n, c = .nft p n
    · -- nothing that matters is written
      refine (evalOp_leaves (.changedOnly (o.writes ctx.self)) (fun _ => id) .refl).imp fun t ht => h.congr ?_ ?_ ?_ ?_
      · funext c n; exact ht.ft c n fun hc => by rcases hw _ hc with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      · funext c n; exact ht.supply c n fun hc => by rcases hw _ hc with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ht.stx fun hc => by rcases hw _ hc with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      · exact ht.stxSupply fun hc => by rcases hw _ hc with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
    · cases o
      case ftTransfer n =>
        unfold evalOp; split <;> try trivial
        rename_i a src dst e; cases e
        split; · exact h
        split; · exact h
        split; · exact h
        rename_i hne ha
        split; rotate_left; · exact h
        split; · exact h
        have ha : a ≤ s.ft ctx.self n src := by omega
        refine h.token ctx.self n (fun c' n' e => ?_) (fun _ _ _ => rfl) rfl rfl ?_ (h.supply _ _)
        · funext q
          have e' : ∀ x, ¬(c' = ctx.self ∧ n' = n ∧ q = x) := fun x y => e ⟨y.1, y.2.1⟩
          simp [State.move, State.setFt, e']
        · refine (h.ft ctx.self n).transfer hne ha ?_ ?_ fun q h1 h2 => ?_
          · simp [State.move, State.setFt, hne]
          · simp [State.move, State.setFt]
          · simp [State.move, State.setFt, h1, h2]
      case ftMint n cap =>
        unfold evalOp; split <;> try trivial
        rename_i a dst e; cases e
        split; · exact h
        split; rotate_left; · exact h
        split; · exact h
        rename_i hm _
        refine h.token ctx.self n (fun c' n' e => ?_) (fun c' n' e => ?_) rfl rfl ?_ ?_
        · funext q
          have e' : ¬(c' = ctx.self ∧ n' = n ∧ q = dst) := fun y => e ⟨y.1, y.2.1⟩
          simp [State.setSupply, State.setFt, e']
        · simp [State.setSupply, State.setFt, e]
        · refine (h.ft ctx.self n).set dst (fun q hq => ?_) ?_
          · simp [State.setSupply, State.setFt, hq]
          · simp [State.setSupply, State.setFt]; omega
        · simpa [State.setSupply, State.setFt] using hm
      case ftBurn n =>
        unfold evalOp; split <;> try trivial
        rename_i a src e; cases e
        split; · exact h
        split; · exact h
        split; rotate_left; · exact h
        split; · exact h
        rename_i ha hm _
        have := h.supply ctx.self n
        refine h.token ctx.self n (fun c' n' e => ?_) (fun c' n' e => ?_) rfl rfl ?_ ?_
        · funext q
          have e' : ¬(c' = ctx.self ∧ n' = n ∧ q = src) := fun y => e ⟨y.1, y.2.1⟩
          simp [State.move, State.setSupply, State.setFt, e']
        · simp [State.move, State.setSupply, State.setFt, e]
        · refine (h.ft ctx.self n).set src (fun q hq => ?_) ?_
          · simp [State.move, State.setSupply, State.setFt, hq]
          · simp [State.move, State.setSupply, State.setFt]; omega
        · simp [State.move, State.setSupply, State.setFt]; omega
      case stxTransfer =>
        unfold evalOp; split <;> try trivial
        rename_i a src dst _ _
        split; · exact h
        split; · exact h
        split; · exact h
        split; · exact h
        rename_i hne _ ha
        split; rotate_left; · exact h
        have ha : a ≤ s.stx src := by omega
        refine ⟨h.ft, h.supply, h.stx.transfer hne ha ?_ ?_ fun q h1 h2 => ?_, h.stxSupply⟩
        · simp [State.moveStx, State.setStx, hne]
        · simp [State.moveStx, State.setStx]
        · simp [State.moveStx, State.setStx, h1, h2]
      case stxBurn =>
        unfold evalOp; split <;> try trivial
        rename_i a src e; cases e
        split; · exact h
        split; · exact h
        split; · exact h
        have := h.stx.one src
        have := h.stxSupply
        refine ⟨h.ft, h.supply, h.stx.set src (fun q hq => ?_) ?_, ?_⟩
        · simp [State.moveStx, State.setStxSupply, State.setStx, hq]
        · simp [State.moveStx, State.setStxSupply, State.setStx]; omega
        · simp [State.moveStx, State.setStxSupply, State.setStx]; omega
      all_goals
        refine absurd (fun c hc => ?_) hw
        first
          | (simp only [Op.writes, List.not_mem_nil] at hc; done)
          | (simp only [Op.writes, List.mem_singleton] at hc; subst hc; simp)

/-- No transaction, of any contract, breaks it. -/
theorem Balanced.transact {w : World} {d : Nat} {sender p : Principal} {f : String} {args : List Value} {s : State} (h : Balanced s) :
    Balanced ((Clarity.transact w d sender p f args s).result s).2 := transact_keeps balanced_kept h

/-- No deployment does either. -/
theorem Balanced.deploy {w : World} {d : Nat} {c : Contract} {s : State} (h : Balanced s) :
    (Clarity.deploy w d c s).Leaves Balanced := deploy_keeps balanced_kept h

/-- An empty chain is balanced. -/
theorem Balanced.empty : Balanced Parse.emptyState :=
  ⟨fun _ _ => .zero fun _ => rfl, fun _ _ => Nat.zero_le _, .zero fun _ => rfl, Nat.zero_le _⟩

end Clarity
