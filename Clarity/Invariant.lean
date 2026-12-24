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

/-- Built-ins keep `P`, and so does opening or closing an `as-contract?`, which only touches the record of tokens moved. -/
structure Kept (P : State → Prop) : Prop where
  op : ∀ ctx o vs s, P s → (evalOp ctx o vs s).Leaves P
  clear : ∀ s, P s → P s.clearMoved
  add : ∀ s m, P s → P (s.addMoved m)

section
variable {P : State → Prop} (hP : Kept P) {h : Caller} {fit : TraitId → Principal → String → Fit} (hh : ∀ inter ctx p f vs s, P s → (h inter ctx p f vs s).Leaves P)

theorem closeCall_keeps {r : Out Value} {k : FnKind} {s : State} (h : r.Leaves P) (hs : P s) : (closeCall k s r).Leaves P := by
  cases r with
  | ok v t | ret v t => cases k <;> first
      | exact h
      | exact hs
      | (cases v <;> first | exact h | exact hs | trivial)
  | abort e t => cases k <;> first | exact h | exact hs
  | stuck => trivial

include hP in
theorem closeAsContract_keeps {r : Out Value} {o as s} (h : r.Leaves P) (hs : P s) : (closeAsContract o as s r).Leaves P := by
  cases r <;> simp only [closeAsContract] <;> first
    | trivial
    | (split
       · exact hP.add _ _ h
       · split
         · exact hs
         · exact hP.add _ _ h)

include hh in
theorem foldVals_keeps (ctx : Ctx) (f : String) : ∀ (vs : List Value) (a : Value) (s : State), P s → (foldVals h ctx f vs a s).Leaves P
  | [], _, _, hs => hs
  | _ :: vs, _, _, hs => (hh _ _ _ _ _ _ hs).step fun a t ht => foldVals_keeps ctx f vs a t ht

include hh in
theorem mapVals_keeps (ctx : Ctx) (f : String) : ∀ (rows : List (List Value)) (s : State), P s → (mapVals h ctx f rows s).Leaves P
  | [], _, hs => hs
  | _ :: rows, _, hs => (hh _ _ _ _ _ _ hs).step fun _ t ht => (mapVals_keeps ctx f rows t ht).step fun _ _ hu => hu

include hh in
theorem filterVals_keeps (ctx : Ctx) (f : String) : ∀ (vs : List Value) (s : State), P s → (filterVals h ctx f vs s).Leaves P
  | [], _, hs => hs
  | _ :: vs, _, hs => (hh _ _ _ _ _ _ hs).step fun _ t ht => by
      split
      · exact (filterVals_keeps ctx f vs t ht).step fun _ _ hu => hu
      · trivial

set_option linter.unusedSectionVars false in
include hP hh in
mutual
theorem eval_keeps (ctx : Ctx) (env : List (String × Value)) : ∀ (e : Expr) (s : State), P s → (eval ⟨h, fit⟩ ctx env e s).Leaves P
  | .lit _, _, hs => hs
  | .var _, _, hs => by rw [eval]; split <;> first | exact hs | trivial
  | .let1 _ a b, s, hs | .seq a b, s, hs => (eval_keeps ctx env a s hs).step fun _ t ht => eval_keeps ctx _ b t ht
  | .ret a, s, hs => (eval_keeps ctx env a s hs).step fun _ _ ht => ht
  | .ite a b c, s, hs => (eval_keeps ctx env a s hs).step fun _ t ht => by
      split
      · split
        · exact eval_keeps ctx env b t ht
        · exact eval_keeps ctx env c t ht
      · trivial
  | .op _ es, s, hs => (evalArgs_keeps ctx env es s hs).step fun _ _ ht => hP.op _ _ _ _ ht
  | .tuple _ es, s, hs => (evalArgs_keeps ctx env es s hs).step fun _ _ ht => ht
  | .tryE a, s, hs => (eval_keeps ctx env a s hs).step fun _ _ ht => by split <;> first | exact ht | trivial
  | .unwrapE a b, s, hs | .unwrapErrE a b, s, hs =>
    (eval_keeps ctx env a s hs).step fun _ t ht => (eval_keeps ctx env b t ht).step fun _ _ hu => by
      split <;> first | exact hu | trivial
  | .matchOpt a _ b c, s, hs | .matchRes a _ b _ c, s, hs => (eval_keeps ctx env a s hs).step fun _ t ht => by
      split <;> first
        | exact eval_keeps ctx _ b t ht
        | exact eval_keeps ctx _ c t ht
        | trivial
  | .call _ es, s, hs | .callContract _ _ es, s, hs => (evalArgs_keeps ctx env es s hs).step fun _ _ ht => hh _ _ _ _ _ _ ht
  | .callTrait _ _ _ es, s, hs => by
    rw [eval]; split
    · exact (evalArgs_keeps ctx env es s hs).step fun _ _ ht => by
        split
        · exact ht
        · exact Fit.close_leaves _ (hh _ _ _ _ _ _ ht) ht
    · trivial
  | .asContract _ es b, s, hs => (evalArgs_keeps ctx env es s hs).step fun _ t ht => by
      split
      · exact closeAsContract_keeps hP (eval_keeps _ env b _ (hP.clear _ ht)) ht
      · trivial
  | .restrict o _ es b, s, hs => (eval_keeps ctx env o s hs).step fun _ t ht => (evalArgs_keeps ctx env es t ht).step fun _ u hu => by
      split
      · exact closeAsContract_keeps hP (eval_keeps ctx env b _ (hP.clear _ hu)) hu
      · trivial
  | .asSelf b, s, hs => eval_keeps _ env b s hs
  | .fold _ l i, s, hs => (eval_keeps ctx env l s hs).step fun _ t ht => (eval_keeps ctx env i t ht).step fun _ _ hu => by
      split
      · exact foldVals_keeps hh ctx _ _ _ _ hu
      · trivial
  | .map _ ls, s, hs => (evalArgs_keeps ctx env ls s hs).step fun _ _ ht => by
      split
      · exact (mapVals_keeps hh ctx _ _ _ ht).step fun _ _ hu => hu
      · trivial
  | .filter _ l, s, hs => (eval_keeps ctx env l s hs).step fun _ _ ht => by
      split
      · exact (filterVals_keeps hh ctx _ _ _ ht).step fun _ _ hu => hu
      · trivial
theorem evalArgs_keeps (ctx : Ctx) (env : List (String × Value)) : ∀ (es : List Expr) (s : State), P s → (evalArgs ⟨h, fit⟩ ctx env es s).Leaves P
  | [], _, hs => hs
  | e :: es, s, hs => (eval_keeps ctx env e s hs).step fun _ t ht => (evalArgs_keeps ctx env es t ht).step fun _ _ hu => hu
end
end

/-- Whatever a call does, in any world of contracts, `P` still holds after it, however it ends. -/
theorem callN_keeps {P : State → Prop} (hP : Kept P) (w : World) : ∀ (d : Nat) (inter : Bool) (ctx : Ctx) (p : Principal) (f : String)
    (args : List Value) (s : State), P s → (callN w d inter ctx p f args s).Leaves P
  | 0, _, _, _, _, _, _, _ => by rw [callN_zero]; trivial
  | d + 1, _, _, _, _, _, s, hs => by
    rw [callN_succ]
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · exact closeCall_keeps (eval_keeps hP (callN_keeps hP w d) _ _ _ s hs) hs

theorem transact_keeps {P : State → Prop} (hP : Kept P) {w : World} {d : Nat} {sender p : Principal} {f : String} {args : List Value}
    {s : State} (hs : P s) : P ((transact w d sender p f args s).result s).2 := by
  have : (transact w d sender p f args s).Leaves P := by
    unfold transact; split
    · exact callN_keeps hP w d _ _ _ _ _ s hs
    · trivial
  revert this
  cases transact w d sender p f args s <;> intro h <;> first | exact h | exact hs

/-- Nor does deploying a contract. -/
theorem deploy_keeps {P : State → Prop} (hP : Kept P) {w : World} {d : Nat} {c : Contract} {s : State} (hs : P s) :
    (deploy w d c s).Leaves P := by
  have go : ∀ xs s, P s → (deploy.go w d c xs s).Leaves P := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      obtain ⟨n, e⟩ := x
      refine fun s hs => (eval_keeps hP (callN_keeps hP w d) _ _ e s hs).step fun v t ht => ih _ ?_
      cases n with
      | none => exact ht
      | some n => exact hP.op ⟨c.id, c.id, c.id⟩ (.varSet n) [v] t ht
  have := go c.init s hs
  unfold deploy
  cases h : deploy.go w d c c.init s <;> rw [h] at this <;> first | exact this | exact hs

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
