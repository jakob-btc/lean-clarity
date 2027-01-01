import Clarity.Guards
import Clarity.Invariant

/-!
# Next to contracts that aren't known

A function that pays a token which its caller names calls a contract that nobody knows when the proof is written. `changesOnly` refuses such a
function. `changesHere w out p f cells` accepts it, and `out` lists the functions that it may call outside `w`. Then `contractCall_changesHere`
proves that a call changes nothing in the contracts of `w` except `cells`, under one assumption: `LeavesAlone w o out`, which says that these
functions of the other contracts `o` leave `w` alone. It is false for a contract that calls back into `w` and changes something there.

`contractCall_fails_past` is for a check that comes after such calls: to show that a call fails there, the steps before the check can be left out.

Who a function works for needs no assumption: see `contractCall_only_append`.
-/
namespace Clarity

/-- The contracts of `w` have the same variables, maps and tokens in `t` as in `s`, except perhaps in `cells`. This says nothing about STX or about
the storage of other contracts. -/
structure SameHere (w : World) (cells : List Cell) (s t : State) : Prop where
  var : ∀ c ∈ w.ids, ∀ n, .var c n ∉ cells → t.var c n = s.var c n
  map : ∀ c ∈ w.ids, ∀ n, .map c n ∉ cells → t.map c n = s.map c n
  ft : ∀ c ∈ w.ids, ∀ n, .ft c n ∉ cells → t.ft c n = s.ft c n
  supply : ∀ c ∈ w.ids, ∀ n, .supply c n ∉ cells → t.supply c n = s.supply c n
  nft : ∀ c ∈ w.ids, ∀ n, .nft c n ∉ cells → t.nft c n = s.nft c n

/-- **The assumption about other contracts.** When a contract of `w` calls one of the functions `out` of a contract outside `w`, the variables, maps
and tokens of `w` are the same afterwards. This is about all contracts of `o`, in any state and with any arguments and signer. If one of them breaks
it, a theorem that assumes it says nothing, not even about a call that only names another one. -/
def LeavesAlone (w o : World) (out : List String) : Prop :=
  ∀ d ctx p f args s, ctx.self ∈ w.ids → p ∉ w.ids → f ∈ out → (callN (w ++ o) d true ctx p f args s).Leaves (SameHere w [] s)

theorem Tracks.here (w : World) (cells : List Cell) : Tracks cells (SameHere w cells) where
  only h := ⟨fun c _ => h.var c, fun c _ => h.map c, fun c _ => h.ft c, fun c _ => h.supply c, fun c _ => h.nft c⟩
  trans a b := ⟨fun c hc n h => (b.var c hc n h).trans (a.var c hc n h), fun c hc n h => (b.map c hc n h).trans (a.map c hc n h),
    fun c hc n h => (b.ft c hc n h).trans (a.ft c hc n h), fun c hc n h => (b.supply c hc n h).trans (a.supply c hc n h),
    fun c hc n h => (b.nft c hc n h).trans (a.nft c hc n h)⟩
theorem SameHere.refl {w : World} {cells : List Cell} {s : State} : SameHere w cells s s := (Tracks.here w cells).refl
theorem SameHere.mono {w : World} {cells cells' : List Cell} {s t : State} (a : SameHere w cells s t) (h : ∀ c ∈ cells, c ∈ cells') :
    SameHere w cells' s t :=
  ⟨fun c hc n hn => a.var c hc n (hn ∘ h _), fun c hc n hn => a.map c hc n (hn ∘ h _), fun c hc n hn => a.ft c hc n (hn ∘ h _),
    fun c hc n hn => a.supply c hc n (hn ∘ h _), fun c hc n hn => a.nft c hc n (hn ∘ h _)⟩

/-! ## The check -/

section
variable (w : World) (out : List String)

/-- A call to `f` with these arguments, as far as they are known, writes only `cells` in `w` and calls only the functions `out` outside it, if the
functions in `again` do. Calls are followed `n` deep. -/
def callHere (again : List Fn) (cells : List Cell) : (n : Nat) → Principal → String → List (Option Value) → Bool
  | n, p, f, vs => if p ∈ w.ids then again.contains (p, f) || match n, w.find p f with
      | n + 1, some fd => fd.body.inside w out.contains cells (callHere again cells n) p (fd.params.zip vs)
      | _, _ => false
    else out.contains f

/-- The same of the body of `g`, for any arguments. -/
def bodyHere (again : List Fn) (cells : List Cell) (g : Fn) : Bool := match w.find g.1 g.2 with
  | none => false
  | some fd => fd.body.inside w out.contains cells (callHere w out again cells 30) g.1 (fd.params.zip [])

/-- The functions that `g` can reach and that can reach themselves, by the names of what they call through a trait. -/
def loops (g : Fn) : List Fn :=
  let next (g : Fn) := match w.find g.1 g.2 with | none => [] | some fd => fd.body.calls w g.1
  (reached w everyCall [g] []).filter fun g => (reached w everyCall (next g) []).contains g

/-- No call to `f` in contract `p` can change anything in `w` except `cells`, as long as the functions `out` of other contracts change nothing there.
It calls no others outside `w`. -/
def changesHere (p : Principal) (f : String) (cells : List Cell) : Bool :=
  bodyHere w out [] cells (p, f) || let again := loops w (p, f)
    bodyHere w out again cells (p, f) && again.all (bodyHere w out again cells)
end

/-! ## Why that is enough -/

section
variable {w o : World} {out : List String} {again : List Fn} {cells : List Cell}

/-- What calls from a contract of `w` must satisfy. -/
abbrev KeepsHere (w : World) (out : List String) (again : List Fn) (cells : List Cell) (n : Nat) (h : Caller) : Prop :=
  HandlerKeeps w out.contains (·.self ∈ w.ids) (SameHere w cells) (callHere w out again cells n) h

theorem callHere_out {n p f vs} (h : callHere w out again cells n p f vs = true) (hp : p ∉ w.ids) : out.contains f = true := by
  unfold callHere at h; rwa [ite_eq_right hp] at h

theorem eval_here {d n : Nat} {ctx : Ctx} (ih : KeepsHere w out again cells n (callN (w ++ o) d)) (hs : ctx.self ∈ w.ids) {k : Known}
    {env : List (String × Value)} (hk : k.Of env) {e : Expr} (he : e.inside w out.contains cells (callHere w out again cells n) ctx.self k = true)
    {s t : State} (ht : SameHere w cells s t) : (eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ctx env e t).Leaves (SameHere w cells s) :=
  eval_leaves (.here w cells) ih (fun _ h => h) (fun _ _ _ => callHere_out) ctx hs k env hk e t he ht

private theorem callee_self {inter : Bool} {ctx : Ctx} {p : Principal} (hi : inter = true ∨ ctx.self = p) : (callee inter ctx p).self = p := by
  unfold callee; split
  · rfl
  · exact hi.resolve_left ‹_›

unseal callN in
private theorem body_leaves {d n : Nat} {inter : Bool} {ctx : Ctx} {p : Principal} {f : String} {os : List (Option Value)} {args : List Value} {s : State}
    (ih : KeepsHere w out again cells n (callN (w ++ o) d)) (hp : p ∈ w.ids)
    (hb : ∀ fd, w.find p f = some fd → fd.body.inside w out.contains cells (callHere w out again cells n) p (fd.params.zip os) = true)
    (ha : Agree os args) (hi : inter = true ∨ ctx.self = p) : (callN (w ++ o) (d + 1) inter ctx p f args s).Leaves (SameHere w cells s) := by
  show Out.Leaves _ (match (w ++ o).find p f with | none => _ | some fd => _)
  rw [find_ours hp]
  split
  · trivial
  · rename_i fd hfd
    split
    · trivial
    · split
      · trivial
      · rename_i env henv
        split
        case isFalse => exact .refl
        have hs := callee_self hi
        exact (eval_here ih (by rw [hs]; exact hp) (ha.bindParams henv) (by rw [hs]; exact hb fd hfd) .refl).closeCall (.here w cells)

private theorem bodyHere_at {g : Fn} (h : bodyHere w out again cells g = true) : ∀ fd, w.find g.1 g.2 = some fd →
    fd.body.inside w out.contains cells (callHere w out again cells 30) g.1 (fd.params.zip []) = true := by
  intro fd hfd; rw [bodyHere, hfd] at h; exact h

theorem callN_here (calm : LeavesAlone w o out) (hl : ∀ g ∈ again, bodyHere w out again cells g = true) :
    ∀ d n, KeepsHere w out again cells n (callN (w ++ o) d)
  | 0, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [callN_zero]; trivial
  | d + 1, n => fun inter ctx p f os args s hc hf hn ha hi => by
    by_cases hp : p ∈ w.ids
    case neg =>
      rcases hi with rfl | rfl
      · exact (calm _ _ _ _ _ _ hc hp (List.contains_iff_mem.1 (hn hp))).imp fun _ h => h.mono (by simp)
      · exact absurd hc hp
    by_cases hg : (p, f) ∈ again
    case pos => exact body_leaves (callN_here calm hl d 30) hp (bodyHere_at (hl _ hg)) (os := []) trivial hi
    cases hfd : w.find p f with
    | none => rw [callN_succ, find_ours hp, hfd]; trivial
    | some fd =>
      by_cases hlen : fd.params.length = args.length
      · have := hf fd hfd hlen
        unfold callHere at this
        cases n with
        | zero => simp [hp, hg] at this
        | succ n =>
          refine body_leaves (callN_here calm hl d n) hp (fun fd' h' => ?_) ha hi
          simpa [hp, hg, h'] using this
      · rw [callN_succ, find_ours hp, hfd]
        have : bindParams fd.params args = none := Option.eq_none_iff_forall_not_mem.2 fun e h => hlen (bindParams_length h)
        simp only [this]; split <;> trivial

private theorem ids_of_find {p : Principal} {f : String} {fd : FnDef} (h : w.find p f = some fd) : p ∈ w.ids := by
  obtain ⟨c, hc, rfl, _⟩ := find_some h; exact List.mem_map_of_mem hc

/-- **A function that passes `changesHere` changes only those cells of the contracts of `w`**, for every caller, argument and state, if the functions
`out` of other contracts leave `w` alone. -/
theorem callN_changesHere {p : Principal} {f : String} (h : changesHere w out p f cells = true) (calm : LeavesAlone w o out)
    (d : Nat) (ctx : Ctx) (args : List Value) (s : State) : (callN (w ++ o) d true ctx p f args s).Leaves (SameHere w cells s) := by
  suffices ∀ again, (∀ g ∈ again, bodyHere w out again cells g = true) → bodyHere w out again cells (p, f) = true →
      (callN (w ++ o) d true ctx p f args s).Leaves (SameHere w cells s) by
    simp only [changesHere, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    exact h.elim (this [] (by simp)) fun h => this _ h.2 h.1
  intro again hl h
  have hp : p ∈ w.ids := by
    cases hf : w.find p f with
    | none => simp [bodyHere, hf] at h
    | some fd => exact ids_of_find hf
  cases d with
  | zero => rw [callN_zero]; trivial
  | succ d => exact body_leaves (callN_here calm hl d 30) hp (bodyHere_at h) (os := []) trivial (.inl rfl)

/-- `callN_changesHere` for a call in a transaction. -/
theorem contractCall_changesHere {p : Principal} {f : String} (h : changesHere w out p f cells = true) (calm : LeavesAlone w o out)
    (d : Nat) (sender caller : Principal) (args : List Value) (s : State) :
    (contractCall (w ++ o) d sender caller p f args s).Leaves (SameHere w cells s) := callN_changesHere h calm d ⟨sender, caller, caller⟩ args s

/-- Does none of the functions `out` in `o` write in `w`, or call a contract that isn't here? -/
def leavesAlone (w o : World) (out : List String) : Bool := o.all fun c => c.fns.all fun f => !out.contains f.1 ||
  changesOnly (w ++ o) c.id f.1 ((cellsWritten (w ++ o) c.id f.1).filter fun c => !(c.owner.any w.ids.contains))

/-- **For other contracts that are known, the assumption can be checked**: if `o` is a list of contracts, rather than any.
The chain then has only these and `w`, and a call to another one has no answer. -/
theorem LeavesAlone.of (h : leavesAlone w o out = true) : LeavesAlone w o out := by
  intro d ctx p f args s _ hp hf
  cases hfd : (w ++ o).find p f with
  | none => cases d with
    | zero => rw [callN_zero]; trivial
    | succ d => rw [callN_succ, hfd]; trivial
  | some fd =>
    obtain ⟨c, hc, rfl, hl⟩ := find_some hfd
    have hc := (List.mem_append.1 hc).resolve_left fun h => hp (List.mem_map_of_mem h)
    have := List.all_eq_true.1 (List.all_eq_true.1 h c hc) _ (lookup_mem hl)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    refine (callN_changesOnly (this.resolve_left (· hf)) d ctx args s).imp fun t k => ?_
    have n : ∀ x : Cell, (∃ q ∈ w.ids, x.owner = some q) → x ∉ (cellsWritten (w ++ o) c.id f).filter fun c => !(c.owner.any w.ids.contains) := by
      rintro x ⟨q, hq, e⟩ hx
      have := (List.mem_filter.1 hx).2
      simp [e, hq] at this
    exact ⟨fun c hc m _ => k.var c m (n _ ⟨c, hc, rfl⟩), fun c hc m _ => k.map c m (n _ ⟨c, hc, rfl⟩), fun c hc m _ => k.ft c m (n _ ⟨c, hc, rfl⟩),
      fun c hc m _ => k.supply c m (n _ ⟨c, hc, rfl⟩), fun c hc m _ => k.nft c m (n _ ⟨c, hc, rfl⟩)⟩
end

/-! ## A check that comes after other steps

A body is a row of steps, each a `let` or an expression whose value isn't used. If the steps before a check can't end the function with a success,
then the call fails whenever the rest does. -/

/-- The expression without its first `n` steps. -/
@[clar_find] def Expr.past : Nat → Expr → Expr
  | n + 1, .let1 _ _ b | n + 1, .seq _ b => b.past n
  | _, e => e
@[clar_find] theorem Expr.past_zero (e : Expr) : e.past 0 = e := by cases e <;> rfl

/-- The first `n` steps change only `cells` in `w`, can end the function only with an error or `none`, and give none of the names in `keep` a new
value. Outside `w` they call only the functions `out`. -/
def Expr.harmlessTo (w : World) (out : List String) (cells : List Cell) (self : Principal) (keep : List String) : Nat → Expr → Bool
  | n + 1, .let1 x a b => !keep.contains x && step a && b.harmlessTo w out cells self keep n
  | n + 1, .seq a b => step a && b.harmlessTo w out cells self keep n
  | 0, _ => true
  | _, _ => false
where step (a : Expr) : Bool := a.inside w out.contains cells (callHere w out [] cells 30) self [] && a.returnsErr

theorem Out.Fails.closeCall {r : Out Value} (h : r.Fails) {k : FnKind} {s : State} : (closeCall k s r).Fails := by
  cases r with
  | ok v | ret v => rcases h with rfl | ⟨e, rfl⟩ <;> cases k <;> first | trivial | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | abort | stuck => cases k <;> trivial

section
variable {w o : World} {out : List String} {cells : List Cell}

/-- **An expression fails if it does without its first `n` steps**, whatever these do within `cells`. The names in `keep` still have the same value. -/
theorem eval_fails_past (calm : LeavesAlone w o out) {d : Nat} {ctx : Ctx} (hs : ctx.self ∈ w.ids) {s : State} (keep : List String) :
    ∀ (n : Nat) {e : Expr} {env : List (String × Value)} {t : State}, e.harmlessTo w out cells ctx.self keep n = true → SameHere w cells s t →
    (∀ env' t', (∀ x ∈ keep, lookup env' x = lookup env x) → SameHere w cells s t' →
      (eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ctx env' (e.past n) t').Fails) →
    (eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ctx env e t).Fails := by
  have step : ∀ {a : Expr} {env : List (String × Value)} {t : State} {g : Value → State → Out Value},
      Expr.harmlessTo.step w out cells ctx.self a = true → SameHere w cells s t → (∀ v t', SameHere w cells s t' → (g v t').Fails) →
      ((eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ctx env a t).bind g).Fails := by
    intro a env t g ha ht hg
    simp only [Expr.harmlessTo.step, Bool.and_eq_true] at ha
    have h1 := eval_here (env := env) (callN_here calm (by simp) d 30) hs (k := []) (fun _ _ h => by cases h) ha.1 ht
    have h2 := eval_returnsErr (h := callN (w ++ o) d) (fit := (w ++ o).fit) (callN_closes _ _) ctx env a t ha.2
    revert h1 h2
    cases eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ctx env a t with
    | ok v t' => exact fun h1 _ => hg v t' h1
    | ret v t' => exact fun _ h2 => h2
    | abort | stuck => exact fun _ _ => trivial
  intro n
  induction n with
  | zero => intro e env t _ ht h; cases e <;> exact h env t (fun _ _ => rfl) ht
  | succ n ih =>
    intro e env t he ht h
    cases e <;> try (simp [Expr.harmlessTo] at he; done)
    case let1 x a b =>
      simp only [Expr.harmlessTo, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at he
      rw [eval]
      refine step he.1.2 ht fun v t' ht' => ih he.2 ht' fun env' t'' hk => h env' t'' fun y hy => ?_
      rw [hk y hy, lookup, ite_eq_right (fun (e : y = x) => he.1.1 (e ▸ hy))]
    case seq a b =>
      simp only [Expr.harmlessTo, Bool.and_eq_true] at he
      rw [eval]
      exact step he.1 ht fun v t' ht' => ih he.2 ht' h

/-- **A call fails if its body does without its first `n` steps**, whatever these do within `cells`. `env` has the arguments, and the names in `keep`
still have the same value in `env'`. With `n = 0`, this is about the whole body. -/
theorem callN_fails_past {p : Principal} {f : String} {fd : FnDef} (hf : w.find p f = some fd) (calm : LeavesAlone w o out) (n : Nat)
    (keep : List String) (h : fd.body.harmlessTo w out cells p keep n = true) {d : Nat} {inter : Bool} {ctx : Ctx} (hi : inter = true ∨ ctx.self = p)
    {args : List Value} {s : State}
    (rest : ∀ d env env' t, bindParams fd.params args = some env → takes fd.types args = true → (∀ x ∈ keep, lookup env' x = lookup env x) →
      SameHere w cells s t → (eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ (callee inter ctx p) env' (fd.body.past n) t).Fails) :
    (callN (w ++ o) d inter ctx p f args s).Fails := by
  cases d with
  | zero => rw [callN_zero]; trivial
  | succ d =>
    rw [callN_succ, find_append hf]
    simp only
    split
    · trivial
    split
    · trivial
    split
    · have hs := callee_self hi
      exact (eval_fails_past calm (by rw [hs]; exact ids_of_find hf) keep n (by rw [hs]; exact h) .refl fun env' t hk ht => rest d _ env' t ‹_› ‹_› hk ht).closeCall
    · trivial

/-- `callN_fails_past` for a call in a transaction. -/
theorem contractCall_fails_past {p : Principal} {f : String} {fd : FnDef} (hf : w.find p f = some fd) (calm : LeavesAlone w o out) (n : Nat)
    (keep : List String) (h : fd.body.harmlessTo w out cells p keep n = true) {d : Nat} {sender caller : Principal} {args : List Value} {s : State}
    (rest : ∀ d env env' t, bindParams fd.params args = some env → takes fd.types args = true → (∀ x ∈ keep, lookup env' x = lookup env x) →
      SameHere w cells s t → (eval ⟨callN (w ++ o) d, (w ++ o).fit⟩ ⟨sender, caller, p⟩ env' (fd.body.past n) t).Fails) :
    (contractCall (w ++ o) d sender caller p f args s).Fails := callN_fails_past hf calm n keep h (.inl rfl) rest
end

end Clarity
