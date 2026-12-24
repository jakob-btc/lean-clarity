import Hermetica.Tokens

/-!
# Nobody else can touch the vault's coins or claims

`outside`: a call that is not made by the vault, to any function of the other contracts, leaves the vault's claims alone and
never lowers its sBTC or hBTC. The four functions that could, `update-state` and three like it, need the protocol role.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- hBTC an owner holds. -/
theorem held_eq (s : State) (p : Principal) : held s p = s.ft token "hBTC" p := rfl

/-- What a run outside the vault leaves alone: the claims and their numbering, and at least the vault's coins. -/
structure VaultKept (s t : State) : Prop where
  claims : t.map vault "claims" = s.map vault "claims"
  numbers : t.var accounts "claim-id" = s.var accounts "claim-id"
  sbtc : spendable s vault ≤ spendable t vault
  hbtc : held s vault ≤ held t vault

/-- The cells that `VaultKept` speaks about. -/
def vaultCells : List Cell := [.map vault "claims", .var accounts "claim-id", .ft sbtc "sbtc-token", .ft token "hBTC"]

theorem VaultKept.tracks {cells : List Cell} (h : ∀ c ∈ vaultCells, c ∉ cells) : Tracks cells VaultKept where
  only c := by
    simp only [vaultCells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    refine ⟨c.map _ _ h.1, c.var _ _ h.2.1, ?_, ?_⟩
    · rw [spendable, spendable, c.ft _ _ h.2.2.1]; exact Nat.le_refl _
    · rw [held_eq, held_eq, c.ft _ _ h.2.2.2]; exact Nat.le_refl _
  trans a b := ⟨b.claims.trans a.claims, b.numbers.trans a.numbers, Nat.le_trans a.sbtc b.sbtc, Nat.le_trans a.hbtc b.hbtc⟩

theorem VaultKept.trans {s t u : State} (a : VaultKept s t) (b : VaultKept t u) : VaultKept s u :=
  (VaultKept.tracks (cells := []) (by simp)).trans a b

/-- A token's transfer between others. -/
theorem VaultKept.transfer {s t : State} {c : Principal} {k : String} {p q : Principal} {a : Nat} (hp : p ≠ vault) (hm : t.map = s.map)
    (hv : t.var = s.var) (hf : t.ft = ((s.setFt c k p (s.ft c k p - a)).setFt c k q (s.ft c k q + a)).ft) : VaultKept s t := by
  have key : ∀ c' k', s.ft c' k' vault ≤ t.ft c' k' vault := fun c' k' => by
    rw [hf]; simp only [State.setFt]
    (repeat' split) <;> simp_all
  exact ⟨by rw [hm], by rw [hv], key _ _, key _ _⟩

set_option hygiene false in
/-- The rest of a transfer of `p`'s coins, `p` being the sender or caller: stop, or move them. -/
macro "move_coins" : tactic => `(tactic| (
  subst p
  clar_run <;> first 
    | exact h0
    | exact hr
    | exact hr.trans (.transfer ho.1 rfl rfl rfl)
    | exact hr.trans (.transfer ho.2 rfl rfl rfl)))

/-- Someone outside `R` can only send coins that aren't `R`'s. -/
theorem sender_outside {R p src : Principal} {inter : Bool} {ctx : Ctx} (ho : ctx.Outside [R])
    (h : src = ctx.sender ∨ src = (callee inter ctx p).caller) : R ≠ src := by
  simp only [Ctx.Outside, List.mem_singleton] at ho
  rintro rfl
  rcases h with h | h
  · exact ho.1 h.symm
  · unfold callee at h; split at h
    · exact ho.2.2 h.symm
    · exact ho.2.1 h.symm

/-- A call from another contract runs like one from inside. -/
theorem from_inside {P : State → Prop} {p : Principal} {f : String} (h : ∀ fd, hbtc.find p f = some fd → fd.kind ≠ .priv)
    {d : Nat} {args : List Value} {s : State}
    (run : ∀ u v, u ≠ vault → v ≠ vault → (callN hbtc (d + 1) false ⟨u, v, p⟩ p f args s).Leaves P) (inter : Bool) (ctx : Ctx)
    (ho : ctx.Outside [vault]) (hi : inter = true ∨ ctx.self = p) : (callN hbtc (d + 1) inter ctx p f args s).Leaves P := by
  obtain ⟨u, v, x⟩ := ctx
  simp only [Ctx.Outside, List.mem_singleton] at ho
  cases inter
  · obtain rfl : x = p := by simpa using hi
    exact run u v ho.1 ho.2.1
  · rw [callN_ext _ _ _ _ _ _ _ h]
    exact run u x ho.1 ho.2.2

theorem sbtc_transfer_outside (d : Nat) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside [vault])
    (hi : inter = true ∨ ctx.self = sbtc) : (callN hbtc d inter ctx sbtc "transfer" args s).Leaves (VaultKept s) := by
  refine sbtc_correct.leaves trivial hi ((VaultKept.tracks (cells := []) (by simp)).refl) fun src dst a s' hm m => ?_
  refine ⟨by rw [m.map], by rw [m.var], m.kept (r := vault) ?_, ?_⟩
  · simpa using sender_outside ho hm
  · rw [held_eq, held_eq, m.only.ft _ _ (by decide)]; exact Nat.le_refl _

theorem check_unchanged (d : Nat) (ctx : Ctx) (args : List Value) (s : State) :
    (callN hbtc d true ctx blacklist "check-is-not-full-two" args s).Leaves (VaultKept s) :=
  (callN_changesOnly (cells := []) (by decide +kernel) ..).imp fun _ => (VaultKept.tracks (by simp)).only

set_option hygiene false in
/-- The same after the blacklist is checked, if that is switched on. -/
macro "check_then_move" : tactic => `(tactic| (
  cases hb : s.var (.contract deployer "token-hbtc") "blacklist-enabled" with
  | none => clar_step [hb]
  | some b =>
    cases b with
    | bool b =>
      cases b <;> clar_step [hb]
      · move_coins
      · have hy := check_unchanged d (callee false ⟨u, v, token⟩ token) [.principal p, .principal q] s
        simp only [clar_find] at hy
        generalize callN hbtc _ _ _ _ "check-is-not-full-two" _ _ = y at hy ⊢
        rcases y with ⟨w, t⟩ | ⟨w, t⟩ | ⟨w, t⟩ | w <;> try simp only [Out.leaves_ok, Out.leaves_ret, Out.leaves_abort] at hy
        · cases w <;> clar_step <;> first | exact hr | (clear hr; rename VaultKept s t => hr; move_coins)
        · cases w <;> clar_step <;> first | exact h0 | exact hy
        · clar_step; exact h0
        · clar_step
    | _ => clar_step [hb]))

set_option maxHeartbeats 400000 in
theorem hbtc_transfer_outside (d : Nat) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside [vault])
    (hi : inter = true ∨ ctx.self = token) : (callN hbtc d inter ctx token "transfer" args s).Leaves (VaultKept s) := by
  rcases d with _ | d
  · clar_step
  refine from_inside (by decide +kernel) (fun u v hu hv => ?_) inter ctx ho hi
  have ho := And.intro hu hv
  have hr : VaultKept s s := (VaultKept.tracks (cells := []) (by simp)).refl
  have h0 := hr
  simp only [clar_find] at *
  rcases args with _ | ⟨a, _ | ⟨p, _ | ⟨q, _ | ⟨m, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try (clar_step; done)
  clar_step
  clar_args h
  obtain ⟨⟨a, rfl⟩, ⟨p, rfl⟩, ⟨q, rfl⟩, -⟩ := h
  clar_step
  split
  · check_then_move
  · clar_step
    split
    · check_then_move
    · clar_step; exact hr

/-- Only for the protocol role. -/
def gated : List Fn := [(accounts, "update-state"), (accounts, "increment-claim-id"), (token, "mint-for-protocol"),
  (token, "burn-for-protocol")]

/-- The row's cells, less what the vault relies on. Only the two token transfers may touch that, and nothing enters the vault. -/
def Row.limits (r : Row) : Limits where
  cells := r.cells.filter (!vaultCells.contains ·)
  trusted := [(sbtc, "transfer"), (token, "transfer")]
  avoid := [vault]

theorem outside_checked : (table.all fun r => r.contract == vault || r.fns.all fun f => gated.contains (r.contract, f) ||
    staysWithin hbtc r.contract f { r.limits with closedWorld := tokenFromCaller.contains (r.contract, f) }) = true := by
  decide +kernel

theorem gated_fails {p : Principal} {f : String} (hf : (p, f) ∈ gated) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) (hn : ¬ Role.protocol.holds s caller) :
    (contractCall hbtc d sender caller p f args s).Leaves (· = s) := by
  have key : (gated.all fun g => guardedBy hbtc g.1 g.2 Role.protocol.check &&
      (hbtc.find g.1 g.2).all (·.kind == .pub)) = true := by decide +kernel
  have := List.all_eq_true.1 key _ hf
  rw [Bool.and_eq_true] at this
  refine Out.Fails.unchanged (fun fd hfd => ?_) (callN_guarded this.1 d _ args s (Role.refuses h _ caller hn))
  have := this.2
  rw [hfd] at this
  exact eq_of_beq this

/-- **Nobody else can touch the vault's coins or claims.** -/
theorem outside {r : Row} (hr : r ∈ table) (hv : r.contract ≠ vault) {f : String} (hf : f ∈ r.fns) (d : Nat)
    (sender caller : Principal) (hs : sender ≠ vault) (hc : caller ≠ vault) (args : List Value) (s : State) (h : Typed s)
    (hn : (r.contract, f) ∈ gated → ¬ Role.protocol.holds s caller) :
    (contractCall hbtc d sender caller r.contract f args s).Leaves (VaultKept s) := by
  have := List.all_eq_true.1 outside_checked r hr
  rw [Bool.or_eq_true, beq_iff_eq] at this
  have := List.all_eq_true.1 (this.resolve_left hv) f hf
  rw [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with hg | hw
  · exact (gated_fails hg d sender caller args s h (hn hg)).imp fun _ e => e ▸ (VaultKept.tracks (cells := []) (by simp)).refl
  · refine callN_staysWithin hw (VaultKept.tracks fun c hc => by simp [Row.limits, hc]) ?_ d _ 
      ⟨by simpa [Row.limits], by simpa [Row.limits], by simpa [Row.limits]⟩ args s
    intro p g hg d inter ctx args s ho hi
    simp only [Row.limits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sbtc_transfer_outside d inter ctx args s ho hi
    · exact hbtc_transfer_outside d inter ctx args s ho hi

check_axioms outside

end Hermetica
