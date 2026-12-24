import Hermetica.Redeem
import Hermetica.Outside

/-!
# Properties 6, 7 and 12: claims are covered, and paid once

`ClaimsCovered` says that the vault's sBTC covers every funded claim that is not paid out yet, and its hBTC every claim still waiting.
It holds when the contracts are deployed, and no call breaks it.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-! ## What the vault owes -/

/-- The sBTC set aside for a claim: nothing until it is funded. This includes the fee. -/
def owedSats : Option Value → Nat
  | some (.tuple ((_, .some (.uint a)) :: _)) => a
  | _ => 0
/-- The hBTC kept for a claim: its shares, until they are burned when it is funded. -/
def owedShares : Option Value → Nat
  | some (.tuple [(_, .none), _, _, _, _, (_, .uint n), _, _]) => n
  | _ => 0

/-- The same by claim number. -/
def satsOf (m : MapStore) (id : Nat) : Nat := owedSats (m vault "claims" (claimKey id))
def sharesOf (m : MapStore) (id : Nat) : Nat := owedShares (m vault "claims" (claimKey id))

theorem satsOf_claim {m : MapStore} {id : Nat} {c : Claim} (h : HasClaim m id c) : satsOf m id = c.assets.getD 0 := by
  unfold HasClaim at h
  rw [satsOf, h]
  cases hc : c.assets <;> simp [Claim.value, owedSats, optUint, hc]
theorem sharesOf_claim {m : MapStore} {id : Nat} {c : Claim} (h : HasClaim m id c) :
    sharesOf m id = if c.assets = none then c.shares else 0 := by
  unfold HasClaim at h
  rw [sharesOf, h]
  cases hc : c.assets <;> simp [Claim.value, owedShares, optUint, hc]

/-- **Property 6.** The vault can pay every claim. -/
structure ClaimsCovered (s : State) : Prop where
  /-- All funded claims together, fees included, are at most the sBTC that the vault can spend. -/
  funded : SumAtMost (satsOf s.map) (spendable s vault)
  /-- All waiting claims together are at most the hBTC that it holds. -/
  waiting : SumAtMost (sharesOf s.map) (held s vault)
  /-- No claim has a number that is still to be given out. -/
  fresh : ∀ id, num s "claim-id" < id → s.map vault "claims" (claimKey id) = none

namespace ClaimsCovered
variable {s t : State}

/-- A run outside the vault keeps it. -/
theorem outside (h : ClaimsCovered s) (k : VaultKept s t) : ClaimsCovered t := by
  have hm : satsOf t.map = satsOf s.map := funext fun id => by rw [satsOf, satsOf, k.claims]
  have hw : sharesOf t.map = sharesOf s.map := funext fun id => by rw [sharesOf, sharesOf, k.claims]
  refine ⟨hm ▸ h.funded.mono k.sbtc, hw ▸ h.waiting.mono k.hbtc, fun id hid => ?_⟩
  rw [k.claims]
  refine h.fresh id ?_
  rwa [num, k.numbers] at hid

/-- One entry of the claims changes to `v`. -/
theorem entry (h : ClaimsCovered s) {id : Nat} {v : Option Value} (hm : t.map = (s.setMap vault "claims" (claimKey id) v).map)
    (hn : num s "claim-id" ≤ num t "claim-id") (hv : v = none ∨ id ≤ num t "claim-id")
    (h1 : spendable s vault + owedSats v ≤ spendable t vault + satsOf s.map id)
    (h2 : held s vault + owedShares v ≤ held t vault + sharesOf s.map id) : ClaimsCovered t := by
  have same : ∀ i, i ≠ id → t.map vault "claims" (claimKey i) = s.map vault "claims" (claimKey i) := fun i hi => by
    have : claimKey i ≠ claimKey id := fun e => hi (claimKey_inj e)
    rw [hm]; simp [State.setMap, this]
  have this : t.map vault "claims" (claimKey id) = v := by rw [hm]; simp [State.setMap]
  refine ⟨h.funded.set id (fun i hi => by rw [satsOf, satsOf, same i hi]) (by rw [satsOf, this]; exact h1),
    h.waiting.set id (fun i hi => by rw [sharesOf, sharesOf, same i hi]) (by rw [sharesOf, this]; exact h2), fun i hi => ?_⟩
  by_cases e : i = id
  · subst e; rw [this]; exact hv.resolve_right (by omega)
  · rw [same i e]; exact h.fresh i (by omega)

theorem requested {user : Principal} {n : Nat} {c : Claim} (h : ClaimsCovered s) (r : Requested s user n c t) : ClaimsCovered t := by
  have hs : spendable t vault = spendable s vault := by
    show t.ft sbtc "sbtc-token" vault = _
    rw [r.ft, ite_eq_right (by simp [clar_find]), ite_eq_right (by simp [clar_find])]
  have hh : held t vault = held s vault + n := by
    show t.ft token "hBTC" vault = _
    rw [r.ft, ite_eq_left ⟨rfl, rfl, rfl⟩]
  obtain ⟨-, rfl, -, hc, -⟩ := r.claim
  refine h.entry r.map (by rw [r.number]; omega) (.inr (by rw [r.number]; omega)) ?_ ?_
  · rw [hs]; simp [Claim.value, owedSats, optUint, hc]
  · rw [hh]; simp [Claim.value, owedShares, optUint, hc]

theorem cancelled {id : Nat} {c : Claim} (h : ClaimsCovered s) (r : Cancelled s id c t) : ClaimsCovered t := by
  have hs : spendable t vault = spendable s vault := by
    show t.ft sbtc "sbtc-token" vault = _
    rw [r.ft, ite_eq_right (by simp [clar_find]), ite_eq_right (by simp [clar_find])]
  have hh : held t vault = held s vault - c.shares := by
    show t.ft token "hBTC" vault = _
    rw [r.ft, ite_eq_right (fun e => r.moved.2.1 e.2.2.symm), ite_eq_left ⟨rfl, rfl, rfl⟩]
  have hm := r.moved.2.2
  refine h.entry r.map (by rw [num, num, r.var]; exact Nat.le_refl _) (.inl rfl) ?_ ?_
  · rw [hs]; simp [owedSats]
  · rw [hh, sharesOf_claim r.claim.1, r.claim.2.1]; simp only [ite_true, owedShares]; omega

theorem paidOut {id a f : Nat} {c : Claim} (h : ClaimsCovered s) (r : PaidOutClaim s id c a f t) : ClaimsCovered t := by
  have hs := r.ft sbtc "sbtc-token" vault
  have hh := r.ft token "hBTC" vault
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_right (fun e => r.moved.2.1 e.2.2.symm), ite_eq_right (by simp [clar_find])] at hs
  rw [ite_eq_right (by simp [clar_find]), ite_eq_right (by simp [clar_find]), ite_eq_right (by simp [clar_find])] at hh
  have hm := r.moved.2.2
  refine h.entry r.map (by rw [num, num, r.var]; exact Nat.le_refl _) (.inl rfl) ?_ ?_
  · rw [satsOf_claim r.claim.1, r.claim.2.1]; simp only [owedSats, Option.getD_some]; exact Nat.le_of_eq (by simpa using hs.symm)
  · simp only [owedShares]; exact Nat.le_trans (Nat.le_of_eq (by simpa using hh.symm)) (Nat.le_add_right _ _)

/-- A funded claim is covered on its own. -/
theorem one {id a : Nat} {c : Claim} (h : ClaimsCovered s) (hc : HasClaim s.map id c) (ha : c.assets = some a) : a ≤ spendable s vault := by
  have := h.funded.one id
  rwa [satsOf_claim hc, ha] at this

theorem fundedMany {l : List (Nat × Claim)} (h : ClaimsCovered s) (r : Funded s l t) : ClaimsCovered t := by
  have hs : spendable t vault = spendable s vault + worth (price s) l := by
    show t.ft sbtc "sbtc-token" vault = _
    rw [r.paid.2.2 _ _ _ (by simp [clar_find]), ite_eq_left ⟨rfl, rfl, rfl⟩]
  have hrest : ∀ i, i ∉ l.map Prod.fst → t.map vault "claims" (claimKey i) = s.map vault "claims" (claimKey i) := fun i hi =>
    r.claims.rest _ _ _ fun ⟨_, _, j, hj, e⟩ => hi (claimKey_inj e ▸ hj)
  have hnum : num t "claim-id" = num s "claim-id" := by
    rw [num, num, r.vars _ _ (by simp [amounts])]
  have each := r.claims.each
  have total1 : ∀ l' : List (Nat × Claim), (∀ x ∈ l', x ∈ l) → ((l'.map Prod.fst).map (satsOf t.map)).sum = worth (price s) l' := by
    intro l' hl
    induction l' with
    | nil => rfl
    | cons x l' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun y hy => hl y (by simp [hy]), satsOf_claim (each x (hl x (by simp))).2.2.2]; rfl
  have total2 : ∀ l' : List (Nat × Claim), (∀ x ∈ l', x ∈ l) → ((l'.map Prod.fst).map (sharesOf s.map)).sum = sharesIn l' := by
    intro l' hl
    induction l' with
    | nil => rfl
    | cons x l' ih =>
      simp only [List.map_cons, List.sum_cons]
      have := each x (hl x (by simp))
      rw [ih fun y hy => hl y (by simp [hy]), sharesOf_claim this.1, this.2.1]; rfl
  have zero : ∀ l' : List Nat, (l'.map fun _ => 0).sum = 0 := fun l' => by induction l' <;> simp_all
  refine ⟨h.funded.setMany (up := satsOf t.map) (down := fun _ => 0) r.claims.once (fun i hi => by rw [satsOf, satsOf, hrest i hi]) (fun i hi => ?_) ?_,
    h.waiting.setMany (up := fun _ => 0) (down := sharesOf s.map) r.claims.once (fun i hi => by rw [sharesOf, sharesOf, hrest i hi]) (fun i hi => ?_) ?_,
    fun i hi => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [satsOf_claim (each x hx).1, (each x hx).2.1]; simp
  · rw [total1 l fun _ => id, zero, hs]; exact Nat.le_refl _
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [sharesOf_claim (each x hx).2.2.2]; simp [Claim.fund]
  · rw [total2 l fun _ => id, zero, ← r.held]; exact Nat.le_refl _
  · rw [hrest]
    · exact h.fresh i (hnum ▸ hi)
    · intro hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      have := (each x hx).1
      rw [HasClaim, h.fresh _ (hnum ▸ hi)] at this
      cases this

theorem deposited {user : Principal} {a : Nat} (h : ClaimsCovered s) (hu : user ≠ vault) (r : Deposited s user a t) : ClaimsCovered t := by
  refine h.outside ⟨by rw [r.maps], r.vars _ _ (by simp [amounts]), ?_, Nat.le_of_eq (r.others _ (Ne.symm hu)).symm⟩
  show _ ≤ t.ft sbtc "sbtc-token" vault
  rw [r.paid.2.2 _ _ _ (by simp [clar_find]), ite_eq_right (by simp [clar_find]), ite_eq_right (fun e => hu e.2.2.symm)]
  exact Nat.le_refl _

end ClaimsCovered

/-! ## Claims that are gone -/

/-- Number `id` was given out, and its claim is gone: paid or cancelled. -/
def Gone (s : State) (id : Nat) : Prop := id ≤ num s "claim-id" ∧ s.map vault "claims" (claimKey id) = none

namespace Gone
variable {s t : State} {i : Nat}

theorem outside (h : Gone s i) (k : VaultKept s t) : Gone t i := ⟨by rw [num, k.numbers]; exact h.1, by rw [k.claims]; exact h.2⟩

/-- New claims get new numbers. -/
theorem requested {user : Principal} {n : Nat} {c : Claim} (h : Gone s i) (r : Requested s user n c t) : Gone t i := by
  have h1 := h.1
  have e : claimKey i ≠ claimKey (num s "claim-id" + 1) := fun e => by have := claimKey_inj e; omega
  exact ⟨by rw [r.number]; omega, by rw [r.map]; simpa [State.setMap, e] using h.2⟩

theorem dropped {id : Nat} (h : Gone s i) (hv : t.var = s.var) (hm : t.map = (s.setMap vault "claims" (claimKey id) none).map) : Gone t i :=
  ⟨by rw [num, hv]; exact h.1, by rw [hm]; simp [State.setMap, h.2]⟩

/-- Funding changes only claims that exist. -/
theorem funded {l : List (Nat × Claim)} (h : Gone s i) (r : Funded s l t) : Gone t i := by
  refine ⟨by rw [num, r.vars _ _ (by simp [amounts])]; exact h.1, (r.claims.rest _ _ _ fun ⟨_, _, j, hj, e⟩ => ?_).trans h.2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
  have := (r.claims.each x hx).1
  rw [HasClaim, ← e, h.2] at this
  cases this

theorem deposited {user : Principal} {a : Nat} (h : Gone s i) (r : Deposited s user a t) : Gone t i :=
  ⟨by rw [num, r.vars _ _ (by simp [amounts])]; exact h.1, by rw [r.maps]; exact h.2⟩

end Gone

/-- After a payment, the claim is gone. -/
theorem PaidOutClaim.gone {s t : State} {id a f : Nat} {c : Claim} (p : PaidOutClaim s id c a f t) (hc : ClaimsCovered s) : Gone t id := by
  refine ⟨?_, by rw [p.map]; simp [State.setMap]⟩
  rw [num, p.var]
  refine Nat.le_of_not_lt fun h => ?_
  have := p.claim.1
  rw [HasClaim, hc.fresh id h] at this
  cases this

/-! ## Paying out -/

theorem redeem_enabled (d : Nat) (ctx : Ctx) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 4) true ctx accounts "check-is-redeem-enabled" [] s).Sat fun v s' =>
      s' = s ∧ (v = .ok (.bool true) ∨ ∃ e, v = .err e) := by
  have hb := h.base
  simp only [clar_find]
  clar_run [h, hb]
  all_goals first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr ⟨_, rfl⟩⟩

clar_stop "state-hbtc-v1.check-is-redeem-enabled"
clar_stop "vault-hbtc-v1-2.redeem-internal"

set_option hygiene false in
macro "enabled_check" : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "check-is-redeem-enabled" _ _ = x
  rcases Out.Sat.use hx (redeem_enabled _ _ _ h) with ⟨w, s1, rfl, e1, rfl | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  subst e1
  clar_step))

/-- **Property 12.** `redeem`: if it succeeds, the claim's user and the fee collector are paid, once. Anyone may call it. -/
theorem redeem (d : Nat) (ctx : Ctx) (id : Nat) (s : State) (h : VaultTyped s) (hc : ClaimsCovered s) (inter : Bool) (hi : inter = true ∨ ctx.self = vault) :
    (callN hbtc (d + 8) inter ctx vault "redeem" [.uint id] s).Sat fun r s' =>
      (∃ c a f, r = .ok (.uint (a - f)) ∧ PaidOutClaim s id c a f s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  have run : ∀ u v, (callN hbtc (d + 8) false ⟨u, v, vault⟩ vault "redeem" [.uint id] s).Sat fun r s' =>
      (∃ c a f, r = .ok (.uint (a - f)) ∧ PaidOutClaim s id c a f s') ∨ (∃ e, r = .err e) ∧ s' = s := by
    intro u v
    simp only [clar_find]
    clar_step
    enabled_check
    generalize hx : callN hbtc _ _ _ _ "redeem-internal" _ _ = x
    rcases Out.Sat.use hx (redeem_internal _ _ _ _ _ h fun c a => hc.one) with
      ⟨w, t, rfl, ⟨c, a, f, rfl, p⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx <;> clar_step
    · exact .inl ⟨c, a, f, rfl, p⟩
    · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨u, v, x⟩ := ctx
  cases inter
  · obtain rfl : x = vault := by simpa using hi
    exact run u v
  · rw [callN_ext _ _ _ _ _ _ _ (by decide +kernel)]; exact run u x

/-- What `redeem-many` does, entry by entry: it pays the claim, or returns an error and leaves the state as it was. -/
inductive RedeemRun : State → List Nat → List Value → State → Prop
  | done (s) : RedeemRun s [] [] s
  | paid {s t s' id ids rs c a f} : ClaimsCovered s → PaidOutClaim s id c a f t → RedeemRun t ids rs s' →
      RedeemRun s (id :: ids) (.ok (.uint (a - f)) :: rs) s'
  | refused {s s' id ids rs e} : ClaimsCovered s → RedeemRun s ids rs s' → RedeemRun s (id :: ids) (.err e :: rs) s'

theorem redeem_iters (d : Nat) (u v : Principal) (ids : List Nat) : ∀ (s : State), VaultTyped s → ClaimsCovered s →
    (∃ rs s', mapVals (callN hbtc (d + 6)) ⟨u, v, vault⟩ "redeem-internal" (ids.map fun i => [.uint i]) s = .ok rs s' ∧
      RedeemRun s ids rs s' ∧ VaultTyped s' ∧ ClaimsCovered s') ∨
    ∃ e s', mapVals (callN hbtc (d + 6)) ⟨u, v, vault⟩ "redeem-internal" (ids.map fun i => [.uint i]) s = .abort e s' := by
  induction ids with
  | nil => exact fun s h hc => .inl ⟨[], s, rfl, .done s, h, hc⟩
  | cons id ids ih =>
    intro s h hc
    simp only [List.map_cons, mapVals]
    generalize hx : callN hbtc _ _ _ _ "redeem-internal" _ _ = x
    rcases Out.Sat.use hx (redeem_internal d u v id s h fun c a => hc.one) with
      ⟨w, t, rfl, ⟨c, a, f, rfl, p⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx <;> simp only [Out.bind]
    · rcases ih t p.typed (hc.paidOut p) with ⟨rs, s', e, r, h1, h2⟩ | ⟨e, s', e'⟩
      · rw [e]; exact .inl ⟨_, _, rfl, .paid hc p r, h1, h2⟩
      · rw [e']; exact .inr ⟨_, _, rfl⟩
    · rcases ih t h hc with ⟨rs, s', e, r, h1, h2⟩ | ⟨e, s', e'⟩
      · rw [e]; exact .inl ⟨_, _, rfl, .refused hc r, h1, h2⟩
      · rw [e']; exact .inr ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩

theorem RedeemRun.gone {s t : State} {ids : List Nat} {rs : List Value} {i : Nat} (r : RedeemRun s ids rs t) (h : Gone s i) : Gone t i := by
  induction r with
  | done => exact h
  | paid _ p _ ih => exact ih (h.dropped p.var p.map)
  | refused _ _ ih => exact ih h

/-- **Property 7.** `redeem-many` either stops before it starts, or gives each entry its own result. -/
theorem redeem_many (d : Nat) (ctx : Ctx) (ids : List Nat) (s : State) (h : VaultTyped s) (hc : ClaimsCovered s) :
    (callN hbtc (d + 8) true ctx vault "redeem-many" [.list (ids.map .uint)] s).Sat fun r s' =>
      (∃ rs, r = .ok (.list rs) ∧ RedeemRun s ids rs s' ∧ VaultTyped s' ∧ ClaimsCovered s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_step
  enabled_check
  have := redeem_iters (d + 1) ctx.sender ctx.self ids s1 h hc
  simp only [clar_find] at this
  rcases this with ⟨rs, s', e, r⟩ | ⟨e, s', e'⟩
  · clar_step [e]; exact .inl ⟨rs, rfl, r⟩
  · clar_step [e']

/-- sBTC's count of withdrawals is a number, which Clarity guarantees. -/
def Counts (s : State) : Prop := ∃ n, s.var SbtcRegistry.contract.id "last-withdrawal-request-id" = some (.uint n)

/-- `user` hands `a` sats to sBTC to send to Bitcoin: they are locked, and nothing of the vault's changes. -/
structure Withdrawn (s : State) (user : Principal) (a : Nat) (s' : State) : Prop where
  enough : a ≤ spendable s user
  spent : ∀ p, spendable s' p = if p = user then spendable s user - a else spendable s p
  locked : s'.ft sbtc "sbtc-token-locked" user = s.ft sbtc "sbtc-token-locked" user + a
  map : s'.map vault = s.map vault
  var : s'.var accounts = s.var accounts
  held : ∀ p, held s' p = held s p

theorem withdraw (d : Nat) (ctx : Ctx) (a f : Nat) (b v : List Nat) (hv : v.length ≤ 1) (s : State) (hn : Counts s) :
    (callN hbtc (d + 6) true ctx SbtcWithdrawal.contract.id "initiate-withdrawal-request"
      [.uint a, .tuple [("hashbytes", .buff b), ("version", .buff v)], .uint f] s).Sat fun r s' =>
      (∃ n, r = .ok (.uint n) ∧ Withdrawn s ctx.sender (a + f) s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  obtain ⟨n, hn⟩ := hn
  simp only [clar_find] at *
  clar_run [hn]
  all_goals try (exfalso; omega)
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | skip
  all_goals
    refine .inl ⟨_, rfl, Nat.le_of_not_lt (by assumption), fun p => ?_, ?_, ?_, ?_, fun p => ?_⟩
    all_goals simp [spendable, held, State.setFt, State.setSupply, State.setVar, State.setMap, State.log, State.move, clar_find]
    all_goals try rfl

clar_stop "sbtc-withdrawal.initiate-withdrawal-request"
clar_stop "vault-hbtc-v1-2.redeem"

theorem Withdrawn.kept {s t : State} {user : Principal} {a : Nat} (h : Withdrawn s user a t) (hu : user ≠ vault) : VaultKept s t :=
  ⟨by rw [h.map], by rw [h.var], by rw [h.spent, ite_eq_right (Ne.symm hu)]; exact Nat.le_refl _, Nat.le_of_eq (h.held _).symm⟩

theorem Claim.user_eq {a b : Claim} (h : a.value = b.value) : a.user = b.user := by
  simp only [Claim.value, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq, Value.principal.injEq] at h
  exact h.2.2.2.2.2.2.2.1.2

/-- **Property 12.** `redeem-peg-out`: only the claim's user can call it, and signs it. The payout goes on to Bitcoin. -/
theorem redeem_peg_out (d : Nat) (ctx : Ctx) (id m : Nat) (b w : List Nat) (hw : w.length ≤ 1) (s : State) (h : VaultTyped s) (hc : ClaimsCovered s) (hn : Counts s) :
    (callN hbtc (d + 9) true ctx vault "redeem-peg-out" [.uint id, .tuple [("hashbytes", .buff b), ("version", .buff w)], .uint m] s).Sat fun r s' =>
      (∃ c a f n t, r = .ok (.uint n) ∧ c.user = ctx.sender ∧ ctx.self = ctx.sender ∧ PaidOutClaim s id c a f t ∧
        Withdrawn t ctx.sender (a - f) s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  have hm := h.base.claims (claimKey id)
  simp only [clar_find, claimKey] at *
  rcases hm with hm | ⟨⟨user, sh, pr, as, fee, bps, ts, ex⟩, hm⟩
  · clar_step [hm]; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  have hm' := hm
  simp only [Claim.value] at hm
  clar_step [hm]
  generalize hx : callN hbtc _ _ _ _ "redeem" _ _ = x
  rcases Out.Sat.use hx (redeem _ _ _ _ h hc _ (.inr rfl)) with
    ⟨w, t, rfl, ⟨c, a, f, rfl, p⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  have hu : c.user = user := Claim.user_eq (Option.some.inj (p.claim.1.symm.trans hm'))
  clar_step
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  rename_i h1 h2 h3
  clar_step [h3]
  generalize hx : callN hbtc _ _ _ _ "initiate-withdrawal-request" _ _ = x
  rcases Out.Sat.use hx (withdraw _ _ _ _ _ _ hw _ (by rw [Counts]; simp only [State.log, p.var]; exact hn)) with
    ⟨r, t2, rfl, ⟨n, rfl, q⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t2, rfl⟩ <;> clear hx <;> clar_step
  · rw [Nat.sub_add_cancel h3] at q
    exact .inl ⟨c, a, f, n, t, rfl, hu.trans h2.symm, h1.symm, p, ⟨q.enough, q.spent, q.locked, q.map, q.var, q.held⟩⟩
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩

/-- Paying out several claims of one user: each once, one after the other. -/
inductive PaidRun (user : Principal) : State → List Nat → Nat → State → Prop
  | done (s) : PaidRun user s [] 0 s
  | paid {s t s' id ids c a f n} : PaidOutClaim s id c a f t → c.user = user → PaidRun user t ids n s' →
      PaidRun user s (id :: ids) (a - f + n) s'

theorem peg_err (d : Nat) (ctx : Ctx) (hs : ctx.self = vault) (e : Value) (ids : List Nat) : ∀ s : State,
    (foldVals (callN hbtc (d + 7)) ctx "redeem-peg-out-iter" (ids.map .uint) (.err e) s) = .ok (.err e) s := by
  induction ids with
  | nil => exact fun s => rfl
  | cons id ids ih =>
    intro s
    have : callN hbtc (d + 7) false ctx vault "redeem-peg-out-iter" [.uint id, .err e] s = .ok (.err e) s := by
      simp only [clar_find]; clar_step
    simp only [List.map_cons, foldVals, hs, this]
    exact ih s

theorem peg_iters (d : Nat) (u v : Principal) (ids : List Nat) : ∀ (s : State) (n : Nat), VaultTyped s → ClaimsCovered s →
    (foldVals (callN hbtc (d + 7)) ⟨u, v, vault⟩ "redeem-peg-out-iter" (ids.map .uint) (.ok (.uint n)) s).Sat fun r s' =>
      (∃ m, r = .ok (.uint (n + m)) ∧ PaidRun u s ids m s' ∧ VaultTyped s' ∧ ClaimsCovered s') ∨ ∃ e, r = .err e := by
  induction ids with
  | nil => exact fun s n h hc => .inl ⟨0, rfl, .done s, h, hc⟩
  | cons id ids ih =>
    intro s n h hc
    have hm := h.base.claims (claimKey id)
    simp only [List.map_cons, foldVals]
    have step : (callN hbtc (d + 7) false ⟨u, v, vault⟩ vault "redeem-peg-out-iter" [.uint id, .ok (.uint n)] s).Sat fun r t =>
        (∃ c a f, r = .ok (.uint (n + (a - f))) ∧ c.user = u ∧ PaidOutClaim s id c a f t) ∨ ∃ e, r = .err e := by
      simp only [clar_find, claimKey] at *
      rcases hm with hm | ⟨⟨user, sh, pr, as, fee, bps, ts, ex⟩, hm⟩
      · clar_step [hm]; exact .inr ⟨_, rfl⟩
      have hm' := hm
      simp only [Claim.value] at hm
      clar_step [hm]
      split <;> clar_step
      rotate_left
      · exact .inr ⟨_, rfl⟩
      rename_i h2
      generalize hx : callN hbtc _ _ _ _ "redeem-internal" _ _ = x
      rcases Out.Sat.use hx (redeem_internal _ _ _ _ _ h fun c a => hc.one) with
        ⟨w, t, rfl, ⟨c, a, f, rfl, p⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
      rotate_left
      · clar_step; exact .inr ⟨_, rfl⟩
      · clar_step
      have hu : c.user = user := Claim.user_eq (Option.some.inj (p.claim.1.symm.trans hm'))
      clar_run
      exact .inl ⟨c, a, f, rfl, hu.trans h2.symm, p⟩
    generalize hx : callN hbtc _ _ _ _ "redeem-peg-out-iter" _ _ = x
    rcases Out.Sat.use hx step with ⟨w, t, rfl, ⟨c, a, f, rfl, hu, p⟩ | ⟨e, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
    · refine (ih t _ p.typed (hc.paidOut p)).imp ?_
      rintro r s' (⟨m, rfl, a1, a2, a3⟩ | h)
      · exact .inl ⟨a - f + m, by rw [Nat.add_assoc], .paid p hu a1, a2, a3⟩
      · exact .inr h
    · simp only [Out.bind]; rw [peg_err _ _ rfl]; exact .inr ⟨_, rfl⟩
    · trivial

theorem PaidRun.var {u : Principal} {s s' : State} {ids : List Nat} {n : Nat} (r : PaidRun u s ids n s') : s'.var = s.var := by
  induction r with
  | done => rfl
  | paid p _ _ ih => exact ih.trans p.var

theorem PaidRun.gone {u : Principal} {s t : State} {ids : List Nat} {n i : Nat} (r : PaidRun u s ids n t) (h : Gone s i) : Gone t i := by
  induction r with
  | done => exact h
  | paid p _ _ ih => exact ih (h.dropped p.var p.map)

/-- **Property 12** for several claims at once. All are the sender's, and either all are paid or none. -/
theorem redeem_peg_out_many (d : Nat) (ctx : Ctx) (ids : List Nat) (m : Nat) (b w : List Nat) (hw : w.length ≤ 1) (s : State)
    (h : VaultTyped s) (hc : ClaimsCovered s) (hn : Counts s) :
    (callN hbtc (d + 9) true ctx vault "redeem-peg-out-many" [.list (ids.map .uint), .tuple [("hashbytes", .buff b), ("version", .buff w)], .uint m] s).Sat fun r s' =>
      (∃ a n t, r = .ok (.uint n) ∧ ids ≠ [] ∧ ctx.self = ctx.sender ∧ PaidRun ctx.sender s ids a t ∧ VaultTyped t ∧ ClaimsCovered t ∧
        Withdrawn t ctx.sender a s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_step
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  rename_i h0
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  rename_i h1
  enabled_check
  generalize hx : foldVals _ _ _ _ _ _ = x
  rcases Out.Sat.use hx (peg_iters (d + 1) _ _ ids s1 0 h hc) with
    ⟨r, t, rfl, ⟨a, rfl, p, a1, a2⟩ | ⟨e, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  rw [Nat.zero_add]
  clar_step
  split <;> clar_step
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  rename_i h3
  clar_step [h3]
  generalize hx : callN hbtc _ _ _ _ "initiate-withdrawal-request" _ _ = x
  rcases Out.Sat.use hx (withdraw _ _ _ _ _ _ hw _ (by rw [Counts]; simp only [State.log, p.var]; exact hn)) with
    ⟨r, t2, rfl, ⟨n, rfl, q⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, t2, rfl⟩ <;> clear hx <;> clar_step
  · rw [Nat.sub_add_cancel h3] at q
    exact .inl ⟨a, n, t, rfl, by rintro rfl; simp at h0, h1.symm, p, a1, a2, ⟨q.enough, q.spent, q.locked, q.map, q.var, q.held⟩⟩
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩

end Hermetica

check_axioms Hermetica.redeem
check_axioms Hermetica.redeem_many
check_axioms Hermetica.redeem_peg_out
check_axioms Hermetica.redeem_peg_out_many
