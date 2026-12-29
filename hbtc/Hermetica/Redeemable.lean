import Hermetica.Timelocks
import Hermetica.Always

/-!
# Property 17: a funded claim can be redeemed

`Sound` says what no call can break: a claim isn't the vault's own, its fee is at most 2%, and once funded it is worth more than its fee.
With property 6, that is enough for `redeem` to succeed on any funded claim that has cooled down: `redeemable`.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

theorem Claim.value_inj {a b : Claim} (h : a.value = b.value) : a = b := by
  obtain ⟨u, n, p, x, f, m, r, e⟩ := a
  obtain ⟨u', n', p', x', f', m', r', e'⟩ := b
  have o : ∀ {i j : Option Nat}, optUint i = optUint j → i = j := by
    intro i j h; cases i <;> cases j <;> simp_all [optUint]
  simp only [Claim.value, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Value.uint.injEq, Value.bool.injEq,
    Value.principal.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [o h1, o h2, h3, h4, o h5, h6, h7, h8]

/-- The claims can be paid out, as far as their own details go. -/
def ClaimsSound (m : MapStore) : Prop := ∀ id c, HasClaim m id c →
  c.user ≠ vault ∧ c.feeBps ≤ 200 ∧ ∀ a, c.assets = some a → ∃ f, c.fee = some f ∧ f < a

/-- No user's own exit fee is above 2%. -/
def CustomCapped (s : State) : Prop := ∀ k v, s.map accounts "custom-exit-fee" k = some (.tuple [("exit-fee", .uint v)]) → v ≤ 200

structure Sound (s : State) : Prop where
  claims : ClaimsSound s.map
  fees : FeesCapped s
  custom : CustomCapped s

theorem Sound.exitFee {s : State} (h : Sound s) (t : Typed s) (u : Principal) (x : Bool) : exitFee s u x ≤ 200 := by
  have f1 := (h.fees ("exit-fee", 12) (by simp)).1
  have f2 := (h.fees ("express-fee", 13) (by simp)).1
  have n1 : num s "exit-fee" ≤ 200 := by unfold num; split <;> first | exact f1 _ ‹_› | exact Nat.zero_le _
  have n2 : num s "express-fee" ≤ 200 := by unfold num; split <;> first | exact f2 _ ‹_› | exact Nat.zero_le _
  unfold Hermetica.exitFee
  split
  · exact n2
  · rcases t.exitFees (assetKey u) with k | ⟨v, k⟩ <;> rw [k]
    · exact n1
    · exact h.custom _ _ k

namespace ClaimsSound
variable {s t : State}

theorem congr (h : ClaimsSound s.map) (hm : t.map vault "claims" = s.map vault "claims") : ClaimsSound t.map := fun id c k =>
  h id c (by rwa [HasClaim, hm] at k)

theorem dropped (h : ClaimsSound s.map) {id : Nat} (hm : t.map = (s.setMap vault "claims" (claimKey id) none).map) : ClaimsSound t.map := fun i c k => by
  rw [HasClaim, hm] at k
  simp only [State.setMap] at k
  split at k
  · cases k
  · exact h i c k

theorem requested (h : ClaimsSound s.map) {user : Principal} {n : Nat} {c : Claim} (hf : c.feeBps ≤ 200) (r : Requested s user n c t) :
    ClaimsSound t.map := fun i c' k => by
  rw [HasClaim, r.map] at k
  simp only [State.setMap] at k
  split at k
  · obtain rfl := Claim.value_inj (Option.some.inj k)
    exact ⟨r.claim.1 ▸ r.moved.2.1, hf, fun a ha => by rw [r.claim.2.2.2.1] at ha; cases ha⟩
  · exact h i c' k

theorem funded (h : ClaimsSound s.map) {l : List (Nat × Claim)} (r : Funded s l t) : ClaimsSound t.map := fun i c k => by
  by_cases hi : i ∈ l.map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    obtain ⟨h1, -, h2, h3⟩ := r.claims.each x hx
    obtain rfl := Claim.value_inj (Option.some.inj (k.symm.trans h3))
    obtain ⟨u, b, -⟩ := h _ _ h1
    refine ⟨u, b, fun a ha => ⟨_, rfl, ?_⟩⟩
    obtain rfl : assetsFor x.2.shares (price s) = a := Option.some.inj ha
    have : assetsFor x.2.shares (price s) * x.2.feeBps ≤ assetsFor x.2.shares (price s) * 200 := Nat.mul_le_mul_left _ b
    omega
  · refine h i c ?_
    rwa [HasClaim, r.claims.rest _ _ _ fun ⟨_, _, j, hj, e⟩ => hi (claimKey_inj e ▸ hj)] at k

theorem redeemRun {ids : List Nat} {rs : List Value} (r : RedeemRun s ids rs t) (h : ClaimsSound s.map) : ClaimsSound t.map := by
  induction r with
  | done => exact h
  | paid _ p _ ih => exact ih (h.dropped p.map)
  | refused _ _ ih => exact ih h

theorem paidRun {u : Principal} {ids : List Nat} {n : Nat} (r : PaidRun u s ids n t) (h : ClaimsSound s.map) : ClaimsSound t.map := by
  induction r with
  | done => exact h
  | paid p _ _ ih => exact ih (h.dropped p.map)
end ClaimsSound

/-! ## Users' own exit fees -/

theorem read_custom (d : Nat) (u v : Principal) (args : List Value) (s : State) :
    (callN hbtc d false ⟨u, v, accounts⟩ accounts "get-custom-exit-fee" args s).Leaves (ChangedOnly [] s) := by
  refine callN_leaves_deeper 1 ?_
  have := callN_changesOnly (w := hbtc) (p := accounts) (f := "get-custom-exit-fee") (cells := []) (by decide +kernel) (d + 1) ⟨u, v, v⟩ args s
  rwa [callN_ext _ _ _ _ _ _ _ (by decide +kernel)] at this

clar_stop "state-hbtc-v1.get-custom-exit-fee"

/-- The functions that change them do so in these two. -/
theorem custom_iter {f : String} (hf : f = "set-custom-exit-fee-iter" ∨ f = "remove-custom-exit-fee-iter") (d : Nat) (inter : Bool) (ctx : Ctx)
    (args : List Value) (s : State) (hi : inter = true ∨ ctx.self = accounts) :
    (callN hbtc d inter ctx accounts f args s).Leaves fun t => CustomCapped s → CustomCapped t := by
  refine callN_leaves_deeper 8 ?_
  rw [callN_succ]
  cases inter with
  | true => rcases hf with rfl | rfl <;> simp only [clar_find] <;> clar_step
  | false =>
  obtain ⟨u, v, x⟩ := ctx
  obtain rfl : x = accounts := by simpa using hi
  have h0 : CustomCapped s → CustomCapped s := id
  rcases hf with rfl | rfl <;> simp only [clar_find]
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> clar_step
    clar_args h
    obtain ⟨⟨_, _, rfl, ⟨p, rfl⟩, _, _, h1, ⟨n, rfl⟩, h2⟩, ⟨_, rfl, b, rfl⟩ | ⟨_, rfl, e, rfl⟩⟩ := h <;> cases h1 <;> cases h2
    · clar_run
      · generalize hx : callN hbtc _ _ _ _ "get-custom-exit-fee" _ _ = x
        have k := hx ▸ read_custom ..
        rcases x with ⟨w, t⟩ | ⟨w, t⟩ | ⟨w, t⟩ | w <;> clar_step
        all_goals
          have m := k.map accounts "custom-exit-fee" (by simp)
          intro c key v hv
          simp only [clar_find] at m
          simp only [State.setMap, State.log, clar_find] at hv
          rw [m] at hv
        all_goals first | exact c key v hv | skip
        split at hv
        · cases hv; omega
        · exact c key v hv
      · exact h0
    · clar_run; exact h0
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> clar_step
    clar_args h
    obtain ⟨⟨p, rfl⟩, ⟨_, rfl, b, rfl⟩ | ⟨_, rfl, e, rfl⟩⟩ := h
    · cases b <;> clar_run
      all_goals first
        | exact h0
        | (intro c key v hv
           simp only [State.setMap, clar_find] at hv
           split at hv
           · cases hv
           · exact c key v hv)
    · clar_run; exact h0

def customLimits : Limits where
  cells := []
  trusted := [(accounts, "set-custom-exit-fee-iter"), (accounts, "remove-custom-exit-fee-iter")]

theorem custom_many : ["set-custom-exit-fee-many", "remove-custom-exit-fee-many"].all (staysWithin hbtc accounts · customLimits) = true := by
  decide +kernel

theorem custom_covered : ∀ r ∈ table, .map accounts "custom-exit-fee" ∉ r.cells ∨ r.contract = accounts ∧
    ∀ f ∈ r.fns, f ∈ ["set-custom-exit-fee-many", "remove-custom-exit-fee-many"] ∨ f = "set-custom-exit-fee" ∨ f = "remove-custom-exit-fee" := by
  decide +kernel

theorem custom_step {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) (hc : CustomCapped s) : (contractCall hbtc (d + 12) sender caller r.contract f args s).Leaves CustomCapped := by
  rcases custom_covered r hr with k | ⟨e, k⟩
  · refine (access hr hf _ sender caller args s h).1.imp fun t c key v hv => hc key v ?_
    rwa [c.map _ _ k] at hv
  rw [e]
  rcases k f hf with k | rfl | rfl
  · refine (callN_staysWithin (R := fun s t => CustomCapped s → CustomCapped t) (List.all_eq_true.1 custom_many f k) ⟨fun c hc key v hv => ?_, fun a b => b ∘ a⟩ ?_ _ _
      ⟨by simp [customLimits], by simp [customLimits], by simp [customLimits]⟩ args s).imp fun t k => k hc
    · rw [c.map _ _ (by simp [customLimits])] at hv; exact hc key v hv
    · intro p g hg d inter ctx args s _ hi
      simp only [customLimits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact custom_iter (.inl rfl) d inter ctx args s hi
      · exact custom_iter (.inr rfl) d inter ctx args s hi
  all_goals
    refine callN_takes hc fun fd hfd hl ht => ?_
    simp only [clar_find, Option.some.injEq] at hfd
    subst hfd
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
    simp only [takes, Bool.and_eq_true, clar_typed] at ht
  · obtain ⟨⟨p, rfl⟩, ⟨n, rfl⟩, -⟩ := ht
    clar_run [h] <;> try exact hc
    generalize hx : callN hbtc _ _ _ _ "get-custom-exit-fee" _ _ = x
    have k := hx ▸ read_custom ..
    have same : ∀ {t}, ChangedOnly [] s t → CustomCapped t := fun c key v hv => hc key v (by rwa [c.map _ _ (by simp)] at hv)
    rcases x with ⟨w, t⟩ | ⟨w, t⟩ | ⟨w, t⟩ | w <;> try clar_step
    · intro key v hv
      simp only [State.setMap, State.log, clar_find] at hv
      split at hv
      · cases hv; omega
      · exact same k key v hv
    · split
      · exact same k
      · exact hc
      · trivial
    · exact hc
  · obtain ⟨⟨p, rfl⟩, -⟩ := ht
    clar_run [h]
    all_goals first
      | exact hc
      | (intro key v hv
         simp only [State.setMap, State.log, clar_find] at hv
         split at hv
         · cases hv
         · exact hc key v hv)

theorem claims_covered : ∀ r ∈ table, .map vault "claims" ∉ r.cells ∨ r.contract = vault := by decide +kernel

theorem claims_step {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) (hc : ClaimsCovered s) (hs : Sound s) :
    (contractCall hbtc (d + 12) sender caller r.contract f args s).Leaves fun t => ClaimsSound t.map := by
  have same : ClaimsSound s.map := hs.claims
  rcases claims_covered r hr with k | e
  · exact (access hr hf _ sender caller args s h).1.imp fun t c => same.congr (c.map _ _ k)
  have hv : f ∈ vaultFns := (show ∀ r ∈ table, r.contract = vault → ∀ f ∈ r.fns, f ∈ vaultFns by decide +kernel) r hr e f hf
  rw [e]
  refine callN_takes same fun fd hfd hl ht => ?_
  cases vault_args hv hfd hl ht with
  | deposit a aff =>
    refine Out.Sat.leaves (deposit (d + 2) ⟨sender, caller, caller⟩ s h a aff) (by decide +kernel) ?_ same
    rintro v s' (⟨-, r⟩ | ⟨-, rfl⟩)
    · exact same.congr (by rw [r.maps])
    · exact same
  | request n x =>
    refine Out.Sat.leaves (request_redeem d ⟨sender, caller, caller⟩ n x s h) (by decide +kernel) ?_ same
    rintro v s' (⟨c, -, r⟩ | ⟨-, rfl⟩)
    · exact same.requested (r.fee ▸ hs.exitFee h _ _) r
    · exact same
  | cancel id =>
    refine Out.Sat.leaves (cancel_redeem d ⟨sender, caller, caller⟩ id s h) (by decide +kernel) ?_ same
    rintro v s' (⟨c, -, -, r⟩ | ⟨-, rfl⟩)
    · exact same.dropped r.map
    · exact same
  | redeem id =>
    refine Out.Sat.leaves (redeem (d + 4) ⟨sender, caller, caller⟩ id s h hc true (.inl rfl)) (by decide +kernel) ?_ same
    rintro v s' (⟨c, a, f, -, r⟩ | ⟨-, rfl⟩)
    · exact same.dropped r.map
    · exact same
  | redeemMany ids =>
    refine Out.Sat.leaves (redeem_many (d + 4) ⟨sender, caller, caller⟩ ids s h hc) (by decide +kernel) ?_ same
    rintro v s' (⟨rs, -, run, -, r⟩ | ⟨-, rfl⟩)
    · exact same.redeemRun run
    · exact same
  | pegOut id m b w =>
    refine Out.Sat.leaves (redeem_peg_out (d + 3) ⟨sender, caller, caller⟩ id m b w s h hc) (by decide +kernel) ?_ same
    rintro v s' (⟨c, a, f, n, t, -, -, -, r, q⟩ | ⟨-, rfl⟩)
    · exact (same.dropped r.map).congr (by rw [q.map])
    · exact same
  | pegOutMany ids m b w =>
    refine Out.Sat.leaves (redeem_peg_out_many (d + 3) ⟨sender, caller, caller⟩ ids m b w s h hc) (by decide +kernel) ?_ same
    rintro v s' (⟨a, n, t, -, -, -, run, -, r, q⟩ | ⟨-, rfl⟩)
    · exact (same.paidRun run).congr (by rw [q.map])
    · exact same
  | fund id =>
    refine Out.Sat.leaves (fund_claim (d + 2) ⟨sender, caller, caller⟩ s h id) (by decide +kernel) ?_ same
    rintro v s' (⟨c, -, -, r⟩ | ⟨-, rfl⟩)
    · exact same.funded r
    · exact same
  | fundMany ids =>
    refine Out.Sat.leaves (fund_claim_many (d + 2) ⟨sender, caller, caller⟩ s h ids) (by decide +kernel) ?_ same
    rintro v s' (⟨l, -, -, -, r, -⟩ | ⟨-, rfl⟩)
    · exact same.funded r
    · exact same

/-- What property 6 assumes, for a `Timeline`: nobody calls in the vault's name, a holder of the protocol role never calls the four `gated`
functions itself, except from the contracts here, and outside these contracts nothing lowers the vault's sBTC. -/
def claimRules : Rules where
  calls := fun s sender caller f => sender ≠ vault ∧ caller ≠ vault ∧ (f ∈ gated → ¬ Role.protocol.holds s caller)
  outside := fun s t => spendable s vault ≤ spendable t vault

theorem Timeline.history {s t : State} (run : Timeline claimRules s t) : History s t := by
  induction run with
  | start => exact .start
  | elsewhere _ e k _ ih =>
    exact ih.elsewhere ⟨by rw [e.map vault (by decide)], by rw [e.var accounts (by decide)], k, by rw [held_eq, held_eq, e.ft]; exact Nat.le_refl _⟩ e.typed
  | @call u _ d sender caller r f args _ hr hf k e _ ih =>
    refine ih.call k.1 k.2.1 ?_ e
    by_cases hv : r.contract = vault
    · rw [hv]; exact .vault ((show ∀ r ∈ table, r.contract = vault → ∀ f ∈ r.fns, f ∈ vaultFns by decide +kernel) r hr hv f hf)
    · exact .other hr hv hf k.2.2

/-- No calls break it. -/
theorem sound_always {s t : State} (h : Typed s) (hc : ClaimsCovered s) (hs : Sound s) (run : Timeline claimRules s t) : Sound t := by
  induction run with
  | start => exact hs
  | elsewhere _ e _ _ ih =>
    have m := e.map accounts (by decide)
    have v := e.var accounts (by decide)
    exact ⟨ih.claims.congr (by rw [e.map vault (by decide)]), fees_congr (by rw [v]) (by rw [v]) (fun _ _ => by rw [m]) ih.fees,
      fun k v hv => ih.custom k v (by rwa [m] at hv)⟩
  | @call u _ d sender caller r f args before hr hf k e _ ih =>
    subst e
    have hu := before.typed h
    have cu := (Hermetica.history h hc before.history).1
    exact ⟨(claims_step hr hf d sender caller args u hu cu ih).result (P := fun t => ClaimsSound t.map) ih.claims,
      (time_locks hr hf d sender caller args u hu).fees ih.fees,
      (custom_step hr hf d sender caller args u hu ih.custom).result (P := CustomCapped) ih.custom⟩

theorem deployed_sound : Sound deployed where
  claims id c k := by rw [HasClaim, deployed_claims] at k; cases k
  fees x hx := by
    have h : [("exit-fee", 12), ("express-fee", 13)].all (fun x => (match deployed.var accounts x.1 with | some (.uint v) => decide (v ≤ 200) | _ => true) &&
      (deployed.map accounts "update-requests" (numberKey x.2)).isNone) = true := by decide +kernel
    have := List.all_eq_true.1 h x hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    refine ⟨fun v hv => ?_, fun c add ts v hv => ?_⟩
    · rw [hv] at this; exact of_decide_eq_true this.1
    · rw [this.2] at hv; cases hv
  custom k v hv := by rw [deployed_exit_fees] at hv; cases hv

/-! ## Redeeming -/

theorem redeem_on (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (h1 : flag s hq "protocol-enabled" = true)
    (h2 : flag s accounts "vault-enabled" = true) (h3 : flag s accounts "redeem-enabled" = true) :
    callN hbtc (d + 4) true ctx accounts "check-is-redeem-enabled" [] s = .ok (.ok (.bool true)) s := by
  rw [callN_succ]
  simp only [clar_find] at *
  clar_run [h, h1, h2, h3]

/-- `p` is not on the blacklist that is in use: the soft one, or if that is off, the full one. -/
def NotListed (s : State) (p : Principal) : Prop :=
  ∀ soft full, s.map blacklist "blacklist" (assetKey p) = some (.tuple [("full", .bool full), ("soft", .bool soft)]) →
    if flag s blacklist "soft-blacklist-enabled" then soft = false else flag s blacklist "full-blacklist-enabled" = true → full = false

theorem soft_ok (d : Nat) (ctx : Ctx) (p : Principal) (s : State) (h : Typed s) (hn : NotListed s p) :
    callN hbtc (d + 5) true ctx blacklist "check-is-not-soft" [.principal p] s = .ok (.ok (.bool true)) s := by
  have hb := h.listed (assetKey p)
  rw [callN_succ]
  simp only [NotListed, clar_find, assetKey] at *
  cases h1 : flag s (.contract deployer "blacklist-v1") "soft-blacklist-enabled" <;>
    cases h2 : flag s (.contract deployer "blacklist-v1") "full-blacklist-enabled" <;> rcases hb with hb | ⟨f, b, hb⟩ <;>
    simp only [h1, h2, hb, clar_find] at hn <;>
    try simp only [ite_true, ite_false, forall_const, Bool.false_eq_true] at hn
  all_goals first
    | (obtain rfl := hn _ _ rfl; clar_run [h, hb, h1, h2])
    | clar_run [h, hb, h1, h2]

theorem transfer_ok (d : Nat) (ctx : Ctx) (a : Nat) (p q : Principal) (s : State) (hp : p = ctx.self) (h0 : a ≠ 0) (h1 : p ≠ q)
    (h2 : a ≤ s.ft sbtc "sbtc-token" p) (h3 : s.ft sbtc "sbtc-token" q + a ≤ maxUint)
    (h4 : movedTotal p sbtc "sbtc-token" s.moved + a ≤ maxUint) :
    ∃ t, callN hbtc (d + 1) true ctx sbtc "transfer" [.uint a, .principal p, .principal q, .none] s = .ok (.ok (.bool true)) t ∧
      t.moved = (p, sbtc, "sbtc-token", a) :: s.moved := by
  subst hp
  rw [callN_succ]
  have h2' := Nat.not_lt.2 h2
  have h4' : tooMuchMoved s ctx.self sbtc "sbtc-token" a = false := by simpa [tooMuchMoved] using h4
  simp only [clar_find] at *
  by_cases e : ctx.sender = ctx.self <;> clar_run [e, h0, h1, h2', h3, h4']
  all_goals exact ⟨_, rfl, rfl⟩

/-- What has to be true at the moment of redeeming claim `c`, funded with `a`: it has cooled down, redemptions are on, its user isn't
blacklisted, and the sums stay below 2^128 sats, which is more than all bitcoin. -/
structure CanRedeem (s : State) (c : Claim) (a : Nat) : Prop where
  ready : c.readyAt ≤ s.time
  protocol : flag s hq "protocol-enabled" = true
  vault : flag s accounts "vault-enabled" = true
  redeem : flag s accounts "redeem-enabled" = true
  user : NotListed s c.user
  room : ∀ p ∈ [c.user, feeCollector], spendable s p + a ≤ maxUint
  /-- `moved` is what was sent earlier in the same transaction. -/
  moved : movedTotal Hermetica.vault sbtc "sbtc-token" s.moved + a ≤ maxUint

theorem redeem_internal_ok (d : Nat) (u v : Principal) (id : Nat) (s : State) (h : Typed s) {c : Claim} {a f : Nat}
    (hc : HasClaim s.map id c) (ha : c.assets = some a) (hf : c.fee = some f) (hfa : f < a) (hu : c.user ≠ vault)
    (hcov : a ≤ spendable s vault) (r : CanRedeem s c a) :
    ∃ t, callN hbtc (d + 6) false ⟨u, v, vault⟩ vault "redeem-internal" [.uint id] s = .ok (.ok (.uint (a - f))) t := by
  obtain ⟨user, sh, pr, as, fee, bps, ts, ex⟩ := c
  obtain ⟨hready, -, -, -, hn, hroom, hm⟩ := r
  dsimp only at ha hf hu hready hn hroom
  subst ha hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hroom
  obtain ⟨t1, e1, m1⟩ := transfer_ok (d + 4) ⟨u, v, vault⟩ (a - f) vault user s rfl (by omega) (Ne.symm hu) (by unfold spendable at hcov; omega)
    (by have := hroom.1; unfold spendable at this; omega) (by omega)
  have moved : TokenMoved sbtc "sbtc-token" s vault user (a - f) t1 := by
    rcases Out.Sat.use e1 (sbtc_transfer (d + 4) ⟨u, v, vault⟩ (a - f) vault user none s) with
      ⟨w, t, e, ⟨-, -, k⟩ | ⟨⟨⟨_, k⟩, -⟩, -⟩⟩ | ⟨_, _, e⟩ <;> cases e
    · exact k
    · cases k
  rw [callN_succ]
  have e0 := soft_ok d ⟨u, v, vault⟩ user s h hn
  have hfa' : f ≤ a := Nat.le_of_lt hfa
  simp only [HasClaim, Claim.value, optUint, claimKey] at hc
  simp only [clar_find] at hc ⊢
  clar_run [h, hc, hready, hfa']
  generalize hx : callN hbtc _ _ _ _ "check-is-not-soft" _ _ = x
  obtain rfl := hx.symm.trans e0
  clear hx
  clar_step
  generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
  obtain rfl := hx.symm.trans e1
  clear hx
  clar_step
  by_cases f0 : 0 < f
  · obtain ⟨t2, e2, -⟩ := transfer_ok (d + 4) ⟨u, v, vault⟩ f vault feeCollector t1 rfl (by omega) (by decide)
      (by rw [moved.ft, ite_eq_right (fun e => hu e.2.2.symm), ite_eq_left ⟨rfl, rfl, rfl⟩]; unfold spendable at hcov; omega)
      (by
        obtain ⟨r1, r2⟩ := hroom
        unfold spendable at r1 r2
        rw [moved.ft]
        split
        · omega
        · rw [ite_eq_right (by decide)]; omega)
      (by rw [m1]; simp only [movedTotal, and_self, ite_true]; omega)
    clar_step [f0]
    generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
    obtain rfl := hx.symm.trans e2
    clear hx
    clar_run
    split <;> clar_step <;> exact ⟨_, rfl⟩
  · clar_run [f0]
    split <;> clar_step <;> exact ⟨_, rfl⟩

/-- **Property 17.** A funded claim that has cooled down can be redeemed by anyone while redemptions are on, whatever else has happened:
the call succeeds, and pays the claim in full. -/
theorem redeemable (d : Nat) (sender caller : Principal) (id : Nat) (s : State) (h : Typed s) (hc : ClaimsCovered s) (hs : Sound s)
    {c : Claim} {a : Nat} (hm : HasClaim s.map id c) (ha : c.assets = some a) (r : CanRedeem s c a) :
    ∃ f t, contractCall hbtc (d + 8) sender caller vault "redeem" [.uint id] s = .ok (.ok (.uint (a - f))) t ∧ PaidOutClaim s id c a f t := by
  obtain ⟨hu, -, hf⟩ := hs.claims id c hm
  obtain ⟨f, hf, hfa⟩ := hf a ha
  obtain ⟨t, e⟩ := redeem_internal_ok d sender caller id s h hm ha hf hfa hu (hc.one hm ha) r
  have run : ∃ t, contractCall hbtc (d + 8) sender caller vault "redeem" [.uint id] s = .ok (.ok (.uint (a - f))) t := by
    rw [contractCall, callN_ext _ _ _ _ _ _ _ (by decide +kernel), callN_succ]
    have e0 := redeem_on (d + 3) ⟨sender, caller, vault⟩ s h r.protocol r.vault r.redeem
    simp only [clar_find]
    clar_step
    generalize hx : callN hbtc _ _ _ _ "check-is-redeem-enabled" _ _ = x
    obtain rfl := hx.symm.trans e0
    clear hx
    clar_step
    generalize hx : callN hbtc _ _ _ _ "redeem-internal" _ _ = x
    obtain rfl := hx.symm.trans ((callN_deeper (Nat.le_succ (d + 6)) fun r k => by cases e.symm.trans k).trans e)
    clear hx
    clar_step
    exact ⟨_, rfl⟩
  obtain ⟨t, e⟩ := run
  refine ⟨f, t, e, ?_⟩
  rcases Out.Sat.use e (redeem d ⟨sender, caller, caller⟩ id s h hc true (.inl rfl)) with
    ⟨w, t', e', ⟨c', a', f', e2, p⟩ | ⟨⟨_, k⟩, -⟩⟩ | ⟨_, _, e'⟩ <;> cases e'
  · obtain rfl := Claim.value_inj (Option.some.inj (p.claim.1.symm.trans hm))
    obtain ⟨-, k1, k2, -⟩ := p.claim
    rw [ha] at k1; rw [hf] at k2; cases k1; cases k2
    exact p
  · cases k

/-- **Property 17, over time**, from any state in which the vault has no claims yet and the exit fees are at most 2%, which the contract
for settings enforces. On mainnet, that is the state just before the vault's first claim. -/
theorem redeemable_always (d : Nat) (sender caller : Principal) (id : Nat) {s t : State} (h : Typed s)
    (h0 : ∀ k, s.map vault "claims" k = none) (fees : FeesCapped s) (custom : CustomCapped s) (run : Timeline claimRules s t)
    {c : Claim} {a : Nat} (hm : HasClaim t.map id c) (ha : c.assets = some a) (r : CanRedeem t c a) :
    ∃ f u, contractCall hbtc (d + 8) sender caller vault "redeem" [.uint id] t = .ok (.ok (.uint (a - f))) u ∧ PaidOutClaim t id c a f u :=
  redeemable d sender caller id t (run.typed h) (covered_always h h0 run.history)
    (sound_always h (covered_at_first h0) ⟨fun id c k => (by rw [HasClaim, h0] at k; cases k), fees, custom⟩ run) hm ha r

/-- In particular from `deployed` on. -/
theorem redeemable_from_deployment (d : Nat) (sender caller : Principal) (id : Nat) {s : State} (run : Timeline claimRules deployed s)
    {c : Claim} {a : Nat} (hm : HasClaim s.map id c) (ha : c.assets = some a) (r : CanRedeem s c a) :
    ∃ f t, contractCall hbtc (d + 8) sender caller vault "redeem" [.uint id] s = .ok (.ok (.uint (a - f))) t ∧ PaidOutClaim s id c a f t :=
  redeemable_always d sender caller id deployed_typed deployed_claims deployed_sound.fees deployed_sound.custom run hm ha r

check_axioms redeemable
check_axioms redeemable_always
check_axioms redeemable_from_deployment
check_axioms sound_always

end Hermetica
