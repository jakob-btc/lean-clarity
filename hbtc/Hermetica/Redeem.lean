import Hermetica.Vault

/-!
# Requesting, cancelling and paying out a claim
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

clar_stop "state-hbtc-v1.get-redeem-state"
clar_stop "state-hbtc-v1.check-request-redeem-auth"
clar_stop "token-hbtc.transfer"
clar_stop "sbtc-token.transfer"

/-- What a new claim for `n` shares of `user` changes. -/
structure Requested (s : State) (user : Principal) (n : Nat) (c : Claim) (s' : State) : Prop where
  claim : c.user = user ∧ c.shares = n ∧ c.price = none ∧ c.assets = none ∧ c.fee = none
  number : num s' "claim-id" = num s "claim-id" + 1
  map : s'.map = (s.setMap vault "claims" (claimKey (num s "claim-id" + 1)) (some c.value)).map
  /-- The shares move to the vault. No other balance changes. -/
  moved : n ≠ 0 ∧ user ≠ vault ∧ n ≤ held s user
  ft : ∀ c t p, s'.ft c t p = if c = token ∧ t = "hBTC" ∧ p = vault then held s vault + n
    else if c = token ∧ t = "hBTC" ∧ p = user then held s user - n else s.ft c t p
  supply : s'.supply = s.supply
  vars : OnlyChanged ["claim-id", "last-express-ts", "current-express-limit"] s s'
  typed : VaultTyped s'

set_option hygiene false in
macro "soft_check" : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ "check-is-not-soft" _ _ = x
  rcases Out.Sat.use hx (check_not_soft _ _ _ _ h.base) with ⟨w, s1, rfl, e1, rfl | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, by first | rfl | exact e1⟩
  · clar_step
  subst e1
  clar_step))

theorem request_redeem (d : Nat) (ctx : Ctx) (n : Nat) (x : Bool) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 12) true ctx vault "request-redeem" [.uint n, .bool x] s).Sat fun v s' =>
      (∃ c, v = .ok (.uint (num s "claim-id" + 1)) ∧ Requested s ctx.self n c s') ∨ (∃ e, v = .err e) ∧ s' = s := by
  have hb := h.base
  simp only [clar_find]
  clar_step
  generalize hx : callN hbtc _ _ _ _ "get-redeem-state" _ _ = x
  rcases Out.Sat.use hx (redeem_state _ _ _ _ _ h) with ⟨w, s1, rfl, e1, fee, cool, on, on', rfl⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step
  subst e1
  clar_step [h, hb]
  split <;> clar_step [h, hb]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  soft_check
  generalize hx : callN hbtc _ _ _ _ "check-request-redeem-auth" _ _ = x
  rcases Out.Sat.use hx (request_auth _ _ _ _ _ h) with ⟨w, t, rfl, ⟨rfl, ht, hu, -⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  clar_step [ht, ht.base, checked]
  split <;> clar_step [ht, ht.base, checked]
  split <;> clar_step [ht, ht.base, checked]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  split <;> clar_step [ht, ht.base, checked]
  have ht' := (ht.set "claim-id" (num t "claim-id" + 1) (by decide)).log
    (.tuple [("action", .ascii "increment-claim-id"), ("data", .tuple [("new", .uint (num t "claim-id" + 1)), ("old", .uint (num t "claim-id"))]),
      ("user", .principal vault)])
  generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
  rcases Out.Sat.use hx (hbtc_transfer _ _ _ _ _ none _ ht') with ⟨w, t2, rfl, ⟨rfl, hsend, m⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  clar_step
  have hn : num t "claim-id" = num s1 "claim-id" := by
    simp only [num]; rw [hu.1 _ _ (by simp)]
  have hf : ∀ c k p, t2.ft c k p = _ := m.ft
  have hself : (callee false ⟨ctx.sender, ctx.self, vault⟩ vault).self = vault := rfl
  refine .inl ⟨⟨ctx.self, n, none, none, none, fee, t.time + cool, x⟩, by rw [hn], ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_,
    ⟨m.positive, m.distinct, ?_⟩, fun c k p => ?_, ?_, fun c k hk => ?_, ?_⟩
  · show num t2 "claim-id" = _
    rw [← hn, show num t2 "claim-id" = num (t.setVar accounts "claim-id" (.uint (num t "claim-id" + 1))) "claim-id" by
      unfold num; rw [m.var]; rfl]
    show num (t.setVar accounts "claim-id" (.uint _)) "claim-id" = _
    simp [num, State.setVar]
  · show (t2.setMap ..).map = _
    simp only [State.setMap, m.map, State.log, State.setVar, hu.2.1, ← hn]; rfl
  · have := m.enough; simpa [hu.2.2.1, State.log, State.setVar] using this
  · show t2.ft c k p = _
    rw [hf]; simp only [State.log, State.setVar, hu.2.2.1, held]
    (repeat' split) <;> simp_all [clar_find]
  · show t2.supply = _
    rw [m.supply]; exact hu.2.2.2.1
  · show t2.var c k = _
    rw [m.var]
    simp only [List.mem_cons, List.not_mem_nil, or_false, clar_find] at hk
    simp only [State.log, State.setVar]
    rw [ite_eq_right (fun e => hk ⟨e.1, .inl e.2⟩)]
    exact hu.1 c k fun e => hk ⟨e.1, .inr e.2⟩
  · exact (((ht'.congr m.var m.map).setClaim _ ⟨ctx.self, n, none, none, none, fee, t.time + cool, x⟩).log _).log _

/-- What cancelling claim `id` changes: the claim is gone, and its user has the shares back. -/
structure Cancelled (s : State) (id : Nat) (c : Claim) (s' : State) : Prop where
  claim : HasClaim s.map id c ∧ c.assets = none ∧ c.express = false
  map : s'.map = (s.setMap vault "claims" (claimKey id) none).map
  moved : c.shares ≠ 0 ∧ c.user ≠ vault ∧ c.shares ≤ held s vault
  ft : ∀ c' t p, s'.ft c' t p = if c' = token ∧ t = "hBTC" ∧ p = c.user then held s c.user + c.shares
    else if c' = token ∧ t = "hBTC" ∧ p = vault then held s vault - c.shares else s.ft c' t p
  supply : s'.supply = s.supply
  var : s'.var = s.var
  typed : VaultTyped s'

/-- Only the claim's user can cancel it, and only before it is funded. -/
theorem cancel_redeem (d : Nat) (ctx : Ctx) (id : Nat) (s : State) (h : VaultTyped s) :
    (callN hbtc (d + 12) true ctx vault "cancel-redeem" [.uint id] s).Sat fun v s' =>
      (∃ c, v = .ok (.uint c.shares) ∧ c.user = ctx.self ∧ Cancelled s id c s') ∨ (∃ e, v = .err e) ∧ s' = s := by
  have hb := h.base
  have hc := hb.claims (claimKey id)
  simp only [clar_find, claimKey] at *
  rcases hc with hc | ⟨⟨user, sh, pr, as, fee, bps, ts, ex⟩, hc⟩
  · clar_run [h, hb, hc]; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  simp only [Claim.value] at hc
  rcases as with _ | a <;> simp only [optUint] at hc <;> clar_step [h, hb, hc] <;> split <;> clar_step [h, hb, hc]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  split <;> clar_step [h, hb, hc]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  soft_check
  generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
  rcases Out.Sat.use hx (hbtc_transfer _ _ _ _ _ none _ h) with ⟨w, t2, rfl, ⟨rfl, hsend, m⟩ | ⟨⟨e, rfl⟩, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  clar_step [m.map, hc]
  refine .inl ⟨⟨user, sh, pr, none, fee, bps, ts, ex⟩, rfl, by simp_all, ⟨⟨hc, rfl, by assumption⟩, ?_, ⟨m.positive, ?_, m.enough⟩,
    fun c k p => ?_, m.supply, m.var, (((h.congr m.var m.map).dropClaim _).log _)⟩⟩
  · show (t2.setMap ..).map = _
    simp only [State.setMap, m.map]; rfl
  · exact fun e => m.distinct (by simp_all [clar_find])
  · show t2.ft c k p = _
    rw [m.ft]; rfl

/-- What paying out claim `id`, funded with `a` sats of which `f` are the fee, changes. -/
structure PaidOutClaim (s : State) (id : Nat) (c : Claim) (a f : Nat) (s' : State) : Prop where
  claim : HasClaim s.map id c ∧ c.assets = some a ∧ c.fee = some f ∧ c.readyAt ≤ s.time
  /-- The claim is gone, so it can't be paid or cancelled again. -/
  map : s'.map = (s.setMap vault "claims" (claimKey id) none).map
  moved : f < a ∧ c.user ≠ vault ∧ a ≤ spendable s vault
  /-- The user gets the claim less its fee, and the fee collector the fee, out of the vault. No other balance changes. -/
  ft : ∀ c' t p, s'.ft c' t p + (if c' = sbtc ∧ t = "sbtc-token" ∧ p = vault then a else 0) = s.ft c' t p +
    (if c' = sbtc ∧ t = "sbtc-token" ∧ p = c.user then a - f else 0) + (if c' = sbtc ∧ t = "sbtc-token" ∧ p = feeCollector then f else 0)
  supply : s'.supply = s.supply
  var : s'.var = s.var
  time : s'.time = s.time
  typed : VaultTyped s'

/-- Two payments out of `v`, of `n` to `u` and then `f` to `w`, added up. -/
theorem two_payments {F G H : Principal → Nat} {v u w : Principal} {n f : Nat} (hu : u ≠ v) (hw : w ≠ v) (hn : n + f ≤ F v)
    (h1 : ∀ r, G r = if r = u then F u + n else if r = v then F v - n else F r)
    (h2 : ∀ r, H r = if r = w then G w + f else if r = v then G v - f else G r) (p : Principal) :
    H p + (if p = v then n + f else 0) = F p + (if p = u then n else 0) + (if p = w then f else 0) := by
  have a := h1 p; have b := h1 v; have c := h1 w; have e := h2 p
  rw [ite_eq_right (Ne.symm hu), ite_eq_left rfl] at b
  by_cases p1 : p = v
  · subst p1; rw [ite_eq_right (Ne.symm hw), ite_eq_left rfl] at e
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hu), ite_eq_right (Ne.symm hw)]; omega
  · rw [ite_eq_right p1] at a e ⊢
    by_cases p2 : p = w
    · subst p2; rw [ite_eq_left rfl] at e ⊢; split at a <;> simp_all <;> omega
    · rw [ite_eq_right p2] at e ⊢; split at a <;> simp_all

/-- If the vault's sBTC covers the claim, an error leaves everything as it was, although no transaction is undone. -/
theorem redeem_internal (d : Nat) (u v : Principal) (id : Nat) (s : State) (h : VaultTyped s)
    (hcov : ∀ c a, HasClaim s.map id c → c.assets = some a → a ≤ spendable s vault) :
    (callN hbtc (d + 6) false ⟨u, v, vault⟩ vault "redeem-internal" [.uint id] s).Sat fun r s' =>
      (∃ c a f, r = .ok (.uint (a - f)) ∧ PaidOutClaim s id c a f s') ∨ (∃ e, r = .err e) ∧ s' = s := by
  have hb := h.base
  have hc := hb.claims (claimKey id)
  simp only [clar_find, claimKey] at *
  rcases hc with hc | ⟨⟨user, sh, pr, as, fee, bps, ts, ex⟩, hc⟩
  · clar_run [h, hb, hc]; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  have hcov := fun a => hcov _ a hc
  simp only [Claim.value] at hc
  rcases as with _ | a <;> rcases fee with _ | f <;> simp only [optUint] at hc <;> clar_step [h, hb, hc]
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  have hcov : a ≤ spendable s vault := hcov a rfl
  split <;> clar_step [h, hb, hc]
  split <;> clar_step [h, hb, hc]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  rename_i hfa hready
  soft_check
  generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
  rcases Out.Sat.use hx (sbtc_transfer _ _ _ _ _ none _) with ⟨w, t1, rfl, ⟨rfl, -, m⟩ | ⟨⟨⟨e, rfl⟩, rfl⟩, -⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  have hpos := m.positive
  have huser : user ≠ vault := fun e => m.distinct (by simp_all [clar_find])
  have hv1 : spendable t1 vault = spendable s1 vault - (a - f) := by
    show t1.ft sbtc "sbtc-token" vault = _
    rw [m.ft, ite_eq_right (fun e => huser e.2.2.symm), ite_eq_left ⟨rfl, rfl, rfl⟩]
    rfl
  clar_step
  split <;> clar_step [m.map, hc]
  · generalize hx : callN hbtc _ _ _ _ "transfer" _ _ = x
    rcases Out.Sat.use hx (sbtc_transfer _ _ _ _ _ none _) with ⟨w, t2, rfl, ⟨rfl, -, m2⟩ | ⟨⟨⟨e, rfl⟩, rfl⟩, hbad⟩⟩ | ⟨e, s2, rfl⟩ <;> clear hx
    rotate_left
    · exfalso
      rcases hbad with h0 | h0 | h0 | h0
      · omega
      · exact absurd h0 (by simp)
      · have h0 : spendable _ vault < f := h0
        omega
      · exact h0 (.inr rfl)
    · clar_step
    clar_step [m2.map, m.map, hc]
    refine .inl ⟨⟨user, sh, pr, some a, some f, bps, ts, ex⟩, a, f, rfl, ⟨hc, rfl, rfl, hready⟩, ?_, ⟨by omega, huser, hcov⟩,
      fun c k p => ?_, m2.supply.trans m.supply, m2.var.trans m.var, m2.time.trans m.time,
      ((h.congr (m2.var.trans m.var) (m2.map.trans m.map)).log _).dropClaim _⟩
    · simp only [State.setMap, State.log, m2.map, m.map]; rfl
    · show t2.ft c k p + _ = _
      by_cases hck : c = sbtc ∧ k = "sbtc-token"
      · obtain ⟨rfl, rfl⟩ := hck
        have := two_payments (F := s1.ft sbtc "sbtc-token") (G := t1.ft sbtc "sbtc-token") (H := t2.ft sbtc "sbtc-token") (v := vault) (u := user)
          (w := feeCollector) (n := a - f) (f := f) huser (by decide) (by rw [Nat.sub_add_cancel hfa]; exact hcov)
          (fun r => by rw [m.ft]; simp only [true_and]; rfl) (fun r => by rw [m2.ft]; simp only [true_and]; rfl) p
        rw [Nat.sub_add_cancel hfa] at this
        simpa only [true_and] using this
      · have n1 : ∀ q : Principal, ¬(c = sbtc ∧ k = "sbtc-token" ∧ p = q) := fun q e => hck ⟨e.1, e.2.1⟩
        simp only [n1, ite_false, Nat.add_zero]
        rw [m2.ft, ite_eq_right (n1 _), ite_eq_right (n1 _), m.ft, ite_eq_right (n1 _), ite_eq_right (n1 _)]
  · refine .inl ⟨⟨user, sh, pr, some a, some f, bps, ts, ex⟩, a, f, rfl, ⟨hc, rfl, rfl, hready⟩, ?_, ⟨by omega, huser, hcov⟩,
      fun c k p => ?_, m.supply, m.var, m.time, ((h.congr m.var m.map).log _).dropClaim _⟩
    · simp only [State.setMap, State.log, m.map]; rfl
    · show t1.ft c k p + _ = _
      by_cases hck : c = sbtc ∧ k = "sbtc-token"
      · obtain ⟨rfl, rfl⟩ := hck
        have := two_payments (F := s1.ft sbtc "sbtc-token") (G := t1.ft sbtc "sbtc-token") (H := t1.ft sbtc "sbtc-token") (v := vault) (u := user)
          (w := feeCollector) (n := a - f) (f := f) huser (by decide) (by rw [Nat.sub_add_cancel hfa]; exact hcov)
          (fun r => by rw [m.ft]; simp only [true_and]; rfl) (fun r => by
            have f0 : f = 0 := by omega
            rw [f0]; (repeat' split) <;> simp_all) p
        rw [Nat.sub_add_cancel hfa] at this
        simpa only [true_and] using this
      · have n1 : ∀ q : Principal, ¬(c = sbtc ∧ k = "sbtc-token" ∧ p = q) := fun q e => hck ⟨e.1, e.2.1⟩
        simp only [n1, ite_false, Nat.add_zero]
        rw [m.ft, ite_eq_right (n1 _), ite_eq_right (n1 _)]

end Hermetica
