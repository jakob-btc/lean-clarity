import Hermetica.Covered

/-!
# Property 6, from deployment on

`covered_call`: no call breaks `ClaimsCovered`, or brings back a claim that is gone. `covered_always` and `paid_once`: so neither
does any number of calls.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- A call to one of the vault's nine public functions, with arguments of the declared types. -/
inductive VaultCall : String → List Value → Prop
  | deposit (a : Nat) (affiliate : Value) : VaultCall "deposit" [.uint a, affiliate]
  | request (n : Nat) (express : Bool) : VaultCall "request-redeem" [.uint n, .bool express]
  | cancel (id : Nat) : VaultCall "cancel-redeem" [.uint id]
  | redeem (id : Nat) : VaultCall "redeem" [.uint id]
  | redeemMany (ids : List Nat) : VaultCall "redeem-many" [.list (ids.map .uint)]
  | pegOut (id fee : Nat) (hash version : List Nat) (h : version.length ≤ 1) :
      VaultCall "redeem-peg-out" [.uint id, .tuple [("hashbytes", .buff hash), ("version", .buff version)], .uint fee]
  | pegOutMany (ids : List Nat) (fee : Nat) (hash version : List Nat) (h : version.length ≤ 1) :
      VaultCall "redeem-peg-out-many" [.list (ids.map .uint), .tuple [("hashbytes", .buff hash), ("version", .buff version)], .uint fee]
  | fund (id : Nat) : VaultCall "fund-claim" [.uint id]
  | fundMany (ids : List Nat) : VaultCall "fund-claim-many" [.list (ids.map .uint)]

/-- The calls that others can make. What this leaves out is what property 6 assumes: a holder of the protocol role never calls the
four `gated` functions itself, except from the contracts here, and sBTC's own protocol never lowers the vault's spendable sBTC. A call to one of the
four functions in `tokenFromCaller` with a token outside the model counts as changing nothing. -/
inductive Call (s : State) (caller : Principal) : Principal → String → List Value → Prop
  | vault {f args} : VaultCall f args → Call s caller vault f args
  | other {r f args} : r ∈ table → r.contract ≠ vault → f ∈ r.fns → ((r.contract, f) ∈ gated → ¬ Role.protocol.holds s caller) →
      Call s caller r.contract f args
  /-- Sending one's own sBTC to Bitcoin. -/
  | withdraw (a fee : Nat) (hash version : List Nat) (h : version.length ≤ 1) : Call s caller SbtcWithdrawal.contract.id
      "initiate-withdrawal-request" [.uint a, .tuple [("hashbytes", .buff hash), ("version", .buff version)], .uint fee]
  | sbtc {f args} : f ∈ ["transfer", "transfer-many"] → Call s caller sbtc f args

/-- What Clarity itself guarantees: stored values have their declared types. -/
structure WellTyped (s : State) : Prop where
  vault : VaultTyped s
  roles : RolesOk s
  sbtc : Counts s

theorem sbtc_checked : (["transfer", "transfer-many"].all fun f => staysWithin hbtc sbtc f { cells := [], trusted := [(sbtc, "transfer")], avoid := [vault] }) = true := by
  decide +kernel

/-- The vault can pay every claim, and what was gone stays gone. -/
def Carries (s t : State) : Prop := ClaimsCovered t ∧ ∀ id, Gone s id → Gone t id

theorem Carries.outside {s t : State} (hc : ClaimsCovered s) (k : VaultKept s t) : Carries s t := ⟨hc.outside k, fun _ h => h.outside k⟩

/-- **Property 6, one call.** Whoever calls whatever function: if the vault could pay every claim before, it can afterwards. -/
theorem covered_call (d : Nat) (sender caller : Principal) (hs : sender ≠ vault) (hu : caller ≠ vault) {p : Principal} {f : String}
    {args : List Value} (s : State) (h : WellTyped s) (hc : ClaimsCovered s) (call : Call s caller p f args) :
    (contractCall hbtc (d + 12) sender caller p f args s).Leaves (Carries s) := by
  have same : Carries s s := ⟨hc, fun _ => id⟩
  cases call with
  | withdraw a fee b w hw =>
    refine Out.Sat.leaves (withdraw (d + 6) ⟨sender, caller, caller⟩ a fee b w hw s h.sbtc) (by decide +kernel) ?_ same
    rintro v s' (⟨n, -, q⟩ | ⟨-, rfl⟩)
    · exact .outside hc (q.kept hs)
    · exact same
  | other hr hv hf hg =>
    exact (outside hr hv hf _ sender caller hs hu args s h.roles hg).imp fun _ => .outside hc
  | sbtc hf =>
    refine (callN_staysWithin (List.all_eq_true.1 sbtc_checked f hf) (VaultKept.tracks (by simp)) ?_ _ _
      ⟨by simpa, by simpa, by simpa⟩ args s).imp fun _ => .outside hc
    intro p g hg d inter ctx args s ho hi
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact sbtc_transfer_outside d inter ctx args s ho hi
  | vault hf =>
    have hn := h.sbtc
    have h := h.vault
    cases hf with
    | deposit a aff =>
      refine Out.Sat.leaves (deposit (d + 2) ⟨sender, caller, caller⟩ s h.base a aff) (by decide +kernel) ?_ same
      rintro v s' (⟨-, r⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.deposited hu r, fun _ g => g.deposited r⟩
      · exact same
    | request n x =>
      refine Out.Sat.leaves (request_redeem d ⟨sender, caller, caller⟩ n x s h) (by decide +kernel) ?_ same
      rintro v s' (⟨c, -, r⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.requested r, fun _ g => g.requested r⟩
      · exact same
    | cancel id =>
      refine Out.Sat.leaves (cancel_redeem d ⟨sender, caller, caller⟩ id s h) (by decide +kernel) ?_ same
      rintro v s' (⟨c, -, -, r⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.cancelled r, fun _ g => g.dropped r.var r.map⟩
      · exact same
    | redeem id =>
      refine Out.Sat.leaves (redeem (d + 4) ⟨sender, caller, caller⟩ id s h hc true (.inl rfl)) (by decide +kernel) ?_ same
      rintro v s' (⟨c, a, f, -, r⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.paidOut r, fun _ g => g.dropped r.var r.map⟩
      · exact same
    | redeemMany ids =>
      refine Out.Sat.leaves (redeem_many (d + 4) ⟨sender, caller, caller⟩ ids s h hc) (by decide +kernel) ?_ same
      rintro v s' (⟨rs, -, run, -, r⟩ | ⟨-, rfl⟩)
      · exact ⟨r, fun _ => run.gone⟩
      · exact same
    | pegOut id m b w hw =>
      refine Out.Sat.leaves (redeem_peg_out (d + 3) ⟨sender, caller, caller⟩ id m b w hw s h hc hn) (by decide +kernel) ?_ same
      rintro v s' (⟨c, a, f, n, t, -, -, -, r, q⟩ | ⟨-, rfl⟩)
      · exact ⟨(hc.paidOut r).outside (q.kept hs), fun _ g => (g.dropped r.var r.map).outside (q.kept hs)⟩
      · exact same
    | pegOutMany ids m b w hw =>
      refine Out.Sat.leaves (redeem_peg_out_many (d + 3) ⟨sender, caller, caller⟩ ids m b w hw s h hc hn) (by decide +kernel) ?_ same
      rintro v s' (⟨a, n, t, -, -, -, run, -, r, q⟩ | ⟨-, rfl⟩)
      · exact ⟨r.outside (q.kept hs), fun _ g => (run.gone g).outside (q.kept hs)⟩
      · exact same
    | fund id =>
      refine Out.Sat.leaves (fund_claim (d + 2) ⟨sender, caller, caller⟩ s h.base id) (by decide +kernel) ?_ same
      rintro v s' (⟨c, -, -, r⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.fundedMany r, fun _ g => g.funded r⟩
      · exact same
    | fundMany ids =>
      refine Out.Sat.leaves (fund_claim_many (d + 2) ⟨sender, caller, caller⟩ s h.base ids) (by decide +kernel) ?_ same
      rintro v s' (⟨l, -, -, -, r, -⟩ | ⟨-, rfl⟩)
      · exact ⟨hc.fundedMany r, fun _ g => g.funded r⟩
      · exact same

/-- What can happen to the contracts from `s` on: calls, whatever comes of them, and time passing. -/
inductive History (s : State) : State → Prop
  | start : History s s
  | call {t t' : State} {d : Nat} {sender caller p : Principal} {f : String} {args : List Value} : History s t → WellTyped t →
      sender ≠ vault → caller ≠ vault → Call t caller p f args →
      ((contractCall hbtc (d + 12) sender caller p f args t).result t).2 = t' → History s t'
  | later {t t' : State} : History s t → t'.var = t.var → t'.map = t.map → t'.ft = t.ft → t'.supply = t.supply → History s t'
  /-- Anything else that leaves the vault's claims and their numbering alone and does not lower its coins, such as sBTC
  minted to, burned from or locked for other accounts. -/
  | elsewhere {t t' : State} : History s t → VaultKept t t' → History s t'

theorem covered_at_first {s : State} (h : ∀ k, s.map vault "claims" k = none) : ClaimsCovered s :=
  ⟨.zero fun id => by rw [satsOf, h]; rfl, .zero fun id => by rw [sharesOf, h]; rfl, fun _ _ => h _⟩

theorem history {s t : State} (h0 : ClaimsCovered s) (h : History s t) : Carries s t := by
  induction h with
  | start => exact ⟨h0, fun _ => id⟩
  | @later t t' _ hv hm hf hs ih =>
    have k : VaultKept t t' := ⟨by rw [hm], by rw [hv], by rw [spendable, spendable, hf]; exact Nat.le_refl _,
      by rw [held_eq, held_eq, hf]; exact Nat.le_refl _⟩
    exact ⟨ih.1.outside k, fun _ g => (ih.2 _ g).outside k⟩
  | @elsewhere t t' _ k ih => exact ⟨ih.1.outside k, fun _ g => (ih.2 _ g).outside k⟩
  | @call t t' d sender caller p f args _ ht hs hu hcall hr ih =>
    have := covered_call d sender caller hs hu t ht ih.1 hcall
    subst hr
    cases hx : contractCall hbtc (d + 12) sender caller p f args t <;> rw [hx] at this <;>
      first | exact ⟨this.1, fun _ g => this.2 _ (ih.2 _ g)⟩ | exact ih

/-- **Property 6.** From a state without claims, such as at deployment, the vault can always pay every claim. -/
theorem covered_always {s t : State} (h0 : ∀ k, s.map vault "claims" k = none) (h : History s t) : ClaimsCovered t :=
  (history (covered_at_first h0) h).1

/-- **Property 12, over time.** Once a claim is paid, no later call can pay it again or cancel it. -/
theorem paid_once {s t u : State} {id a f : Nat} {c : Claim} (hc : ClaimsCovered s) (p : PaidOutClaim s id c a f t) (h : History t u) :
    (∀ c' a' f' v, ¬ PaidOutClaim u id c' a' f' v) ∧ ∀ c' v, ¬ Cancelled u id c' v := by
  have g := ((history (hc.paidOut p) h).2 id (p.gone hc)).2
  constructor
  · intro c' a' f' v q
    have := q.claim.1
    rw [HasClaim, g] at this; cases this
  · intro c' v q
    have := q.claim.1
    rw [HasClaim, g] at this; cases this

check_axioms covered_always
check_axioms paid_once

/-- For example, sBTC's own protocol may mint to someone other than the vault. -/
example {s t : State} (h : History s t) (who : Principal) (n : Nat) (hw : who ≠ vault) :
    History s ((t.setFt sbtc "sbtc-token" who (t.ft sbtc "sbtc-token" who + n)).setSupply sbtc "sbtc-token" (t.supply sbtc "sbtc-token" + n)) :=
  .elsewhere h ⟨rfl, rfl, by simp [spendable, State.setFt, State.setSupply, hw.symm], by simp [held_eq, State.setFt, State.setSupply, clar_find]⟩

end Hermetica
