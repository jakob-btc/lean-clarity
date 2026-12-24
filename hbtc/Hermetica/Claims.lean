import Hermetica.Deposit

/-!
# Properties 4 and 5: funding claims

Funding a claim fixes its value at the current share price, moves that sBTC from the reserve to the vault
and burns the claim's shares. `fund_claim` and `fund_claim_many` say what one call does, and that the exact
share price does not fall. `round_trip` follows: a deposit's shares are never worth more than the deposit.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- What `shares` are worth at the displayed price, rounded down. -/
def assetsFor (shares price : Nat) : Nat := shares * price / 100000000

/-- A claim after funding at `price`. -/
def Claim.fund (c : Claim) (price : Nat) : Claim :=
  { c with price := some price, assets := some (assetsFor c.shares price), fee := some (assetsFor c.shares price * c.feeBps / 10000) }

/-- The vault holds claim `id`, with these details. -/
def HasClaim (m : MapStore) (id : Nat) (c : Claim) : Prop := m vault "claims" (claimKey id) = some c.value

/-- What a list of claims, with their numbers, is worth in total at one price, and how many shares they hold. -/
def worth (price : Nat) : List (Nat × Claim) → Nat
  | [] => 0
  | (_, c) :: l => assetsFor c.shares price + worth price l
def sharesIn : List (Nat × Claim) → Nat
  | [] => 0
  | (_, c) :: l => c.shares + sharesIn l

/-- Between `m` and `m'`, exactly the claims in `l` were funded, each once, and no other entry changed. -/
structure ClaimsFunded (price : Nat) (l : List (Nat × Claim)) (m m' : MapStore) : Prop where
  each : ∀ x ∈ l, HasClaim m x.1 x.2 ∧ x.2.assets = none ∧ 0 < assetsFor x.2.shares price ∧
    HasClaim m' x.1 (x.2.fund price)
  once : (l.map Prod.fst).Nodup
  rest : ∀ c n k, ¬(c = vault ∧ n = "claims" ∧ ∃ id ∈ l.map Prod.fst, k = claimKey id) → m' c n k = m c n k

/-- What every successful funding of the claims `l` does. -/
structure Funded (s : State) (l : List (Nat × Claim)) (s' : State) : Prop where
  claims : ClaimsFunded (price s) l s.map s'.map
  /-- Net assets fall by exactly what the claims are worth, and their shares are burned. -/
  net : netAssets s' = netAssets s - worth (price s) l
  shares : shares s = shares s' + sharesIn l
  /-- Property 13. The books and the reserve shrink by the same amount (`paid`). -/
  books : totalAssets s = totalAssets s' + worth (price s) l
  /-- Property 4. When no shares remain there is no price, and what rounding left goes to the next depositor. -/
  price : 0 < Hermetica.shares s' → PriceKept s s'
  /-- The reserve pays the vault, whose own shares are burned. No other balance changes. -/
  paid : SbtcMoved s reserve vault (worth (Hermetica.price s) l) s'
  held : held s vault = held s' vault + sharesIn l
  others : ∀ q, q ≠ vault → Hermetica.held s' q = Hermetica.held s q
  /-- Nothing else changes. -/
  supplies : ∀ c t, ¬(c = token ∧ t = "hBTC") → s'.supply c t = s.supply c t
  vars : OnlyChanged amounts s s'

/-- What processing claim `id` at price `p` does. `m` says whether the caller is a manager, if that was asked. -/
def Processed (s : State) (id p : Nat) (c : Claim) (m : Option Bool) (s' : State) : Prop :=
  c.assets = none ∧ 0 < assetsFor c.shares p ∧ (∀ b, m = some b → b = true ∨ c.readyAt ≤ s.time) ∧
    ∃ e, s' = (s.setMap vault "claims" (claimKey id) (some (c.fund p).value)).log e
def optBool : Option Bool → Value
  | none => .none
  | some b => .some (.bool b)

theorem process_claim (d : Nat) (u v : Principal) (s : State) (id p : Nat) (c : Claim) (m : Option Bool) :
    (callN hbtc (d + 3) false ⟨u, v, vault⟩ vault "process-claim" [.uint id, c.value, .uint p, optBool m] s).Sat
      fun r s' => (r = .ok (.tuple [("assets", .uint (assetsFor c.shares p)), ("shares", .uint c.shares)]) ∧
        Processed s id p c m s') ∨ ∃ e, r = .err e := by
  obtain ⟨user, sh, pr, as, fee, bps, ts, ex⟩ := c
  simp only [clar_find, Claim.value]
  rcases as with _ | a <;> rcases m with _ | _ | _ <;> simp only [optUint, optBool] <;> clar_run
  all_goals first
    | exact .inr ⟨_, rfl⟩
    | exact .inl ⟨rfl, rfl, ‹_›, by simp <;> assumption, _, rfl⟩

theorem claimKey_inj {i j : Nat} (h : claimKey i = claimKey j) : i = j := by simpa [claimKey] using h
theorem Claim.assets_eq {a b : Claim} (h : a.value = b.value) : a.assets = b.assets := by
  have : optUint a.assets = optUint b.assets := by simp only [Claim.value, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2
  revert this; cases a.assets <;> cases b.assets <;> simp [optUint]

/-- A state in which some claims are processed and nothing has been paid yet. -/
structure InProgress (s : State) (p : Nat) (l : List (Nat × Claim)) (t : State) : Prop where
  claims : ClaimsFunded p l s.map t.map
  typed : Typed t
  var : t.var = s.var
  ft : t.ft = s.ft
  supply : t.supply = s.supply
  time : t.time = s.time

theorem InProgress.nil {s : State} (h : Typed s) (p : Nat) : InProgress s p [] s :=
  ⟨⟨by simp, by simp, fun _ _ _ _ => rfl⟩, h, rfl, rfl, rfl, rfl⟩

theorem InProgress.log {s t : State} {p l} (a : InProgress s p l t) (e : Value) : InProgress s p l (t.log e) :=
  ⟨a.claims, a.typed.log e, a.var, a.ft, a.supply, a.time⟩

theorem InProgress.cons {s t t' : State} {p l id c m} (a : InProgress s p l t) (hc : HasClaim t.map id c)
    (b : Processed t id p c m t') : InProgress s p ((id, c) :: l) t' := by
  obtain ⟨b1, b2, -, e, rfl⟩ := b
  have hn : id ∉ l.map Prod.fst := by
    intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have := Claim.assets_eq (Option.some.inj (hc.symm.trans (a.claims.each x hx).2.2.2))
    rw [b1] at this; simp [Claim.fund] at this
  have hs : HasClaim s.map id c := by
    rw [HasClaim, ← a.claims.rest]
    · exact hc
    · rintro ⟨-, -, i, hi, he⟩; exact hn (claimKey_inj he ▸ hi)
  refine ⟨⟨fun x hx => ?_, List.nodup_cons.2 ⟨hn, a.claims.once⟩, fun c' n k hk => ?_⟩,
    (a.typed.setClaim _ _).log e, a.var, a.ft, a.supply, a.time⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hs, b1, b2, by simp [HasClaim, State.log, State.setMap]⟩
    · obtain ⟨c1, c2, c3, c4⟩ := a.claims.each x hx
      refine ⟨c1, c2, c3, ?_⟩
      have : claimKey x.1 ≠ claimKey id := fun h => hn (claimKey_inj h ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
      simpa [HasClaim, State.log, State.setMap, this] using c4
  · have h1 : ¬(c' = vault ∧ n = "claims" ∧ k = claimKey id) := fun h =>
      hk ⟨h.1, h.2.1, id, by simp, h.2.2⟩
    simp only [State.log, State.setMap, ite_eq_right h1]
    exact a.claims.rest c' n k fun h => hk ⟨h.1, h.2.1, by
      obtain ⟨i, hi, he⟩ := h.2.2; exact ⟨i, by simp only [List.map_cons, List.mem_cons]; exact .inr hi, he⟩⟩

theorem worth_le (p : Nat) (l : List (Nat × Claim)) : worth p l * 100000000 ≤ sharesIn l * p := by
  induction l with
  | nil => simp [worth, sharesIn]
  | cons x l ih =>
    have : assetsFor x.2.shares p * 100000000 ≤ x.2.shares * p := by
      unfold assetsFor; exact Nat.div_mul_le_self _ _
    show (assetsFor x.2.shares p + worth p l) * 100000000 ≤ (x.2.shares + sharesIn l) * p
    rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add this ih

/-- Paying `a` for `n` shares keeps the price, when `a` is at most their value at the rounded-down price. -/
theorem price_down {N S a n p : Nat} (hp : p * S ≤ N * 100000000) (ha : a * 100000000 ≤ n * p) : a * S ≤ n * N := by
  have h1 : a * 100000000 * S ≤ n * p * S := Nat.mul_le_mul_right _ ha
  have h2 : n * (p * S) ≤ n * (N * 100000000) := Nat.mul_le_mul_left _ hp
  have e1 : a * 100000000 * S = a * S * 100000000 := Nat.mul_right_comm _ _ _
  have e2 : n * p * S = n * (p * S) := Nat.mul_assoc _ _ _
  have e3 : n * (N * 100000000) = n * N * 100000000 := (Nat.mul_assoc _ _ _).symm
  omega

theorem price_le (s : State) (h : 0 < shares s) :
    price s * shares s ≤ (totalAssets s - pendingFees s - pendingRf s) * 100000000 := by
  rw [price, ite_eq_left h]; exact Nat.div_mul_le_self _ _

theorem funded_of {s t1 t2 s' : State} {l : List (Nat × Claim)} (a : InProgress s (price s) l t1)
    (p : Paid t1 reserve vault (worth (price s) l) t2)
    (b : Updated t2 [("total-assets", worth (price s) l, false)] none (some (sharesIn l, false, vault)) s') :
    Funded s l s' := by
  have hnum : ∀ n, num t2 n = num s n := fun n => by simp only [num, p.var, a.var]
  have hsh : Hermetica.shares t2 = Hermetica.shares s := by simp only [Hermetica.shares, p.supply, a.supply]
  have hh : ∀ q, Hermetica.held t2 q = Hermetica.held s q := fun q => by
    simp only [Hermetica.held, p.ft, a.ft]; simp [clar_find]
  have b1 := b.fees; have b2 := b.rf; have b3 := b.assets; have b0 := b.before.1; have b9 := b.solvent
  obtain ⟨c1, c2, c3, c4, c5⟩ := b.tokens
  simp only [pendingFees, pendingRf, totalAssets, hnum, delta, signed, rewardDelta, String.reduceEq, ite_true, ite_false,
    Bool.false_eq_true, Int.add_zero, hsh, hh] at b0 b1 b2 b3 b9 c2 c3
  have hnet : netAssets s' = netAssets s - worth (price s) l := by
    simp only [netAssets, pendingFees, pendingRf, totalAssets]; omega
  have hshares : Hermetica.shares s = Hermetica.shares s' + sharesIn l := by omega
  refine ⟨?_, hnet, hshares, by simp only [totalAssets]; omega, fun h0 => ?_, ⟨p.distinct, ?_, fun c t q hc => ?_⟩, by omega, fun q hq => ?_,
    fun c t hc => by rw [c5 c t hc, p.supply, a.supply], ?_⟩
  · rw [b.map, p.map]; exact a.claims
  · have h := price_down (price_le s (by omega)) (worth_le (price s) l)
    have e : netAssets s = (totalAssets s - pendingFees s - pendingRf s : Nat) := by
      simp only [netAssets, pendingFees, pendingRf, totalAssets]; omega
    rw [PriceKept, hnet, e]
    generalize totalAssets s - pendingFees s - pendingRf s = N at *
    have h' : (worth (price s) l : Int) * Hermetica.shares s ≤ sharesIn l * N := by exact_mod_cast h
    have hS : (Hermetica.shares s : Int) = Hermetica.shares s' + sharesIn l := by exact_mod_cast hshares
    rw [Int.sub_mul]
    have : (N : Int) * Hermetica.shares s = N * Hermetica.shares s' + sharesIn l * N := by
      rw [hS, Int.mul_add, Int.mul_comm (N : Int) (sharesIn l)]
    omega
  · have := p.enough; simpa only [spendable, a.ft] using this
  · rw [c4 c t q (fun h => hc ⟨h.1, h.2.1⟩), p.ft]; simp only [spendable, a.ft]
  · rw [← hh q]; exact c4 _ _ _ (fun h => hq h.2.2)
  · exact fun c n hc => by rw [b.noReward rfl c n hc, p.var, a.var]

clar_stop "vault-hbtc-v1-2.process-claim"

set_option hygiene false in
/-- Take the result of the closed call `f` from its specification. Errors end the proof. -/
macro "use_spec" f:str spec:term " with " good:rcasesPat : tactic => `(tactic| (
  generalize hx : callN hbtc _ _ _ _ $f _ _ = x
  rcases Out.Sat.use hx $spec with ⟨v, s1, rfl, $good | ⟨e, rfl⟩⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step))

set_option hygiene false in
/-- The end of both funding functions: the reserve pays, then the accounting is updated. -/
macro "pay_and_book" a:term : tactic => `(tactic| (
  use_spec "transfer" (pay _ _ _ _ _ _ (($a).typed.congr rfl rfl) (.inl rfl)) with ⟨rfl, p1⟩
  clar_step
  use_spec "update-state" (any_update _ _ _ (p1.typed (($a).typed.congr rfl rfl)) [("total-assets", _, false)] none (some (_, false, _)))
    with ⟨rfl, _, b⟩
  clar_step))

/-- Property 4 for one claim. Anyone may fund it once it has cooled down; a manager may at any time. -/
theorem fund_claim (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (id : Nat) :
    (callN hbtc (d + 10) true ctx vault "fund-claim" [.uint id] s).Sat fun v s' =>
      (∃ c, v = .ok (.uint (assetsFor c.shares (price s))) ∧ (hasRole s.map 4 ctx.self = true ∨ c.readyAt ≤ s.time) ∧
        Funded s [(id, c)] s') ∨ (∃ e, v = .err e) ∧ s' = s := by
  have hc := h.claims (claimKey id)
  simp only [clar_find, claimKey] at *
  rcases hc with hc | ⟨c, hc⟩ <;> clar_step [h, hc, checked]
  all_goals
    generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
    rcases Out.Sat.use hx (share_price_ext _ _ _ h) with ⟨v, s1, rfl, rfl, hs, -⟩ | ⟨e, s1, rfl⟩ <;> clear hx
    rotate_left
    · clar_step
    subst s1
    clar_step [h, hc, checked]
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  use_spec "process-claim" (process_claim _ _ _ _ id _ c (some _)) with ⟨rfl, a⟩
  clar_step
  have a' := (InProgress.nil h (price s)).cons hc a
  pay_and_book a'
  exact .inl ⟨c, rfl, a.2.2.1 _ rfl, funded_of a' p1 b.log⟩

theorem InProgress.missing {s t : State} {p l id} (a : InProgress s p l t)
    (hc : t.map vault "claims" (claimKey id) = none) : s.map vault "claims" (claimKey id) = none := by
  rw [← a.claims.rest]
  · exact hc
  · rintro ⟨-, -, i, hi, he⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have := (a.claims.each x hx).2.2.2
    rw [HasClaim, ← he, hc] at this; simp at this

/-- The running total of `fund-claim-many`. -/
def runningTotal (p : Nat) (l : List (Nat × Claim)) : Value :=
  .ok (.tuple [("share-price", .uint p), ("total-assets", .uint (worth p l)), ("total-shares", .uint (sharesIn l))])

theorem fund_iter (d : Nat) (u v : Principal) (s t : State) (id p : Nat) (l : List (Nat × Claim))
    (a : InProgress s p l t) :
    (callN hbtc (d + 4) false ⟨u, v, vault⟩ vault "fund-claim-iter" [.uint id, runningTotal p l] t).Sat fun r t' =>
      (∃ l', r = runningTotal p l' ∧ InProgress s p l' t' ∧
        ∀ i, i ∈ l'.map Prod.fst ↔ i ∈ l.map Prod.fst ∨ i = id ∧ s.map vault "claims" (claimKey id) ≠ none) ∨
      ∃ e, r = .err e := by
  have hc := a.typed.claims (claimKey id)
  rcases hc with hc | ⟨c, hc⟩
  · have hm := a.missing hc
    simp only [clar_find, claimKey, runningTotal] at *
    clar_run [a.typed, hc]
    exact .inl ⟨l, rfl, a.log _, fun i => by simp [hm]⟩
  · simp only [clar_find, claimKey, runningTotal] at *
    clar_step [a.typed, hc]
    generalize hx : callN hbtc _ _ _ _ "process-claim" _ _ = x
    rcases Out.Sat.use hx (process_claim _ _ _ _ id p c none) with ⟨w, t1, rfl, ⟨rfl, b⟩ | ⟨e, rfl⟩⟩ | ⟨e, t1, rfl⟩ <;> clear hx
    rotate_left
    · clar_step; exact .inr ⟨_, rfl⟩
    · clar_step
    have a' := a.cons hc b
    clar_run [a'.typed]
    refine .inl ⟨(id, c) :: l, ?_, a', fun i => ?_⟩
    · simp only [worth, sharesIn, Nat.add_comm]
    · have hs := (a'.claims.each (id, c) (by simp)).1
      simp only [HasClaim, claimKey, clar_find] at hs
      simp only [List.map_cons, List.mem_cons, hs]
      constructor
      · rintro (h | h)
        · exact .inr ⟨h, by simp⟩
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl h.1

/-- After an error the rest of the list changes nothing and the error stays. -/
theorem fund_err (d : Nat) (u v : Principal) (e : Value) (ids : List Nat) : ∀ t : State,
    (foldVals (callN hbtc (d + 4)) ⟨u, v, vault⟩ "fund-claim-iter" (ids.map .uint) (.err e) t).Sat fun r _ => ∃ e, r = .err e := by
  induction ids with
  | nil => exact fun t => ⟨e, rfl⟩
  | cons id ids ih =>
    intro t
    have : callN hbtc (d + 4) false ⟨u, v, vault⟩ vault "fund-claim-iter" [.uint id, .err e] t = .ok (.err e) t := by
      simp only [clar_find]; clar_run
    simp only [List.map_cons, foldVals, this]
    exact ih t

theorem fund_iters (d : Nat) (u v : Principal) (s : State) (p : Nat) (ids : List Nat) :
    ∀ (t : State) (l : List (Nat × Claim)), InProgress s p l t →
    (foldVals (callN hbtc (d + 4)) ⟨u, v, vault⟩ "fund-claim-iter" (ids.map .uint) (runningTotal p l) t).Sat fun r t' =>
      (∃ l', r = runningTotal p l' ∧ InProgress s p l' t' ∧
        ∀ i, i ∈ l'.map Prod.fst ↔ i ∈ l.map Prod.fst ∨ i ∈ ids ∧ s.map vault "claims" (claimKey i) ≠ none) ∨
      ∃ e, r = .err e := by
  induction ids with
  | nil => exact fun t l a => .inl ⟨l, rfl, a, by simp⟩
  | cons id ids ih =>
    intro t l a
    simp only [List.map_cons, foldVals]
    generalize hx : callN hbtc _ _ _ _ "fund-claim-iter" _ _ = x
    rcases Out.Sat.use hx (fund_iter d u v s t id p l a) with ⟨w, t1, rfl, ⟨l1, rfl, a1, h1⟩ | ⟨e, rfl⟩⟩ | ⟨e, t1, rfl⟩ <;> clear hx
    · refine Out.Sat.imp (ih t1 l1 a1) ?_
      rintro r t' (⟨l', rfl, a', h'⟩ | h)
      · refine .inl ⟨l', rfl, a', fun i => ?_⟩
        rw [h', h1, List.mem_cons]
        constructor
        · rintro ((h | ⟨rfl, h⟩) | h)
          · exact .inl h
          · exact .inr ⟨.inl rfl, h⟩
          · exact .inr ⟨.inr h.1, h.2⟩
        · rintro (h | ⟨rfl | h, h2⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨rfl, h2⟩)
          · exact .inr ⟨h, h2⟩
      · exact .inr h
    · exact (fund_err d u v e ids t1).imp fun _ _ h => .inr h
    · trivial

/-- Property 4 for a list. Only a manager may do it. A number without a claim is skipped; a claim that is
listed twice or already funded makes the whole call fail. -/
theorem fund_claim_many (d : Nat) (ctx : Ctx) (s : State) (h : Typed s) (ids : List Nat) :
    (callN hbtc (d + 10) true ctx vault "fund-claim-many" [.list (ids.map .uint)] s).Sat fun v s' =>
      (∃ l, v = .ok (.bool true) ∧ hasRole s.map 4 ctx.self = true ∧ l ≠ [] ∧ Funded s l s' ∧
        ∀ i, i ∈ l.map Prod.fst ↔ i ∈ ids ∧ s.map vault "claims" (claimKey i) ≠ none) ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_step [h, checked]
  generalize hx : callN hbtc _ _ _ _ "get-share-price" _ _ = x
  rcases Out.Sat.use hx (share_price_ext _ _ _ h) with ⟨v, s1, rfl, rfl, hs, -⟩ | ⟨e, s1, rfl⟩ <;> clear hx
  rotate_left
  · clar_step
  subst s1
  clar_step [h, checked]
  split
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  clar_step [h, checked]
  split <;> clar_step [h, checked]
  rotate_left
  · exact .inr ⟨⟨_, rfl⟩, rfl⟩
  generalize hx : foldVals _ _ _ _ _ _ = x
  rcases Out.Sat.use hx (fund_iters (d + 5) _ _ s (price s) ids s [] (.nil h _)) with
    ⟨v, t, rfl, ⟨l, rfl, a, hl⟩ | ⟨e, rfl⟩⟩ | ⟨e, t, rfl⟩ <;> clear hx
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  · clar_step
  simp only [runningTotal]
  clar_step
  split
  rotate_left
  · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
  clar_step
  pay_and_book a
  refine .inl ⟨l, rfl, ‹_›, ?_, funded_of a p1 b.log, fun i =>
    ⟨fun h => ((hl i).1 h).resolve_left (by simp), fun h => (hl i).2 (.inr h)⟩⟩
  rintro rfl
  simp [worth] at *

/-- How much rounding can leave behind: at most one sat per claim, plus one per 100000000 shares funded. -/
theorem rounding_left {s : State} (h : 0 < shares s) (l : List (Nat × Claim)) :
    sharesIn l * (totalAssets s - pendingFees s - pendingRf s) * 100000000 ≤
      (worth (price s) l * 100000000 + sharesIn l + l.length * 100000000) * shares s := by
  have hp : (totalAssets s - pendingFees s - pendingRf s) * 100000000 ≤ (price s + 1) * shares s := by
    rw [price, ite_eq_left h]
    exact Nat.le_of_lt (by have := Nat.lt_div_mul_add (a := (totalAssets s - pendingFees s - pendingRf s) * 100000000) h; rw [Nat.add_mul]; omega)
  have hw : sharesIn l * price s ≤ worth (price s) l * 100000000 + l.length * 100000000 := by
    induction l with
    | nil => simp [worth, sharesIn]
    | cons x l ih =>
      have : x.2.shares * price s < assetsFor x.2.shares (price s) * 100000000 + 100000000 := by
        unfold assetsFor; exact Nat.lt_div_mul_add (by decide)
      show (x.2.shares + sharesIn l) * price s ≤ (assetsFor x.2.shares (price s) + worth (price s) l) * 100000000 +
        (l.length + 1) * 100000000
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  calc sharesIn l * (totalAssets s - pendingFees s - pendingRf s) * 100000000
      ≤ sharesIn l * ((price s + 1) * shares s) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
    _ = (sharesIn l * price s + sharesIn l) * shares s := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Property 5. Shares from a deposit, funded while net assets and supply are as that deposit left them, are
never worth more than was deposited. The exit fee then comes off this. -/
theorem round_trip {s s1 t : State} {user : Principal} {assets n : Nat} (h0 : 0 < shares s)
    (a : Deposited s user assets s1) (hn : n ≤ sharesFor s assets)
    (ha : netAssets t = netAssets s1) (hs : shares t = shares s1) : assetsFor n (price t) ≤ assets := by
  have hS := a.shares
  have hp := price_le t (by omega)
  have h1 : sharesFor s assets * (totalAssets s - pendingFees s - pendingRf s) ≤ assets * shares s := by
    rw [sharesFor, ite_eq_left h0]; exact Nat.div_mul_le_self _ _
  have h2 : totalAssets t - pendingFees t - pendingRf t ≤ (totalAssets s - pendingFees s - pendingRf s) + assets := by
    have := a.net; simp only [netAssets] at *; omega
  rw [hs, hS] at hp
  generalize sharesFor s assets = m at *
  generalize totalAssets s - pendingFees s - pendingRf s = N at *
  generalize totalAssets t - pendingFees t - pendingRf t = N1 at *
  have h3 : assetsFor n (price t) * 100000000 ≤ m * price t :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ hn)
  have h4 := price_down hp h3
  have h5 : m * N1 ≤ assets * (shares s + m) := by
    refine Nat.le_trans (Nat.mul_le_mul_left m h2) ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm assets m]; omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h4 h5) (by omega)

end Hermetica
