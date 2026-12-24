import Hermetica.Timelocks

/-!
# Property 15: reserve funds only go to approved contracts

`Moves` says how the reserves' sBTC can leave them: by payments that a holder of the protocol role makes to a holder of the protocol role.
`reserve_funds` proves it for every function of the nine contracts, whoever calls it. Together with property 14, no address is new among
them without a day's notice: `reserve_funds_over_time`.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The two contracts that hold the vault's assets. -/
def reserves : List Principal := [reserve, reserveFund]

/-- `R` pays `q` sats, `a` of them, and no other balance changes. -/
structure Payment (R q : Principal) (a : Nat) (s t : State) : Prop where
  enough : a ≤ spendable s R
  sats : ∀ p, spendable t p = if p = q then spendable s q + a else if p = R then spendable s R - a else spendable s p

/-- What happens to the reserves' sBTC from `s` to `t`, step by step: what doesn't lower it, and payments to one of the `approved`. -/
inductive Moves (approved : Principal → Prop) : State → State → Prop
  | others {s t : State} : (∀ R ∈ reserves, spendable s R ≤ spendable t R) → Moves approved s t
  | pays {s t : State} {R q : Principal} {a : Nat} : R ∈ reserves → approved q → Payment R q a s t → Moves approved s t
  | trans {s t u : State} : Moves approved s t → Moves approved t u → Moves approved s u

theorem Moves.mono {A B : Principal → Prop} (h : ∀ p, A p → B p) {s t : State} (m : Moves A s t) : Moves B s t := by
  induction m with
  | others k => exact .others k
  | pays hR hq k => exact .pays hR (h _ hq) k
  | trans _ _ a b => exact .trans a b

theorem Moves.refl {A : Principal → Prop} (s : State) : Moves A s s := .others fun _ _ => Nat.le_refl _

/-- As the source check follows it from call to call: the protocol role's holders stay the same, and the reserves pay only them. -/
def Kept (s t : State) : Prop := RolesTyped s.map → t.map hq = s.map hq ∧ Moves (Role.protocol.holds s) s t

theorem Kept.same {s t : State} (hm : t.map hq = s.map hq) (h : ∀ R ∈ reserves, spendable s R ≤ spendable t R) : Kept s t :=
  fun _ => ⟨hm, .others h⟩

theorem holds_congr {s t : State} (h : t.map hq = s.map hq) (p : Principal) : Role.protocol.holds t p ↔ Role.protocol.holds s p := by
  simp only [Role.holds, hasRole, h]

theorem Kept.trans {s t u : State} (a : Kept s t) (b : Kept t u) : Kept s u := fun h => by
  obtain ⟨m, k⟩ := a h
  obtain ⟨n, l⟩ := b (by simpa only [RolesTyped, m] using h)
  exact ⟨n.trans m, k.trans (l.mono fun p => (holds_congr m p).1)⟩

theorem Kept.tracks {cells : List Cell} (h : (cells.all fun c => match c with | .map p _ => p != hq | c => c != .ft sbtc "sbtc-token") = true) :
    Tracks cells Kept where
  only c := by
    rw [List.all_eq_true] at h
    refine .same ?_ fun R _ => ?_
    · funext n; exact c.map _ _ fun k => by simpa using h _ k
    · rw [spendable, spendable, c.ft _ _ fun k => by simpa using h _ k]; exact Nat.le_refl _
  trans := .trans

theorem Kept.refl (s : State) : Kept s s := .same rfl fun _ _ => Nat.le_refl _

/-- Someone else's sBTC moves. -/
theorem Kept.transfer {s t : State} {p q : Principal} {a : Nat} (hp : p ∉ reserves) (hm : t.map = s.map)
    (hf : t.ft = ((s.setFt sbtc "sbtc-token" p (s.ft sbtc "sbtc-token" p - a)).setFt sbtc "sbtc-token" q (s.ft sbtc "sbtc-token" q + a)).ft) : Kept s t := by
  refine .same (by rw [hm]) fun R hR => ?_
  have : p ≠ R := fun h => hp (h ▸ hR)
  simp only [spendable, hf, State.setFt]
  (repeat' split) <;> simp_all

theorem inside {P : State → Prop} {p : Principal} {f : String} (h : ∀ fd, hbtc.find p f = some fd → fd.kind ≠ .priv)
    {d : Nat} {args : List Value} {s : State}
    (run : ∀ u v, u ∉ reserves → v ∉ reserves → (callN hbtc (d + 1) true ⟨u, v, v⟩ p f args s).Leaves P) (inter : Bool) (ctx : Ctx)
    (ho : ctx.Outside reserves) (hi : inter = true ∨ ctx.self = p) : (callN hbtc (d + 1) inter ctx p f args s).Leaves P := by
  obtain ⟨u, v, x⟩ := ctx
  cases inter
  · obtain rfl : x = p := by simpa using hi
    have := run u v ho.1 ho.2.1
    rwa [callN_ext _ _ _ _ _ _ _ h] at this
  · have := run u x ho.1 ho.2.2
    rw [callN_ext _ _ _ _ _ _ _ h] at this ⊢; exact this

theorem sbtc_kept (d : Nat) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside reserves)
    (hi : inter = true ∨ ctx.self = sbtc) : (callN hbtc d inter ctx sbtc "transfer" args s).Leaves (Kept s) := by
  refine deeper 8 ?_
  refine inside (by decide +kernel) (fun u v hu hv => ?_) inter ctx ho hi
  refine callN_takes (Kept.refl s) fun fd hf hl ht => ?_
  simp only [clar_find, Option.some.injEq] at hf
  subst hf
  rcases args with _ | ⟨a, _ | ⟨p, _ | ⟨q, _ | ⟨m, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
  simp only [takes, Bool.and_eq_true, clar_typed] at ht
  obtain ⟨⟨a, rfl⟩, ⟨p, rfl⟩, ⟨q, rfl⟩, -⟩ := ht
  rw [callN_succ]
  simp only [clar_find]
  clar_run
  all_goals first
    | exact Kept.refl s
    | (subst p; first | exact .transfer hu rfl rfl | exact .transfer hv rfl rfl)

theorem withdraw_kept (d : Nat) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside reserves)
    (hi : inter = true ∨ ctx.self = SbtcWithdrawal.contract.id) :
    (callN hbtc d inter ctx SbtcWithdrawal.contract.id "initiate-withdrawal-request" args s).Leaves (Kept s) := by
  refine deeper 8 ?_
  refine inside (by decide +kernel) (fun u v hu hv => ?_) inter ctx ho hi
  refine callN_takes (Kept.refl s) fun fd hf hl ht => ?_
  simp only [clar_find, Option.some.injEq] at hf
  subst hf
  rcases args with _ | ⟨a, _ | ⟨p, _ | ⟨q, _ | ⟨m, _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
  simp only [takes, Bool.and_eq_true, clar_typed] at ht
  obtain ⟨⟨a, rfl⟩, ⟨_, _, rfl, ⟨b, rfl, -⟩, _, _, k, ⟨w, rfl, -⟩, k'⟩, ⟨e, rfl⟩, -⟩ := ht
  cases k; cases k'
  rw [callN_succ]
  simp only [clar_find]
  cases hn : s.var SbtcRegistry.contract.id "last-withdrawal-request-id" with
  | none => simp only [clar_find] at hn; clar_run [hn] <;> exact Kept.refl s
  | some n =>
    simp only [clar_find] at hn
    cases n <;> clar_run [hn] <;> first
      | exact Kept.refl s
      | (refine .same (by simp [State.setFt, State.setSupply, State.setVar, State.setMap, State.log, State.move, clar_find]) fun R hR => ?_
         have : R ≠ u := fun h => hu (h ▸ hR)
         simp [spendable, State.setFt, State.setSupply, State.setVar, State.setMap, State.log, State.move, clar_find, this])

/-- Without typed roles there is nothing to show. -/
theorem Kept.always {s : State} (h : ¬ RolesTyped s.map) (x : Out Value) : x.Leaves (Kept s) := by
  cases x <;> first | trivial | exact fun k => absurd k h

theorem auth_kept (d : Nat) (ctx : Ctx) (args : List Value) (s : State) :
    (callN hbtc d true ctx accounts "check-transfer-auth" args s).Leaves (ChangedOnly [] s) :=
  callN_changesOnly (cells := []) (by decide +kernel) ..

theorem token_kept (d : Nat) (ctx : Ctx) (args : List Value) (s : State) : (callN hbtc d true ctx token "transfer" args s).Leaves (Kept s) :=
  (callN_changesOnly (cells := [.ft token "hBTC"]) (by decide +kernel) ..).imp fun _ => (Kept.tracks (by decide +kernel)).only

theorem Kept.paid {s s' t : State} {R q : Principal} {a : Nat} (hR : R ∈ reserves) (c : ChangedOnly [] s s')
    (h2 : hasRole s.map 6 q = true) (hm : t.map = s'.map) (ha : a ≤ s'.ft sbtc "sbtc-token" R)
    (hf : ∀ p, t.ft sbtc "sbtc-token" p = if p = q then s'.ft sbtc "sbtc-token" q + a else if p = R then s'.ft sbtc "sbtc-token" R - a else s'.ft sbtc "sbtc-token" p) :
    Kept s t := by
  have e := c.ft sbtc "sbtc-token" (by simp)
  have m : t.map hq = s.map hq := by rw [hm]; funext n; exact c.map _ _ (by simp)
  rw [e] at ha hf
  exact fun _ => ⟨m, .pays hR h2 ⟨ha, hf⟩⟩

theorem sbtc_pays {s s1 : State} {R q : Principal} (hR : R ∈ reserves) (c : ChangedOnly [] s s1)
    (h2 : hasRole s.map 6 q = true) (d : Nat) (ctx : Ctx) (n : Nat) :
    (callN hbtc (d + 1) true ctx sbtc "transfer" [.uint n, .principal R, .principal q, .none] s1).Leaves (Kept s) := by
  have k := sbtc_transfer d ctx n R q none s1
  simp only [Option.elim] at k
  generalize hx : callN hbtc _ _ _ _ _ _ _ = x at k ⊢
  cases x with
  | ok v t =>
    rcases k with ⟨-, -, m⟩ | ⟨⟨-, rfl⟩, -⟩
    · exact .paid hR c h2 m.map m.enough fun p => by simpa using m.ft sbtc "sbtc-token" p
    · exact (Kept.tracks (cells := []) rfl).only c
  | ret => exact k.elim
  | abort => cases callN_abort (by decide +kernel) hx; exact (Kept.tracks (cells := []) rfl).only c
  | stuck => trivial

/-- The end of a reserve's `transfer`: the token's transfer `x`, in the reserve's name and within its limits. -/
theorem Kept.close {s s1 : State} {x : Out Value} {o : Principal} {as : List Allowance} {f : Value → State → Out Value} (h1 : Kept s s1)
    (hx : x.Leaves (Kept s)) (hf : ∀ v t, Kept s t → (f v t).Leaves (Kept s)) :
    (closeCall .pub s (closeAsContract o as s1 (x.bind f))).Leaves (Kept s) := by
  have moved : ∀ {t}, Kept s t → Kept s (t.addMoved s1) := fun k => k.trans (.same rfl fun _ _ => Nat.le_refl _)
  have key : (closeAsContract o as s1 (x.bind f)).Leaves (Kept s) := by
    have : (x.bind f).Leaves (Kept s) := by
      cases x with
      | ok v t => exact hf v t hx
      | ret => exact hx
      | abort => exact hx
      | stuck => trivial
    unfold closeAsContract
    generalize x.bind f = y at this ⊢
    cases y <;> simp only <;> (repeat' split) <;> first | trivial | exact h1 | exact moved this
  generalize closeAsContract o as s1 (x.bind f) = y at key ⊢
  cases y with
  | ok w t => cases w <;> first | trivial | exact key | exact Kept.refl s
  | ret w t => cases w <;> first | trivial | exact key | exact Kept.refl s
  | abort => exact Kept.refl s
  | stuck => trivial

theorem payment_kept (d : Nat) (R : Principal) (hR : R ∈ reserves) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside reserves)
    (hi : inter = true ∨ ctx.self = R) : (callN hbtc d inter ctx R "transfer" args s).Leaves (Kept s) := by
  by_cases hr : RolesTyped s.map
  case neg => exact Kept.always hr _
  have hR' := hR
  simp only [reserves, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  all_goals
    refine deeper 8 ?_
    refine inside (by decide +kernel) (fun u v hu hv => ?_) inter ctx ho hi
    refine callN_takes (Kept.refl s) fun fd hf hl ht => ?_
    simp only [clar_find, Option.some.injEq] at hf
    subst hf
    rcases args with _ | ⟨a, _ | ⟨n, _ | ⟨q, _ | ⟨m, _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
    simp only [takes, Bool.and_eq_true, clar_typed] at ht
    obtain ⟨ha, ⟨n, rfl⟩, ⟨q, rfl⟩, -⟩ := ht
    obtain ⟨p, rfl⟩ : ∃ p, a = .principal p := by
      cases a <;> first | exact ⟨_, rfl⟩ | (simp [Shape.holds] at ha; done) | (rename_i l; cases l <;> simp [Shape.holds, Shape.holdsFields] at ha)
    clear ha
    rw [callN_succ]
    have roles : ∀ d ctx p q, callN hbtc (d + 4) true ctx hq "check-is-protocol-two" [.principal p, .principal q] s
      = checked (hasRole s.map 6 p = true ∧ hasRole s.map 6 q = true) 101008 s := fun d ctx p q => check_protocol_two d true ctx p q s rfl hr
    simp only [clar_find] at roles
    simp only [clar_find]
    rcases tokens (f := "get-balance") (by decide +kernel) p with hp | rfl | rfl
    · have stuck : ∀ d inter ctx args, callN hbtc (d + 1) inter ctx p "get-balance" args s = .stuck (.illTyped "no such function") :=
        fun d inter ctx args => by rw [callN_succ, hp]
      clar_step [stuck]
      repeat' split
      all_goals clar_step [stuck]
      all_goals first
        | exact Kept.refl s
        | (split <;> clar_step [stuck] <;> first | exact Kept.refl s | (cases hbtc.fit _ _ _ <;> first | trivial | exact Kept.refl s))
    all_goals
      simp only [clar_find]
      clar_run [roles, checked] <;> try exact Kept.refl s
      rename_i hh
      generalize hx : callN hbtc _ _ _ _ "check-transfer-auth" _ _ = x
      have c := hx ▸ auth_kept ..
      have kept : ∀ t, ChangedOnly [] s t → Kept s t := fun t => (Kept.tracks (cells := []) rfl).only
      clear hx
      rcases x with ⟨w, t⟩ | ⟨w, t⟩ | ⟨w, t⟩ | w
      case ret => cases w <;> clar_step <;> first | trivial | exact Kept.refl s | exact kept _ c
      case abort => exact Kept.refl s
      case stuck => trivial
      cases w with
      | ok w => ?_
      | some => ?_
      | err => clar_step; exact Kept.refl s
      | none => clar_step
      | _ => clar_step
      all_goals
        clar_run
        all_goals try exact Kept.refl s
        have c1 : ∀ e, ChangedOnly [] s (t.log e) := fun e =>
          c.trans ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        have c2 : ∀ e, ChangedOnly [] s (t.log e).clearMoved := fun e =>
          (c1 e).trans ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        first
        | refine Kept.close (kept _ (c1 _)) ((token_kept ..).imp fun _ => (kept _ (c2 _)).trans) fun w t k => ?_
          cases w <;> first | trivial | exact k
        | refine Kept.close (kept _ (c1 _)) (Out.Leaves.bind (P := Kept s) (sbtc_pays hR' (c2 _) hh.2 (d + 6) _ n) (fun w t _ k => ?_) fun _ => id)
            fun w t k => ?_
          · split <;> exact k
          · cases w <;> first | trivial | exact k

/-- The row's cells, less sBTC, which only the four functions with a proof above may move. Nothing else may enter the reserves. -/
def Row.reserveLimits (r : Row) (f : String) : Limits where
  cells := r.cells.filter (· != .ft sbtc "sbtc-token")
  trusted := [(sbtc, "transfer"), (SbtcWithdrawal.contract.id, "initiate-withdrawal-request"), (reserve, "transfer"), (reserveFund, "transfer")]
  avoid := reserves
  closedWorld := tokenFromCaller.contains (r.contract, f)

theorem reserves_checked : (table.all fun r => r.cells.all (· != .ft sbtc "sbtc-token") ||
    r.cells.all (fun c => match c with | .map p _ => p != hq | _ => true) &&
      r.fns.all fun f => staysWithin hbtc r.contract f (r.reserveLimits f)) = true := by
  decide +kernel

/-- **Property 15.** Whatever anyone but the two reserves calls, with whatever arguments: the reserves' sBTC only leaves them in payments to
holders of the protocol role. That only a holder can order one is property 8: `access` covers the reserves' `transfer`. -/
theorem reserve_funds {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (hs : sender ∉ reserves)
    (hc : caller ∉ reserves) (args : List Value) (s : State) (h : Typed s) :
    Moves (Role.protocol.holds s) s ((contractCall hbtc d sender caller r.contract f args s).result s).2 := by
  refine Out.Leaves.result (P := Moves (Role.protocol.holds s) s) ?_ (.refl s)
  have := List.all_eq_true.1 reserves_checked r hr
  rw [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with k | ⟨m, k⟩
  · refine (access hr hf d sender caller args s h).1.imp fun t c => .others fun R _ => ?_
    rw [spendable, spendable, c.ft _ _ fun hc => by simpa using List.all_eq_true.1 k _ hc]
    exact Nat.le_refl _
  · refine (callN_staysWithin (List.all_eq_true.1 k f hf) (Kept.tracks ?_) ?_ d _ ⟨hs, hc, hc⟩ args s).imp fun t k => (k h.roles).2
    · rw [List.all_eq_true] at m ⊢
      intro c hc
      obtain ⟨hc, hn⟩ := List.mem_filter.1 hc
      have := m c hc
      cases c <;> first | exact this | exact hn
    · intro p g hg d inter ctx args s ho hi
      simp only [Row.reserveLimits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sbtc_kept d inter ctx args s ho hi
      · exact withdraw_kept d inter ctx args s ho hi
      · exact payment_kept d _ (.head _) inter ctx args s ho hi
      · exact payment_kept d _ (.tail _ (.head _)) inter ctx args s ho hi

/-- Nobody calls in the reserves' name, which their own code never does, and outside these contracts nothing lowers their sBTC. -/
def reserveRules : Rules where
  calls := fun _ sender caller _ => sender ∉ reserves ∧ caller ∉ reserves
  outside := fun s t => ∀ R ∈ reserves, spendable s R ≤ spendable t R

theorem role_value (s : State) (h : Typed s) (p : Principal) : Role.protocol.holds s p ↔ value s (.role 6 p) = some active := by
  rcases h.roles (roleKey 6 p) with k | ⟨b, k⟩ <;> simp [Role.holds, hasRole, value, k, active]

/-- **Properties 14 and 15 together.** In any 24 hours, the reserves' sBTC only goes to addresses that held the protocol role at the start, or
for which the owner had requested it by then. So a new destination is on chain a day before anything can go there. -/
theorem reserve_funds_over_time {s t : State} (h : Typed s) (day : 86400 ≤ notice s) (run : Timeline reserveRules s t)
    (ht : t.time < s.time + 86400) : Moves (fun p => Role.protocol.holds s p ∨ pending s (.role 6 p) ≠ none) s t := by
  induction run with
  | start => exact .refl s
  | elsewhere _ e k _ ih => exact (ih (Nat.lt_of_le_of_lt e.time ht)).trans (.others k)
  | @call u _ d sender caller r f args before hr hf k e _ ih =>
    subst e
    have now : u.time < s.time + 86400 := by rwa [Timeline.time hr hf _ _ _ _ _ (before.typed h)] at ht
    refine (ih now).trans ((reserve_funds hr hf _ _ _ k.1 k.2 _ _ (before.typed h)).mono fun p hp => ?_)
    by_cases w : pending s (.role 6 p) = none
    · left
      rwa [role_value s h, ← a_days_notice h day _ w before now, ← role_value u (before.typed h)]
    · exact .inr w

/-- From deployment on, a day's notice needs no assumption. -/
theorem reserve_funds_from_deployment {R : Rules} {s t : State} (since : Timeline R deployed s) (run : Timeline reserveRules s t)
    (ht : t.time < s.time + 86400) : Moves (fun p => Role.protocol.holds s p ∨ pending s (.role 6 p) ≠ none) s t :=
  reserve_funds_over_time (since.typed deployed_typed) (always_a_day deployed_typed deployed_day since) run ht

check_axioms reserve_funds_from_deployment
check_axioms reserve_funds
check_axioms reserve_funds_over_time

end Hermetica
