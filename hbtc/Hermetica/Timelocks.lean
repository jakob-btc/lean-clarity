import Hermetica.Timeline
import Hermetica.Always

/-!
# Property 14: time locks hold
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

/-- The numbers of the accounting contract that have a time lock, and how a request names each. -/
def timedNumbers : List (String × Nat) := [("max-reward", 1), ("max-deviation", 2), ("max-slippage", 3), ("min-redeem", 4), ("cooldown", 5),
  ("express-cooldown", 6), ("express-limit", 7), ("express-window", 8), ("update-window", 9), ("mgmt-fee", 10), ("perf-fee", 11),
  ("exit-fee", 12), ("express-fee", 13)]

/-- What can only change after the waiting time. -/
inductive Timed where
  | owner
  | timelock
  | role (type : Nat) (p : Principal)
  | number (name : String) (type : Nat) (h : (name, type) ∈ timedNumbers)
  | asset (p : Principal)
  | external (p : Principal)

/-- An asset without its slippage limit, which the owner can change at any time. -/
def withoutSlippage : Option Value → Option Value
  | some (.tuple [a, b, (_, .uint _), c, d]) => some (.tuple [a, b, c, d])
  | v => v

def numberKey (type : Nat) : Value := .tuple [("address", .none), ("type", .buff [type])]
def listKey (type : Nat) (p : Principal) : Value := .tuple [("address", .some (.principal p)), ("type", .buff [type])]
def active : Value := .tuple [("active", .bool true)]

def value (s : State) : Timed → Option Value
  | .owner => s.var hq "owner"
  | .timelock => s.var hq "timelock"
  | .role r p => s.map hq "roles" (roleKey r p)
  | .number n _ _ => s.var accounts n
  | .asset p => withoutSlippage (s.map accounts "assets" (assetKey p))
  | .external p => s.map accounts "externals" (assetKey p)

/-- The change that is waiting, if any: from when it can be confirmed, and the new value. A request to add an asset without its details, which
can never be confirmed, counts as one to remove it. -/
def pending (s : State) : Timed → Option (Nat × Option Value)
  | .owner => match s.var hq "next-owner" with
    | some (.tuple [(_, q), (_, .uint ts)]) => if s.var hq "owner" = some q then none else some (ts, some q)
    | _ => none
  | .timelock => match s.var hq "next-timelock" with
    | some (.tuple [(_, n), (_, .uint ts)]) => if s.var hq "timelock" = some n then none else some (ts, some n)
    | _ => none
  | .role r p => match s.map hq "update-requests" (roleKey r p) with
    | some (.tuple [(_, .bool add), (_, .uint ts)]) => some (ts, if add then some active else none)
    | _ => none
  | .number _ r _ => match s.map accounts "update-requests" (numberKey r) with
    | some (.tuple [_, _, (_, .uint ts), (_, .some v)]) => some (ts, some v)
    | _ => none
  | .asset p => match s.map accounts "update-requests" (listKey 0xA0 p) with
    | some (.tuple [(_, .some (.tuple [st, (_, .uint _), feed, base])), (_, .bool true), (_, .uint ts), _]) =>
      some (ts, some (.tuple [("active", .bool true), st, feed, base]))
    | some (.tuple [_, _, (_, .uint ts), _]) => some (ts, none)
    | _ => none
  | .external p => match s.map accounts "update-requests" (listKey 0xA1 p) with
    | some (.tuple [_, (_, .bool add), (_, .uint ts), _]) => some (ts, if add then some active else none)
    | _ => none

/-- The waiting time, in seconds. -/
def timelock (s : State) : Nat := match s.var hq "timelock" with
  | some (.uint n) => n
  | _ => 0

theorem Typed.owner {s : State} (h : Typed s) : ∃ o, s.var hq "owner" = some (.principal o) := by
  obtain ⟨v, hv, ht⟩ := World.Typed.var h hq "owner" rfl
  simp only [clar_typed] at ht
  obtain ⟨o, rfl⟩ := ht
  exact ⟨o, hv⟩
theorem Typed.timelock {s : State} (h : Typed s) : s.var hq "timelock" = some (.uint (timelock s)) := by
  obtain ⟨l, h2⟩ := h.uint (c := hq) (n := "timelock") (by decide +kernel)
  simp [Hermetica.timelock, h2]

/-- A request to the accounting contract, as it is stored. -/
def entry (config : Value) (add : Bool) (ts : Nat) (v : Value) : Value :=
  .tuple [("asset-config", config), ("is-add", .bool add), ("ts", .uint ts), ("value", v)]

theorem Typed.request {s : State} (h : Typed s) (k : Value) : s.map accounts "update-requests" k = none ∨ ∃ config add ts v,
    s.map accounts "update-requests" k = some (entry config add ts v) ∧ (config = .none ∨ ∃ st slip feed base, config =
      .some (.tuple [("is-stablecoin", .bool st), ("max-slippage", .uint slip), ("price-feed-id", .buff feed), ("token-base", .uint base)])) ∧
      (v = .none ∨ ∃ n, v = .some (.uint n)) := by
  refine ((World.Typed.toFits h).map accounts "update-requests" rfl k).imp_right fun ⟨w, h1, ht⟩ => ?_
  simp only [clar_typed] at ht
  obtain ⟨c, _, rfl, hc, _, _, h2, ⟨add, rfl⟩, _, _, h3, ⟨ts, rfl⟩, _, _, h4, hv, h5⟩ := ht
  cases h2; cases h3; cases h4; cases h5
  refine ⟨_, _, _, _, h1, ?_, ?_⟩
  · refine hc.imp_right fun ⟨_, e, _, _, e1, ⟨st, e2⟩, _, _, e3, ⟨sl, e4⟩, _, _, e5, ⟨fd, e6, _⟩, _, _, e7, ⟨b, e8⟩, e9⟩ => ?_
    subst_vars; cases e3; cases e5; cases e7; cases e9; exact ⟨_, _, _, _, rfl⟩
  · exact hv.imp_right fun ⟨_, e, n, e'⟩ => ⟨n, by rw [e, e']⟩

/-- How long before a change it can be known: the waiting time, or a shorter one that is already requested. -/
def notice (s : State) : Nat := match pending s .timelock with
  | some (_, some (.uint n)) => min (timelock s) n
  | _ => timelock s

/-! ## The shared private functions -/

/-- Two states' maps are the same, entry by entry: deleting an entry that isn't there changes nothing. -/
local macro "same_map" : tactic => `(tactic| first
  | rfl
  | (funext c n k; simp only [State.setMap, State.log]; (repeat' split) <;> simp_all))

/-- What is left once a private function has run. -/
local macro "ends" : tactic => `(tactic| first
  | exact .inr ⟨_, rfl⟩
  | exact ⟨_, rfl⟩
  | exact .inl ⟨_, rfl, by first | trivial | simp_all, rfl, rfl, by same_map⟩)

theorem hq_request (d : Nat) (u v p : Principal) (r : Nat) (add : Bool) (s : State) (h : Typed s) (hr : 1 ≤ r ∧ r ≤ 6) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "request-update" [.buff [r], .principal p, .bool add] s).Sat fun w t =>
      (∃ b, w = .ok b ∧ s.var hq "owner" = some (.principal v) ∧ t.var = s.var ∧ t.time = s.time ∧
        t.map = (s.setMap hq "update-requests" (roleKey r p) (some (.tuple [("is-add", .bool add), ("ts", .uint (s.time + timelock s))]))).map) ∨
      ∃ e, w = .err e := by
  have h1 := h.roles (roleKey r p)
  have h2 := h.timelock
  obtain ⟨o, h3⟩ := h.owner
  simp only [clar_find, roleKey] at *
  obtain ⟨r1, r2⟩ := hr
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h1 with h1 | ⟨b, h1⟩ <;> clar_run [h1, h2, h3] <;> ends

theorem hq_cancel (d : Nat) (u v p : Principal) (r : Nat) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "cancel-update" [.buff [r], .principal p] s).Sat fun w t =>
      (∃ b, w = .ok b ∧ t.var = s.var ∧ t.time = s.time ∧ t.map = (s.setMap hq "update-requests" (roleKey r p) none).map) ∨
      ∃ e, w = .err e := by
  obtain ⟨o, h3⟩ := h.owner
  simp only [clar_find, roleKey] at *
  clar_run [h3] <;> first | exact .inr ⟨_, rfl⟩ | exact .inl ⟨_, rfl, rfl, rfl, by first | rfl | same_map⟩

theorem hq_confirm (d : Nat) (u v p : Principal) (r : Nat) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "confirm-update" [.buff [r], .principal p] s).Sat fun w t =>
      (∃ b, w = .ok b ∧ (∃ add ts, s.map hq "update-requests" (roleKey r p) = some (.tuple [("is-add", .bool add), ("ts", .uint ts)]) ∧ ts ≤ s.time ∧
        t.var = s.var ∧ t.time = s.time ∧ t.map = ((s.setMap hq "roles" (roleKey r p) (if add then some active else none)).setMap hq "update-requests" (roleKey r p) none).map)) ∨
      ∃ e, w = .err e := by
  have h1 := (World.Typed.toFits h).map hq "update-requests" rfl (roleKey r p)
  simp only [clar_find, roleKey, active] at *
  rcases h1 with h1 | ⟨w, h1, ht⟩
  · clar_run [h1]; ends
  simp only [clar_typed] at ht
  obtain ⟨_, _, rfl, ⟨add, rfl⟩, _, _, h2, ⟨ts, rfl⟩, h3⟩ := ht
  cases h2; cases h3
  cases add <;> clar_run [h1]
  all_goals first
    | exact .inr ⟨_, rfl⟩
    | exact .inl ⟨_, rfl, _, _, by assumption, by assumption, rfl, rfl, by same_map⟩

theorem request (d : Nat) (u w : Principal) (r : Nat) (add : Bool) (s : State) (h : Typed s) (a v c : Value) :
    (callN hbtc (d + 4) false ⟨u, w, accounts⟩ accounts "request-update" [.buff [r], a, v, .bool add, c] s).Sat fun x t =>
      (∃ b, x = .ok b ∧ s.var hq "owner" = some (.principal w) ∧ t.var = s.var ∧ t.time = s.time ∧
        t.map = (s.setMap accounts "update-requests" (.tuple [("address", a), ("type", .buff [r])]) (some (entry c add (s.time + timelock s) v))).map) ∨
      ∃ e, x = .err e := by
  have h2 := h.timelock
  obtain ⟨o, h3⟩ := h.owner
  simp only [clar_find, entry] at *
  clar_run [h2, h3] <;> ends

theorem cancel (d : Nat) (u w : Principal) (r : Nat) (s : State) (h : Typed s) (a : Value) :
    (callN hbtc (d + 4) false ⟨u, w, accounts⟩ accounts "cancel-update" [.buff [r], a] s).Sat fun x t =>
      (∃ b, x = .ok b ∧ t.var = s.var ∧ t.time = s.time ∧
        t.map = (s.setMap accounts "update-requests" (.tuple [("address", a), ("type", .buff [r])]) none).map) ∨ ∃ e, x = .err e := by
  obtain ⟨o, h3⟩ := h.owner
  simp only [clar_find] at *
  clar_run [h3] <;> first | exact .inr ⟨_, rfl⟩ | exact .inl ⟨_, rfl, rfl, rfl, by first | rfl | same_map⟩

theorem confirm_number (d : Nat) (u w : Principal) (n : String) (r : Nat) (hr : (n, r) ∈ timedNumbers) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, w, accounts⟩ accounts "confirm-update" [.buff [r], .none] s).Sat fun x t =>
      (∃ b, x = .ok b ∧ (∃ c add ts v, s.map accounts "update-requests" (numberKey r) = some (entry c add ts (.some v)) ∧ ts ≤ s.time ∧
        t.var = (s.setVar accounts n v).var ∧ t.time = s.time ∧ t.map = (s.setMap accounts "update-requests" (numberKey r) none).map)) ∨
      ∃ e, x = .err e := by
  have h1 := h.request (numberKey r)
  simp only [clar_find, numberKey, entry] at *
  rcases h1 with h1 | ⟨c, add, ts, v, h1, -, rfl | ⟨x, rfl⟩⟩
  · clar_run [h1]; ends
  · clar_run [h1] <;> ends
  · simp only [timedNumbers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clar_run [h1, List.cons.injEq, Nat.reduceEqDiff, and_true] <;> first
        | ends
        | exact .inl ⟨_, rfl, _, _, _, _, by assumption, by assumption, rfl, rfl, by same_map⟩

theorem confirm_asset (d : Nat) (u w p : Principal) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, w, accounts⟩ accounts "confirm-update" [.buff [0xA0], .some (.principal p)] s).Sat fun x t =>
      (∃ b, x = .ok b ∧ (∃ v, (∃ ts, pending s (.asset p) = some (ts, withoutSlippage v) ∧ ts ≤ s.time) ∧
        t.var = s.var ∧ t.time = s.time ∧
        t.map = ((s.setMap accounts "assets" (assetKey p) v).setMap accounts "update-requests" (listKey 0xA0 p) none).map)) ∨
      ∃ e, x = .err e := by
  have h1 := h.request (listKey 0xA0 p)
  simp only [clar_find, listKey, entry, assetKey] at *
  rcases h1 with h1 | ⟨c, add, ts, v, h1, rfl | ⟨st, sl, fd, b, rfl⟩, rfl | ⟨n, rfl⟩⟩
  · clar_run [h1]; ends
  all_goals
    cases add <;> clar_run [h1, List.cons.injEq, Nat.reduceEqDiff, and_true]
    all_goals first
      | exact .inr ⟨_, rfl⟩
      | exact ⟨_, rfl⟩
      | (refine .inl ⟨_, rfl, none, ⟨ts, ?_, by assumption⟩, rfl, rfl, by same_map⟩
         simp only [pending, listKey, clar_find, h1]; rfl)
      | (refine .inl ⟨_, rfl, some (.tuple [("active", .bool true), ("is-stablecoin", .bool st), ("max-slippage", .uint sl), ("price-feed-id", .buff fd),
          ("token-base", .uint b)]), ⟨ts, ?_, by assumption⟩, rfl, rfl, rfl⟩
         simp only [pending, listKey, clar_find, h1]; rfl)
      
theorem confirm_external (d : Nat) (u w p : Principal) (s : State) (h : Typed s) :
    (callN hbtc (d + 4) false ⟨u, w, accounts⟩ accounts "confirm-update" [.buff [0xA1], .some (.principal p)] s).Sat fun x t =>
      (∃ b, x = .ok b ∧ (∃ v, (∃ ts, pending s (.external p) = some (ts, v) ∧ ts ≤ s.time) ∧
        t.var = s.var ∧ t.time = s.time ∧
        t.map = ((s.setMap accounts "externals" (assetKey p) v).setMap accounts "update-requests" (listKey 0xA1 p) none).map)) ∨
      ∃ e, x = .err e := by
  have h1 := h.request (listKey 0xA1 p)
  simp only [clar_find, listKey, entry, assetKey] at *
  rcases h1 with h1 | ⟨c, add, ts, v, h1, -, rfl | ⟨n, rfl⟩⟩
  · clar_run [h1]; ends
  all_goals
    cases add <;> clar_run [h1, List.cons.injEq, Nat.reduceEqDiff, and_true]
    all_goals first
      | exact .inr ⟨_, rfl⟩
      | exact ⟨_, rfl⟩
      | (refine .inl ⟨_, rfl, none, ⟨ts, ?_, by assumption⟩, rfl, rfl, by same_map⟩
         simp only [pending, listKey, clar_find, h1]; rfl)
      | (refine .inl ⟨_, rfl, some (active), ⟨ts, ?_, by assumption⟩, rfl, rfl, rfl⟩
         simp only [pending, listKey, clar_find, h1]; rfl)

/-! ## One call -/

/-- The two fees for leaving are at most 2%, and so are those requested. Property 17 needs this. The contract's own limits are 1% and 2%. -/
def FeesCapped (s : State) : Prop := ∀ x ∈ [("exit-fee", 12), ("express-fee", 13)],
  (∀ v, s.var accounts x.1 = some (.uint v) → v ≤ 200) ∧
    ∀ c add ts v, s.map accounts "update-requests" (numberKey x.2) = some (entry c add ts (.some (.uint v))) → v ≤ 200

/-- What a call by `who` can do to everything with a time lock. -/
structure TimedStep (s : State) (who : Principal) (t : State) : Prop where
  /-- A value changes only to the one that was requested, once its time has come. -/
  value : ∀ x, value t x = value s x ∨ ∃ ts, pending s x = some (ts, value t x) ∧ ts ≤ s.time
  /-- A request can be dropped. A new one comes from the owner, and has to wait. -/
  pending : ∀ x, pending t x = pending s x ∨ pending t x = none ∨
    ∃ v, pending t x = some (s.time + timelock s, v) ∧ s.var hq "owner" = some (.principal who)
  time : t.time = s.time
  /-- The notice never becomes shorter than a day. -/
  day : 86400 ≤ notice s → 86400 ≤ notice t
  /-- The fees for leaving stay within 2%. -/
  fees : FeesCapped s → FeesCapped t

/-- The storage that this is about. -/
def timedCells : List Cell := [.var hq "owner", .var hq "next-owner", .var hq "timelock", .var hq "next-timelock", .map hq "roles",
  .map hq "update-requests", .map accounts "assets", .map accounts "externals", .map accounts "update-requests"] ++
  timedNumbers.map fun x => .var accounts x.1

theorem notice_eq {s : State} {l n ts : Nat} (h1 : s.var hq "timelock" = some (.uint l))
    (h2 : s.var hq "next-timelock" = some (.tuple [("duration", .uint n), ("ts", .uint ts)])) : notice s = min l n := by
  by_cases h : l = n <;> simp [notice, timelock, pending, h1, h2, h]

theorem notice_congr {s t : State} (h1 : t.var hq "timelock" = s.var hq "timelock") (h2 : t.var hq "next-timelock" = s.var hq "next-timelock") :
    86400 ≤ notice s → 86400 ≤ notice t := by
  have : notice t = notice s := by simp only [notice, timelock, pending, h1, h2]
  rw [this]; exact id

theorem fees_congr {s t : State} (h1 : t.var accounts "exit-fee" = s.var accounts "exit-fee")
    (h2 : t.var accounts "express-fee" = s.var accounts "express-fee")
    (h3 : ∀ r ∈ [12, 13], t.map accounts "update-requests" (numberKey r) = s.map accounts "update-requests" (numberKey r)) :
    FeesCapped s → FeesCapped t := by
  simp only [FeesCapped, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h1, h2] at h3 ⊢
  rw [h3.1, h3.2]; exact id

theorem step_same {s t : State} {who : Principal} {cells : List Cell} (h : ∀ c ∈ timedCells, c ∉ cells) (k : ChangedOnly cells s t) :
    TimedStep s who t := by
  have key : ∀ x, value t x = value s x ∧ pending t x = pending s x := by
    have hn : ∀ x ∈ timedNumbers, .var accounts x.1 ∉ cells := fun x hx =>
      h _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))
    simp only [timedCells, List.mem_append, or_imp, forall_and, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := h
    intro x
    cases x <;> simp only [value, pending, k.var _ _ h1, k.var _ _ h2, k.var _ _ h3, k.var _ _ h4, k.map _ _ h5,
      k.map _ _ h6, k.map _ _ h7, k.map _ _ h8, k.map _ _ h9, and_self]
    exact ⟨k.var _ _ (hn _ ‹_›), trivial⟩
  exact ⟨fun x => .inl (key x).1, fun x => .inl (key x).2, k.block.1, notice_congr (k.var _ _ (h _ (by simp [timedCells]))) (k.var _ _ (h _ (by simp [timedCells]))),
    fees_congr (k.var _ _ (h _ (by decide))) (k.var _ _ (h _ (by decide))) fun _ _ => by rw [k.map _ _ (h _ (by decide))]⟩

theorem step_refl (s : State) (who : Principal) : TimedStep s who s := ⟨fun _ => .inl rfl, fun _ => .inl rfl, rfl, id, id⟩

section
variable {s t : State} {who : Principal}

/-- Entry `k` of the governance contract's requests is dropped or added. -/
theorem step_role (r : Nat) (p : Principal) (e : Option Value) (hv : t.var = s.var) (ht : t.time = s.time)
    (hm : t.map = (s.setMap hq "update-requests" (roleKey r p) e).map)
    (he : e = none ∨ s.var hq "owner" = some (.principal who) ∧ ∃ add, e = some (.tuple [("is-add", .bool add), ("ts", .uint (s.time + timelock s))])) :
    TimedStep s who t := by
  refine ⟨fun x => .inl ?_, fun x => ?_, ht, notice_congr (by rw [hv]) (by rw [hv]),
    fees_congr (by rw [hv]) (by rw [hv]) fun r hr => by simp [hm, State.setMap, clar_find]⟩
  · cases x <;> simp [value, hv, hm, State.setMap, clar_find]
  · cases x with
    | role r' p' =>
      by_cases k : roleKey r' p' = roleKey r p
      · rcases he with rfl | ⟨ho, add, rfl⟩
        · exact .inr (.inl (by simp [pending, hm, State.setMap, k]))
        · exact .inr (.inr ⟨_, by simp [pending, hm, State.setMap, k]; rfl, ho⟩)
      · exact .inl (by simp [pending, hm, State.setMap, k])
    | _ => exact .inl (by simp [pending, hv, hm, State.setMap, clar_find])

theorem step_role_confirm (r : Nat) (p : Principal) (add : Bool) (ts : Nat)
    (hr : s.map hq "update-requests" (roleKey r p) = some (.tuple [("is-add", .bool add), ("ts", .uint ts)])) (hts : ts ≤ s.time)
    (hv : t.var = s.var) (ht : t.time = s.time) (hm : t.map = ((s.setMap hq "roles" (roleKey r p) (if add then some active else none)).setMap
      hq "update-requests" (roleKey r p) none).map) : TimedStep s who t := by
  refine ⟨fun x => ?_, fun x => ?_, ht, notice_congr (by rw [hv]) (by rw [hv]),
    fees_congr (by rw [hv]) (by rw [hv]) fun r hr => by simp [hm, State.setMap, clar_find]⟩
  · cases x with
    | role r' p' =>
      by_cases k : roleKey r' p' = roleKey r p
      · exact .inr ⟨ts, by simp [pending, value, hm, State.setMap, k, hr], hts⟩
      · exact .inl (by simp [value, hm, State.setMap, k])
    | _ => exact .inl (by simp [value, hv, hm, State.setMap, clar_find])
  · cases x with
    | role r' p' =>
      by_cases k : roleKey r' p' = roleKey r p
      · exact .inr (.inl (by simp [pending, hm, State.setMap, k]))
      · exact .inl (by simp [pending, hm, State.setMap, k])
    | _ => exact .inl (by simp [pending, hv, hm, State.setMap, clar_find])

/-- Entry `k` of the accounting contract's requests is dropped or added. -/
theorem step_setting (k : Value) (e : Option Value) (hv : t.var = s.var) (ht : t.time = s.time)
    (hm : t.map = (s.setMap accounts "update-requests" k e).map)
    (he : e = none ∨ s.var hq "owner" = some (.principal who) ∧ ∃ c add v, e = some (entry c add (s.time + timelock s) v))
    (hf : ∀ r ∈ [12, 13], numberKey r = k → ∀ c add ts v, e = some (entry c add ts (.some (.uint v))) → v ≤ 200) : TimedStep s who t := by
  refine ⟨fun x => .inl ?_, fun x => ?_, ht, notice_congr (by rw [hv]) (by rw [hv]), fun f x hx => ⟨by rw [hv]; exact (f x hx).1, fun c add ts v => ?_⟩⟩
  rotate_left 2
  · by_cases k' : numberKey x.2 = k
    · rw [hm]; simp only [State.setMap, k', and_self, ite_true]
      refine hf x.2 ?_ k' c add ts v
      exact (show ∀ x ∈ [("exit-fee", 12), ("express-fee", 13)], x.2 ∈ [12, 13] by decide) x hx
    · rw [hm]; simp only [State.setMap, k', and_false, ite_false]
      exact (f x hx).2 c add ts v
  · cases x <;> simp [value, hv, hm, State.setMap, clar_find]
  · cases x with
    | number n r _ =>
      by_cases k' : numberKey r = k
      · rcases he with rfl | ⟨ho, c, add, v, rfl⟩
        · exact .inr (.inl (by simp [pending, hm, State.setMap, k']))
        · cases v <;> simp [pending, hm, State.setMap, k', entry, ho]
      · exact .inl (by simp [pending, hm, State.setMap, k'])
    | asset p =>
      by_cases k' : listKey 0xA0 p = k
      · rcases he with rfl | ⟨ho, c, add, v, rfl⟩
        · exact .inr (.inl (by simp [pending, hm, State.setMap, k']))
        · refine .inr ?_
          simp only [pending, hm, State.setMap, k', entry, ho, and_self, ite_true]
          split <;> simp_all
      · exact .inl (by simp [pending, hm, State.setMap, k'])
    | external p =>
      by_cases k' : listKey 0xA1 p = k
      · rcases he with rfl | ⟨ho, c, add, v, rfl⟩
        · exact .inr (.inl (by simp [pending, hm, State.setMap, k']))
        · exact .inr (.inr ⟨_, by simp [pending, hm, State.setMap, k', entry]; rfl, ho⟩)
      · exact .inl (by simp [pending, hm, State.setMap, k'])
    | _ => exact .inl (by simp [pending, hv, hm, State.setMap, clar_find])

theorem timed_names : ∀ x ∈ timedNumbers, ∀ y ∈ timedNumbers, x.1 = y.1 ↔ x.2 = y.2 := by decide

theorem step_number_confirm {n : String} {r : Nat} (hn : (n, r) ∈ timedNumbers) {c : Value} {add : Bool} {ts : Nat} {v : Value}
    (hr : s.map accounts "update-requests" (numberKey r) = some (entry c add ts (.some v))) (hts : ts ≤ s.time)
    (hv : t.var = (s.setVar accounts n v).var) (ht : t.time = s.time)
    (hm : t.map = (s.setMap accounts "update-requests" (numberKey r) none).map) : TimedStep s who t := by
  refine ⟨fun x => ?_, fun x => ?_, ht, notice_congr (by simp [hv, State.setVar, clar_find]) (by simp [hv, State.setVar, clar_find]), fun f x hx => ?_⟩
  rotate_left 2
  · obtain ⟨f1, f2⟩ := f x hx
    have hx' : x ∈ timedNumbers := (show ∀ x ∈ [("exit-fee", 12), ("express-fee", 13)], x ∈ timedNumbers by decide) x hx
    by_cases k : x.2 = r
    · have e : x.1 = n := (timed_names _ hx' _ hn).2 k
      refine ⟨fun w hw => f2 c add ts w ?_, fun c add ts w hw => ?_⟩
      · rw [k, hr]
        simp only [hv, State.setVar, e, and_self, ite_true, Option.some.injEq] at hw
        rw [hw]
      · simp [hm, State.setMap, k] at hw
    · have e : x.1 ≠ n := fun e => k ((timed_names _ hx' _ hn).1 e)
      refine ⟨fun w hw => f1 w ?_, fun c add ts w hw => f2 c add ts w ?_⟩
      · simpa [hv, State.setVar, e] using hw
      · simpa [hm, State.setMap, numberKey, k] using hw
  · cases x with
    | number n' r' hn' =>
      by_cases k : r' = r
      · obtain rfl : n' = n := (timed_names _ hn' _ hn).2 k
        subst k
        exact .inr ⟨ts, by simp [pending, value, hv, State.setVar, hr, entry], hts⟩
      · have k' : n' ≠ n := fun e => k ((timed_names _ hn' _ hn).1 e)
        exact .inl (by simp [value, hv, State.setVar, k'])
    | _ => exact .inl (by simp [value, hv, hm, State.setVar, State.setMap, clar_find])
  · cases x with
    | number n' r' hn' =>
      by_cases k : r' = r
      · subst k; exact .inr (.inl (by simp [pending, hm, State.setMap]))
      · exact .inl (by simp [pending, hm, State.setMap, numberKey, k])
    | _ => exact .inl (by simp [pending, hv, hm, State.setVar, State.setMap, clar_find, listKey, numberKey])

theorem step_asset_confirm {p : Principal} {v : Option Value} {ts : Nat} (hr : pending s (.asset p) = some (ts, withoutSlippage v))
    (hts : ts ≤ s.time) (hv : t.var = s.var) (ht : t.time = s.time)
    (hm : t.map = ((s.setMap accounts "assets" (assetKey p) v).setMap accounts "update-requests" (listKey 0xA0 p) none).map) :
    TimedStep s who t := by
  refine ⟨fun x => ?_, fun x => ?_, ht, notice_congr (by rw [hv]) (by rw [hv]),
    fees_congr (by rw [hv]) (by rw [hv]) fun r hr => by simp [hm, State.setMap, clar_find, listKey, numberKey]⟩
  · cases x with
    | asset p' =>
      by_cases k : p' = p
      · subst k
        refine .inr ⟨ts, ?_, hts⟩
        rw [hr]; simp [value, hm, State.setMap]
      · exact .inl (by simp [value, hm, State.setMap, assetKey, k])
    | _ => exact .inl (by simp [value, hv, hm, State.setMap, clar_find])
  · cases x with
    | asset p' =>
      by_cases k : p' = p
      · subst k; exact .inr (.inl (by simp [pending, hm, State.setMap]))
      · exact .inl (by simp [pending, hm, State.setMap, listKey, k])
    | _ => exact .inl (by simp [pending, hv, hm, State.setMap, clar_find, listKey, numberKey])

theorem step_external_confirm {p : Principal} {v : Option Value} {ts : Nat} (hr : pending s (.external p) = some (ts, v))
    (hts : ts ≤ s.time) (hv : t.var = s.var) (ht : t.time = s.time)
    (hm : t.map = ((s.setMap accounts "externals" (assetKey p) v).setMap accounts "update-requests" (listKey 0xA1 p) none).map) :
    TimedStep s who t := by
  refine ⟨fun x => ?_, fun x => ?_, ht, notice_congr (by rw [hv]) (by rw [hv]),
    fees_congr (by rw [hv]) (by rw [hv]) fun r hr => by simp [hm, State.setMap, clar_find, listKey, numberKey]⟩
  · cases x with
    | external p' =>
      by_cases k : p' = p
      · subst k
        refine .inr ⟨ts, ?_, hts⟩
        rw [hr]; simp [value, hm, State.setMap]
      · exact .inl (by simp [value, hm, State.setMap, assetKey, k])
    | _ => exact .inl (by simp [value, hv, hm, State.setMap, clar_find])
  · cases x with
    | external p' =>
      by_cases k : p' = p
      · subst k; exact .inr (.inl (by simp [pending, hm, State.setMap]))
      · exact .inl (by simp [pending, hm, State.setMap, listKey, k])
    | _ => exact .inl (by simp [pending, hv, hm, State.setMap, clar_find, listKey, numberKey])
end

/-! ## Every function -/

/-- How a private function that changes one of these may end. -/
def Ends (s : State) (who : Principal) (w : Value) (t : State) : Prop := (∃ b, w = .ok b ∧ TimedStep s who t) ∨ ∃ e, w = .err e

section
variable (d : Nat) (u v p : Principal) (s : State) (h : Typed s)
include h
theorem role_request (r : Nat) (add : Bool) (hr : 1 ≤ r ∧ r ≤ 6) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "request-update" [.buff [r], .principal p, .bool add] s).Sat (Ends s v) :=
  (hq_request d u v p r add s h hr).imp fun _ _ => .imp_left fun ⟨b, e, ho, hv, ht, hm⟩ => ⟨b, e, step_role r p _ hv ht hm (.inr ⟨ho, _, rfl⟩)⟩
theorem role_cancel (r : Nat) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "cancel-update" [.buff [r], .principal p] s).Sat (Ends s v) :=
  (hq_cancel d u v p r s h).imp fun _ _ => .imp_left fun ⟨b, e, hv, ht, hm⟩ => ⟨b, e, step_role r p _ hv ht hm (.inl rfl)⟩
theorem role_confirm (r : Nat) :
    (callN hbtc (d + 4) false ⟨u, v, hq⟩ hq "confirm-update" [.buff [r], .principal p] s).Sat (Ends s v) :=
  (hq_confirm d u v p r s h).imp fun _ _ => .imp_left fun ⟨b, e, _, _, hr, hts, hv, ht, hm⟩ => ⟨b, e, step_role_confirm r p _ _ hr hts hv ht hm⟩
theorem setting_request (r : Nat) (add : Bool) (a x c : Value) (hf : r ∈ [12, 13] → ∀ v, x = .some (.uint v) → v ≤ 200) :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "request-update" [.buff [r], a, x, .bool add, c] s).Sat (Ends s v) :=
  (request d u v r add s h a x c).imp fun _ _ => .imp_left fun ⟨b, e, ho, hv, ht, hm⟩ => ⟨b, e, step_setting _ _ hv ht hm (.inr ⟨ho, _, _, _, rfl⟩) fun r' hr k _ _ _ v e => by
    simp only [numberKey, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq, Value.buff.injEq, true_and, and_true] at k
    simp only [entry, Option.some.injEq, Value.tuple.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
    exact hf (k.2 ▸ hr) v e.2.2.2⟩
theorem setting_cancel (r : Nat) (a : Value) :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "cancel-update" [.buff [r], a] s).Sat (Ends s v) :=
  (cancel d u v r s h a).imp fun _ _ => .imp_left fun ⟨b, e, hv, ht, hm⟩ => ⟨b, e, step_setting _ _ hv ht hm (.inl rfl) (by simp)⟩
theorem number_confirm (r : Nat) (hr : r ∈ timedNumbers.map Prod.snd) :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "confirm-update" [.buff [r], .none] s).Sat (Ends s v) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact (confirm_number d u v x.1 x.2 hx s h).imp fun _ _ => .imp_left fun ⟨b, e, _, _, _, _, hq, hts, hv, ht, hm⟩ => ⟨b, e, step_number_confirm hx hq hts hv ht hm⟩
theorem asset_confirm :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "confirm-update" [.buff [0xA0], .some (.principal p)] s).Sat (Ends s v) :=
  (confirm_asset d u v p s h).imp fun _ _ => .imp_left fun ⟨b, e, _, ⟨_, hr, hts⟩, hv, ht, hm⟩ => ⟨b, e, step_asset_confirm hr hts hv ht hm⟩
theorem external_confirm :
    (callN hbtc (d + 4) false ⟨u, v, accounts⟩ accounts "confirm-update" [.buff [0xA1], .some (.principal p)] s).Sat (Ends s v) :=
  (confirm_external d u v p s h).imp fun _ _ => .imp_left fun ⟨b, e, _, ⟨_, hr, hts⟩, hv, ht, hm⟩ => ⟨b, e, step_external_confirm hr hts hv ht hm⟩
end

theorem Ends.close {x : Out Value} {s : State} {who : Principal} (h : x.Sat (Ends s who)) : (closeCall .pub s x).Leaves (TimedStep s who) := by
  cases x with
  | ok w t =>
    rcases h with ⟨b, rfl, h⟩ | ⟨e, rfl⟩
    · exact h
    · exact step_refl ..
  | abort => exact step_refl ..
  | ret => exact h.elim
  | stuck => trivial

/-- Through one more private function. -/
theorem Ends.inner {x : Out Value} {s : State} {who : Principal} (h : x.Sat (Ends s who)) : (closeCall .priv s x).Sat (Ends s who) := by
  cases x <;> first | exact h | exact h.elim

/-- What a call to `f` does to everything with a time lock, whoever calls it with whatever arguments. -/
def Steps (c : Principal) (f : String) : Prop := ∀ (d : Nat) (sender caller : Principal) (args : List Value) (s : State), Typed s →
  (contractCall hbtc (d + 12) sender caller c f args s).Leaves (TimedStep s caller)

clar_stop "hq-v1.request-update" "hq-v1.cancel-update" "hq-v1.confirm-update" "state-hbtc-v1.request-update" "state-hbtc-v1.cancel-update"
  "state-hbtc-v1.confirm-update"

set_option hygiene false in
/-- Only arguments of the declared types matter. -/
local macro "arguments" : tactic => `(tactic| (
  intro d sender caller args s h
  refine callN_takes (step_refl ..) fun fd hf hl ht => ?_
  simp only [clar_find, Option.some.injEq] at hf
  subst hf
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
  try (simp only [takes, Bool.and_eq_true, clar_typed] at ht)
  simp only [clar_find]))

set_option hygiene false in
/-- Closes the call of the private function that does the work. -/
local macro "handed_over" : tactic => `(tactic| first
  | exact step_refl ..
  | (refine Ends.close ?_
     try refine Ends.inner ?_
     first
     | exact role_request _ _ _ _ _ h _ _ (by decide)
     | exact role_cancel _ _ _ _ _ h _
     | exact role_confirm _ _ _ _ _ h _
     | exact setting_request _ _ _ _ h _ _ _ _ _ (by first | (intro k; exact absurd k (by decide)) | (rintro - v ⟨⟩; omega))
     | exact setting_cancel _ _ _ _ h _ _
     | exact asset_confirm _ _ _ _ _ h
     | exact external_confirm _ _ _ _ _ h
     | (refine number_confirm _ _ _ _ h _ ?_; decide)))

def roleNames : List String := ["guardian", "trader", "rewarder", "manager", "fee-setter", "protocol"]

theorem roles_step : ∀ x ∈ roleNames,
    Steps hq ("request-" ++ x ++ "-update") ∧ Steps hq ("cancel-" ++ x ++ "-request") ∧ Steps hq ("confirm-" ++ x ++ "-request") := by
  simp only [roleNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, String.reduceAppend]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> arguments
  all_goals
    obtain ⟨⟨p, rfl⟩, ht⟩ := ht
    try obtain ⟨⟨add, rfl⟩, -⟩ := ht
    clar_step
    handed_over

/-- The settings, as the functions' names have them. -/
def settings : List String := timedNumbers.map Prod.fst

theorem numbers_drop : ∀ x ∈ settings, Steps accounts ("cancel-" ++ x ++ "-request") := by
  simp only [settings, timedNumbers, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, String.reduceAppend]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> arguments
  all_goals
    clar_step
    handed_over

theorem numbers_confirm : ∀ x ∈ settings, Steps accounts ("confirm-" ++ x ++ "-request") := by
  simp only [settings, timedNumbers, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, String.reduceAppend]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> arguments
  all_goals
    clar_run [h]
    all_goals handed_over

theorem numbers_request : ∀ x ∈ ["max-reward", "max-deviation", "max-slippage", "min-redeem", "express-limit", "express-window", "update-window",
    "mgmt-fee", "perf-fee"], Steps accounts ("request-" ++ x ++ "-update") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, String.reduceAppend]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> arguments <;> obtain ⟨⟨n, rfl⟩, -⟩ := ht <;> clar_run [h] <;> handed_over

set_option hygiene false in
/-- For the four that compare the new value with another setting, and with what is waiting for setting `r`. -/
local macro "compared" r:num : tactic => `(tactic| (
  arguments
  obtain ⟨⟨n, rfl⟩, -⟩ := ht
  have q := h.request (numberKey $r)
  simp only [clar_find, numberKey, entry] at q
  rcases q with q | ⟨_, _, _, _, q, -, rfl | ⟨m, rfl⟩⟩ <;> clar_run [h, q] <;> handed_over))

theorem cooldown_request : Steps accounts "request-cooldown-update" := by compared 6
theorem express_cooldown_request : Steps accounts "request-express-cooldown-update" := by compared 5
theorem exit_fee_request : Steps accounts "request-exit-fee-update" := by compared 13
theorem express_fee_request : Steps accounts "request-express-fee-update" := by compared 12

/-- The variable `n` of the governance contract changes to `v`. -/
theorem step_hq_var {s t : State} {who : Principal} (n : String) (v : Value) (hv : t.var = (s.setVar hq n v).var) (hm : t.map = s.map)
    (ht : t.time = s.time) (x : Timed) (hx : x = .owner ∧ (n = "owner" ∨ n = "next-owner") ∨ x = .timelock ∧ (n = "timelock" ∨ n = "next-timelock"))
    (h1 : value t x = value s x ∨ ∃ ts, pending s x = some (ts, value t x) ∧ ts ≤ s.time)
    (h2 : pending t x = none ∨ ∃ v, pending t x = some (s.time + timelock s, v) ∧ s.var hq "owner" = some (.principal who))
    (h3 : 86400 ≤ notice s → 86400 ≤ notice t) : TimedStep s who t := by
  have other : ∀ y, y ≠ x → value t y = value s y ∧ pending t y = pending s y := by
    intro y hy
    rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> cases y <;>
      first | exact absurd rfl hy | simp [value, pending, hv, hm, State.setVar, clar_find]
  refine ⟨fun y => ?_, fun y => ?_, ht, h3,
    fees_congr (by simp [hv, State.setVar, clar_find]) (by simp [hv, State.setVar, clar_find]) fun r hr => by rw [hm]⟩ <;> by_cases hy : y = x
  · exact hy ▸ h1
  · exact .inl (other y hy).1
  · exact hy ▸ .inr h2
  · exact .inl (other y hy).2

theorem owner_step : ∀ f ∈ ["request-new-timelock", "cancel-new-timelock", "confirm-new-timelock", "request-new-owner", "cancel-new-owner", "claim-owner"],
    Steps hq f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> arguments <;> try obtain ⟨⟨a, rfl⟩, -⟩ := ht
  all_goals
    obtain ⟨o, h1⟩ := h.owner
    have h2 := h.timelock
    obtain ⟨_, h3, t3⟩ := World.Typed.var h hq "next-owner" rfl
    obtain ⟨_, h4, t4⟩ := World.Typed.var h hq "next-timelock" rfl
    simp only [clar_typed] at t3 t4
    obtain ⟨_, _, rfl, ⟨q, rfl⟩, _, _, t3, ⟨ts, rfl⟩, t3'⟩ := t3
    obtain ⟨_, _, rfl, ⟨l, rfl⟩, _, _, t4, ⟨ts', rfl⟩, t4'⟩ := t4
    cases t3; cases t3'; cases t4; cases t4'
    simp only [clar_find] at h1 h2 h3 h4
    clar_run [h1, h2, h3, h4]
    all_goals first
      | exact step_refl ..
      | (refine step_hq_var _ _ rfl rfl rfl .owner (by simp) ?_ ?_ (notice_congr (by simp [State.setVar, State.log, clar_find]) (by simp [State.setVar, State.log, clar_find])) <;> simp [value, pending, State.setVar, State.log, clar_find, *] <;> exact Decidable.em _)
      | (refine step_hq_var _ _ rfl rfl rfl .timelock (by simp) ?_ ?_ ?day
         case day =>
           rw [notice_eq h2 h4]
           first
           | rw [notice_eq (l := timelock s) (by simpa [State.setVar, State.log, clar_find] using h2)
               (by simp [State.setVar, State.log, clar_find]; exact ⟨rfl, rfl⟩)]
           | rw [notice_eq (l := l) (by simp [State.setVar, State.log, clar_find]) (by simpa [State.setVar, State.log, clar_find] using h4)]
           omega
         all_goals simp [value, pending, State.setVar, State.log, clar_find, *] <;> exact Decidable.em _)

theorem externals_step : ∀ f ∈ ["request-external-add", "request-external-remove", "cancel-external-request", "confirm-external-request",
    "request-asset-remove", "cancel-asset-request", "confirm-asset-request"], Steps accounts f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> arguments <;> obtain ⟨⟨a, rfl⟩, -⟩ := ht
  all_goals
    have q : s.map accounts "externals" (assetKey a) = none ∨ ∃ b, s.map accounts "externals" (assetKey a) = some (.tuple [("active", .bool b)]) := by
      refine ((World.Typed.toFits h).map accounts "externals" rfl _).imp_right fun ⟨v, hv, ht⟩ => ?_
      simp only [clar_typed] at ht
      obtain ⟨_, _, rfl, ⟨b, rfl⟩, h'⟩ := ht; cases h'; exact ⟨b, hv⟩
    simp only [clar_find, assetKey] at q
    rcases q with q | ⟨b, q⟩ <;> clar_run [h, q] <;> handed_over

theorem slippage_step : Steps accounts "set-asset-slippage" := by
  arguments
  obtain ⟨⟨p, rfl⟩, ⟨n, rfl⟩, -⟩ := ht
  obtain ⟨o, h1⟩ := h.owner
  have q := h.assets (assetKey p)
  simp only [clar_find, assetKey] at q h1
  rcases q with q | ⟨a, st, sl, fd, b, q⟩ <;> clar_run [h, h1, q] <;> first | exact step_refl .. | skip
  all_goals
    refine ⟨fun x => .inl ?_, fun x => .inl ?_, rfl, notice_congr rfl rfl, fees_congr rfl rfl fun _ _ => rfl⟩ <;> cases x <;> simp [value, pending, State.setMap, State.log, clar_find]
    rename_i p'
    by_cases k : p' = p <;> simp [assetKey, withoutSlippage, *]

/-- Two of the contracts are tokens. -/
theorem tokens {f : String} (h : ∀ c ∈ hbtc, (lookup c.fns f).isNone ∨ c.id = token ∨ c.id = sbtc) (p : Principal) :
    hbtc.find p f = none ∨ p = token ∨ p = sbtc := by
  have key : ∀ w : World, (∀ c ∈ w, (lookup c.fns f).isNone ∨ c.id = token ∨ c.id = sbtc) →
      w.find p f = none ∨ p = token ∨ p = sbtc := by
    intro w hw
    induction w with
    | nil => exact .inl rfl
    | cons c w ih =>
      rw [World.find]
      split
      · subst p; exact (hw c (.head _)).imp_left Option.isNone_iff_eq_none.1
      · exact ih fun c hc => hw c (.tail _ hc)
  exact key hbtc h

theorem asset_step : Steps accounts "request-asset-add" := by
  intro d sender caller args s h
  refine callN_takes (step_refl ..) fun fd hf hl ht => ?_
  simp only [clar_find, Option.some.injEq] at hf
  subst hf
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨g, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
  simp only [takes, Bool.and_eq_true, clar_typed] at ht
  obtain ⟨ha, ⟨b, rfl, -⟩, ⟨c, rfl⟩, ⟨e, rfl⟩, ⟨g, rfl⟩, -⟩ := ht
  obtain ⟨p, rfl⟩ : ∃ p, a = .principal p := by cases a <;> first | exact ⟨_, rfl⟩ | (simp [Shape.holds] at ha; done) | (rename_i l; cases l <;> simp [Shape.holds, Shape.holdsFields] at ha)
  clear ha
  rcases tokens (f := "get-decimals") (by decide +kernel) p with hp | rfl | rfl
  · have stuck : ∀ d inter ctx, callN hbtc (d + 1) inter ctx p "get-decimals" [] s = .stuck (.illTyped "no such function") := fun d inter ctx => by
      rw [callN_succ, hp]
    simp only [clar_find]
    clar_step [stuck]
    split <;> clar_step [stuck] <;> try exact step_refl ..
    split <;> clar_step [stuck] <;> try exact step_refl ..
    cases hbtc.fit _ _ _ <;> first | trivial | exact step_refl ..
  all_goals
    simp only [clar_find]
    clar_run [h] <;> handed_over

/-- The functions that can change something with a time lock, or a request for it. -/
def timedFns : List Fn := [(hq, "request-new-timelock"), (hq, "cancel-new-timelock"), (hq, "confirm-new-timelock"), (hq, "request-new-owner"),
    (hq, "cancel-new-owner"), (hq, "claim-owner"), (accounts, "request-asset-add"), (accounts, "set-asset-slippage")] ++
  (["request-external-add", "request-external-remove", "cancel-external-request", "confirm-external-request", "request-asset-remove",
    "cancel-asset-request", "confirm-asset-request"].map fun f => (accounts, f)) ++
  roleNames.map (fun x => (hq, "request-" ++ x ++ "-update")) ++ roleNames.map (fun x => (hq, "cancel-" ++ x ++ "-request")) ++
  roleNames.map (fun x => (hq, "confirm-" ++ x ++ "-request")) ++ settings.map (fun x => (accounts, "request-" ++ x ++ "-update")) ++
  settings.map (fun x => (accounts, "cancel-" ++ x ++ "-request")) ++ settings.map (fun x => (accounts, "confirm-" ++ x ++ "-request"))

theorem timed_fns : ∀ x ∈ timedFns, Steps x.1 x.2 := by
  have o := owner_step
  have n := numbers_request
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, String.reduceAppend] at o n
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  simp only [timedFns, List.mem_append, or_imp, forall_and, List.forall_mem_map]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, externals_step⟩, fun x hx => (roles_step x hx).1⟩, fun x hx => (roles_step x hx).2.1⟩, fun x hx => (roles_step x hx).2.2⟩, ?_⟩,
    numbers_drop⟩, numbers_confirm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨o1, o2, o3, o4, o5, o6, asset_step, slippage_step⟩
  · simp only [settings, timedNumbers, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      String.reduceAppend]
    exact ⟨n1, n2, n3, n4, cooldown_request, express_cooldown_request, n5, n6, n7, n8, n9, exit_fee_request, express_fee_request⟩

theorem timed_covered : ∀ r ∈ table, (∀ c ∈ timedCells, c ∉ r.cells) ∨ ∀ f ∈ r.fns, (r.contract, f) ∈ timedFns := by decide +kernel

/-- **Property 14.** Whatever anyone calls, with whatever arguments: each of the roles, the owner, the time lock and the settings with a time
lock stays as it is, or becomes what was requested for it, once the time of that request has come. And only the owner can make a request,
whose time comes no sooner than the waiting time from now. -/
theorem time_locks {r : Row} (hr : r ∈ table) {f : String} (hf : f ∈ r.fns) (d : Nat) (sender caller : Principal) (args : List Value) (s : State)
    (h : Typed s) : TimedStep s caller ((contractCall hbtc (d + 12) sender caller r.contract f args s).result s).2 := by
  refine Out.Leaves.result (P := TimedStep s caller) ?_ (step_refl ..)
  rcases timed_covered r hr with k | k
  · exact (access hr hf _ sender caller args s h).1.imp fun _ c => step_same k c
  · exact timed_fns _ (k f hf) d sender caller args s h

theorem Elsewhere.timed {s t : State} (e : Elsewhere s t) : (∀ x, value t x = value s x) ∧ (∀ x, pending t x = pending s x) ∧ notice t = notice s := by
  have h1 := e.var hq (by decide)
  have h2 := e.map hq (by decide)
  have h3 := e.var accounts (by decide)
  have h4 := e.map accounts (by decide)
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · cases x <;> simp only [value, h1, h2, h3, h4]
  · cases x <;> simp only [pending, h1, h2, h4]
  · simp only [notice, timelock, pending, h1]

/-- A change that isn't requested yet, or whose time comes at `T` or later, doesn't happen before `T`, for any `T` up to the notice from
now. -/
theorem no_change_before {R : Rules} {s t : State} (h : Typed s) (x : Timed) (T : Nat) (hT : T ≤ s.time + notice s)
    (hx : ∀ ts v, pending s x = some (ts, v) → T ≤ ts) (run : Timeline R s t) (ht : t.time < T) : value t x = value s x := by
  have start : notice s ≤ timelock s ∧ ∀ ts v, pending s .timelock = some (ts, v) → T ≤ ts ∨ ∃ n, notice s ≤ n ∧ v = some (.uint n) := by
    have h2 := h.timelock
    obtain ⟨_, h4, t4⟩ := World.Typed.var h hq "next-timelock" rfl
    simp only [clar_typed] at t4
    obtain ⟨_, _, rfl, ⟨l, rfl⟩, _, _, t4, ⟨ts', rfl⟩, t4'⟩ := t4
    cases t4; cases t4'
    rw [notice_eq h2 h4]
    refine ⟨Nat.min_le_left .., fun ts v hv => .inr ⟨l, Nat.min_le_right .., ?_⟩⟩
    simp only [pending, h4] at hv
    split at hv <;> cases hv; rfl
  suffices key : value t x = value s x ∧ (∀ ts v, pending t x = some (ts, v) → T ≤ ts) ∧ notice s ≤ timelock t ∧
      ∀ ts v, pending t .timelock = some (ts, v) → T ≤ ts ∨ ∃ n, notice s ≤ n ∧ v = some (.uint n) from key.1
  induction run with
  | start => exact ⟨rfl, hx, start⟩
  | elsewhere before e _ _ ih =>
    obtain ⟨a, b, c, d⟩ := ih (Nat.lt_of_le_of_lt e.time ht)
    have q := e.timed
    refine ⟨by rw [q.1, a], by rw [q.2.1]; exact b, ?_, by rw [q.2.1]; exact d⟩
    rwa [show ∀ s, timelock s = match value s .timelock with | some (.uint n) => n | _ => 0 from fun _ => rfl, q.1]
  | @call u _ d sender caller _ _ args before hr hf _ e _ ih =>
    subst e
    have q := time_locks hr hf d sender caller args u (before.typed h)
    have now := q.time ▸ ht
    obtain ⟨a, b, c, d⟩ := ih now
    have clock := before.clock h
    refine ⟨?_, fun ts v hv => ?_, ?_, fun ts v hv => ?_⟩
    · rcases q.value x with k | ⟨ts, k, l⟩
      · rw [k, a]
      · have := b _ _ k; omega
    · rcases q.pending x with k | k | ⟨w, k, -⟩ <;> rw [k] at hv
      · exact b _ _ hv
      · cases hv
      · cases hv; omega
    · have view : ∀ s, timelock s = match value s .timelock with | some (.uint n) => n | _ => 0 := fun _ => rfl
      rcases q.value .timelock with k | ⟨ts, k, l⟩
      · rw [view, k]; exact c
      · rcases d _ _ k with m | ⟨n, m, e⟩
        · omega
        · rw [view, e]; exact m
    · rcases q.pending .timelock with k | k | ⟨w, k, -⟩ <;> rw [k] at hv
      · exact d _ _ hv
      · cases hv
      · cases hv; left; omega

/-- If a day's notice holds once, as it does after deployment, it holds for good. -/
theorem always_a_day {R : Rules} {s t : State} (h : Typed s) (day : 86400 ≤ notice s) (run : Timeline R s t) : 86400 ≤ notice t := by
  induction run with
  | start => exact day
  | elsewhere _ e _ _ ih => rw [e.timed.2.2]; exact ih
  | call before hr hf _ e _ ih => subst e; exact (time_locks hr hf _ _ _ _ _ (before.typed h)).day ih

/-- **Property 14, over time.** Nothing with a time lock changes with less than a day's notice: what isn't requested at `s` is still the same
at any time in the next 24 hours, whatever anyone does. -/
theorem a_days_notice {R : Rules} {s t : State} (h : Typed s) (day : 86400 ≤ notice s) (x : Timed) (hx : pending s x = none)
    (run : Timeline R s t) (ht : t.time < s.time + 86400) : value t x = value s x :=
  no_change_before h x (s.time + 86400) (by omega) (by simp [hx]) run ht

/-- And it does hold after deployment, with nothing waiting to change. -/
theorem deployed_day : 86400 ≤ notice deployed := by decide +kernel

theorem a_days_notice_from_deployment {R R' : Rules} {s t : State} (since : Timeline R deployed s) (x : Timed) (hx : pending s x = none)
    (run : Timeline R' s t) (ht : t.time < s.time + 86400) : value t x = value s x :=
  a_days_notice (since.typed deployed_typed) (always_a_day deployed_typed deployed_day since) x hx run ht

check_axioms time_locks
check_axioms a_days_notice_from_deployment
check_axioms no_change_before
check_axioms always_a_day
check_axioms a_days_notice

end Hermetica
