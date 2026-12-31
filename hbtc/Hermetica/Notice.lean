import Clarity.Auto
import Hermetica.State

/-!
# The owner and the roles never change without a day's notice

Part of property 14, for any calls from any contract, also those that come in while another one is running, and with any other contracts, now or
later. `Timelocks.lean` says more of each call, and covers the settings, but only calls into the contracts that the model has.
-/
namespace Hermetica.Notice
open Clarity

clarity_world governance := [Hq]
abbrev gov := addr!"SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.hq-v1"

def owner (s : State) : Principal := (s.varOf gov "owner").who
/-- Who is to be the next owner, and from when. If nobody else was asked for, it's the owner. -/
def nextOwner (s : State) : Principal := (Value.part 0 (s.varOf gov "next-owner")).who
def ownerDue (s : State) : Nat := (Value.part 1 (s.varOf gov "next-owner")).nat

/-- Entry `k` of the roles, and whether a change of it was asked for, and from when it can be confirmed. -/
def role (k : Value) (s : State) : Bool := s.hasMap gov "roles" k && (Value.part 0 (s.mapOf gov "roles" k)).flag
def roleAsked (k : Value) (s : State) : Bool := s.hasMap gov "update-requests" k
def roleDue (k : Value) (s : State) : Nat := (Value.part 1 (s.mapOf gov "update-requests" k)).nat

/-- The waiting time is at least a day, and so is the next one. -/
def Day (s : State) : Prop := 86400 ≤ (s.varOf gov "timelock").nat ∧ 86400 ≤ (Value.part 0 (s.varOf gov "next-timelock")).nat

def OwnerRule (s t : State) : Prop := s.time ≤ t.time ∧ (Day s → Day t ∧ (nextOwner s = owner s →
  s.time + 86400 ≤ t.time ∨ owner t = owner s ∧ (nextOwner t = owner t ∨ s.time + 86400 ≤ ownerDue t)))

def RoleRule (k : Value) (s t : State) : Prop := s.time ≤ t.time ∧ (Day s → Day t ∧ (roleAsked k s = false →
  s.time + 86400 ≤ t.time ∨ role k t = role k s ∧ (roleAsked k t = true → s.time + 86400 ≤ roleDue k t)))

def cells : List Cell := ["owner", "next-owner", "timelock", "next-timelock"].map (.var gov) ++ ["roles", "update-requests"].map (.map gov)

/-- Every public function of the contract. -/
def fns : List Fn := ["set-protocol-enabled", "disable-protocol", "request-new-timelock", "cancel-new-timelock", "confirm-new-timelock", "request-new-owner",
  "cancel-new-owner", "claim-owner", "request-guardian-update", "request-trader-update", "request-rewarder-update",
  "request-manager-update", "request-fee-setter-update", "request-protocol-update", "cancel-guardian-request", "cancel-trader-request",
  "cancel-rewarder-request", "cancel-manager-request", "cancel-fee-setter-request", "cancel-protocol-request", "confirm-guardian-request",
  "confirm-trader-request", "confirm-rewarder-request", "confirm-manager-request", "confirm-fee-setter-request", "confirm-protocol-request"].map (gov, ·)

/-- Runs each function, and leaves what is to be shown at each of its ends. -/
local macro "each_function" : tactic => `(tactic| (
  refine fun s => .of fns (by decide +kernel) fun o D keep f hf ctx args t who ht => ?_
  have typed := ht.typed; have holds := ht.holds
  simp only [fns, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  repeat' (first | subst hf | rcases hf with hf | hf)
  all_goals simp only [gov]
  all_goals clar_keep))

variable {o : World} {s t : State}

theorem owner_rule (typed : governance.Typed s) (balanced : Balanced s) (h : After [] governance o s t) : OwnerRule s t :=
  After.rule (cells := cells) (depth := 12) (quiet := []) (about := fun s => by clar_about OwnerRule [Day, owner, nextOwner, ownerDue])
    (steps := by each_function; clar_leaves OwnerRule [Day, owner, nextOwner, ownerDue]) (later := fun s => by clar_later OwnerRule [Day, owner, nextOwner, ownerDue])
    (start := fun _ _ => ⟨Nat.le_refl _, fun d => ⟨d, fun a => .inr ⟨rfl, .inl a⟩⟩⟩) rfl typed balanced h

theorem role_rule (k : Value) (typed : governance.Typed s) (balanced : Balanced s) (h : After [] governance o s t) : RoleRule k s t :=
  After.rule (cells := cells) (depth := 12) (quiet := []) (about := fun s => by clar_about RoleRule [Day, role, roleAsked, roleDue])
    (steps := by each_function; clar_leaves RoleRule [Day, role, roleAsked, roleDue]) (later := fun s => by clar_later RoleRule [Day, role, roleAsked, roleDue])
    (start := fun s _ => ⟨Nat.le_refl _, fun d => ⟨d, fun a => .inr ⟨rfl, by simp [a]⟩⟩⟩) rfl typed balanced h

/-- **If no other owner was asked for, the owner is the same for the next 24 hours**, whatever anyone calls. -/
theorem owner_stays (typed : governance.Typed s) (balanced : Balanced s) (h : After [] governance o s t) (day : Day s)
    (quiet : nextOwner s = owner s) (soon : t.time < s.time + 86400) : owner t = owner s :=
  ((((owner_rule typed balanced h).2 day).2 quiet).resolve_left (by omega)).1

/-- **If no change of a role was asked for, nobody gets or loses it in the next 24 hours**, whatever anyone calls. -/
theorem role_stays (k : Value) (typed : governance.Typed s) (balanced : Balanced s) (h : After [] governance o s t) (day : Day s)
    (quiet : roleAsked k s = false) (soon : t.time < s.time + 86400) : role k t = role k s :=
  ((((role_rule k typed balanced h).2 day).2 quiet).resolve_left (by omega)).1

/-- Both conditions hold once the contracts are deployed, and `Day` then holds for good. -/
example : Day deployed ∧ nextOwner deployed = owner deployed := by unfold Day; decide +kernel

/-- A second more than a day is too much: a request can be confirmed by then. -/
def TooLong (s t : State) : Prop := s.time ≤ t.time ∧ (Day s → Day t ∧ (nextOwner s = owner s →
  s.time + 86401 ≤ t.time ∨ owner t = owner s ∧ (nextOwner t = owner t ∨ s.time + 86401 ≤ ownerDue t)))
example : True := by
  fail_if_success
    have : ∀ (h : Caller) (ctx : Ctx) (new : Principal) (s t : State), Holds governance (TooLong s) t → (openCall (governance ++ o)
        (within (governance ++ o) governance.ids h 12) true ctx gov "request-new-owner" [.principal new] t).Then (Holds governance (TooLong s)) := by
      intro h ctx new s t ht; have typed := ht.typed; have holds := ht.holds
      simp only [gov]; clar_keep; clar_leaves TooLong [Day, owner, nextOwner, ownerDue]
  trivial

end Hermetica.Notice

check_axioms Hermetica.Notice.owner_stays
check_axioms Hermetica.Notice.role_stays
