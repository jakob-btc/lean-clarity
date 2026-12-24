import Hermetica.ClaimExamples
import Hermetica.Losses
import Hermetica.Redeemable

/-!
# Properties 14 to 17 are not vacuous

What they rule out is tried here, and refused, and what they allow happens.
-/
namespace Hermetica.Example
open Clarity

def call (s : State) (who p : Principal) (f : String) (args : List Value) : Option Value × State := (transact hbtc 64 who p f args s).result s
def later (s : State) (seconds : Nat) : State := { s with time := s.time + seconds }
def owner : Principal := match state.var hq "owner" with | some (.principal p) => p | _ => user
/-- A new contract, without any role. -/
def other : Principal := .contract deployer "trading"

/-! ## Time locks -/

def asksRole := call state owner hq "request-protocol-update" [.principal other, .bool true]
#guard asksRole.1 = some (.ok (.bool true)) ∧ notice state = 86400
-- The role can't be confirmed a second early, but on time.
#guard (call (later asksRole.2 86399) owner hq "confirm-protocol-request" [.principal other]).1 = some (.err (.uint 101013))
def hasIt := call (later asksRole.2 86400) owner hq "confirm-protocol-request" [.principal other]
#guard hasIt.1 = some (.ok (.bool true)) ∧ hasRole hasIt.2.map 6 other ∧ ¬ hasRole asksRole.2.map 6 other
-- The same for a setting.
def asksLimit := call state owner accounts "request-max-deviation-update" [.uint 7]
#guard (call (later asksLimit.2 86399) owner accounts "confirm-max-deviation-request" []).1 = some (.err (.uint 101013))
#guard num (call (later asksLimit.2 86400) owner accounts "confirm-max-deviation-request" []).2 "max-deviation" = 7

/-! ## Reserve funds -/

def pays (s : State) (to : Principal) := call s user reserve "transfer" [.principal sbtc, .uint 1000, .principal to]
-- The user holds the protocol role here. A payment to an address without it is refused, until the owner has given it the role.
#guard (pays state other).1 = some (.err (.uint 101008))
#guard (pays hasIt.2 other).1 = some (.ok (.bool true)) ∧ spendable (pays hasIt.2 other).2 other = 1000

/-! ## The cap on losses -/

def loses (s : State) (sats : Nat) := call s user controller "log-reward" [.uint sats, .bool false]
-- The limit is 100 basis points. A loss of 9000000 sats stays within it, and one of 20000000 doesn't.
#guard (loses state 9000000).1 = some (.ok (.bool true)) ∧ price (loses state 9000000).2 < price state
#guard price state * (9999 - 100) ≤ price (loses state 9000000).2 * 10000
#guard (loses { state with var := fun c n => if n = "max-reward" then some (.uint 10000) else state.var c n } 20000000).1 = some (.err (.uint 102014))

-- A second loss has to wait for the update window.
def windowed : State := state.setVar accounts "update-window" (.uint 3600)
#guard (loses windowed 1000).1 = some (.ok (.bool true))
#guard (loses (later (loses windowed 1000).2 3599) 1000).1 = some (.err (.uint 102011))
#guard (loses (later (loses windowed 1000).2 3600) 1000).1 = some (.ok (.bool true))

/-- The rules of property 16 allow this loss. -/
theorem a_loss : Timeline (lossRules 100 0) state ((contractCall hbtc 12 user user controller "log-reward" [.uint 9000000, .bool false] state).result state).2 := by
  obtain ⟨r, hr, e, hf⟩ : ∃ r ∈ table, r.contract = controller ∧ "log-reward" ∈ r.fns := by decide +kernel
  have now : 0 < shares state ∧ num state "max-deviation" ≤ 100 ∧ 0 ≤ num state "update-window" := by decide +kernel
  have after : let t := ((contractCall hbtc 12 user user controller "log-reward" [.uint 9000000, .bool false] state).result state).2
      0 < shares t ∧ num t "max-deviation" ≤ 100 ∧ 0 ≤ num t "update-window" := by decide +kernel
  exact .call (d := 0) (.start (R := lossRules 100 0) now) hr hf (by rw [e]; exact fun h => absurd h (by decide)) (by rw [e]) after

/-! ## Redeeming -/

-- With a fee of 1%, a funded claim of 49999 sats pays 49500.
def withFee := call state user accounts "set-custom-exit-fee" [.principal user, .uint 100]
def ready := run (run (run withFee.2 user "deposit" [.uint 50000, .none]).2 user "request-redeem" [.uint 47523, .bool false]).2 user "fund-claim" [.uint 1]
#guard (run ready.2 other "redeem" [.uint 1]).1 = some (.ok (.uint 49500))
-- It is refused while redemptions are off, or if its user is on the blacklist.
#guard (run { ready.2 with var := fun c n => if n = "redeem-enabled" then some (.bool false) else ready.2.var c n } user "redeem" [.uint 1]).1 = some (.err (.uint 102006))
def listed : State := (ready.2.setVar blacklist "soft-blacklist-enabled" (.bool true)).setMap blacklist "blacklist" (assetKey user)
  (some (.tuple [("full", .bool false), ("soft", .bool true)]))
#guard (run listed user "redeem" [.uint 1]).1 = some (.err (.uint 108002))

/-! ## From deployment to a funded claim -/

inductive Step
  | call (who p : Principal) (f : String) (args : List Value)
  | wait (seconds : Nat)
  | mint (p : Principal) (sats : Nat)

def Step.act (s : State) : Step → State
  | .call who p f args => ((contractCall hbtc 12 who who p f args s).result s).2
  | .wait n => later s n
  | .mint p a => s.setFt sbtc "sbtc-token" p (s.ft sbtc "sbtc-token" p + a)

/-- The rules allow it. -/
def Step.ok (s : State) : Step → Bool
  | .call who p f _ => table.any (fun r => r.contract = p ∧ f ∈ r.fns) && who != vault && !((p, f) ∈ gated && hasRole s.map 6 who)
  | _ => true

def play : State → List Step → State
  | s, [] => s
  | s, x :: xs => play (x.act s) xs
def fine : State → List Step → Bool
  | _, [] => true
  | s, x :: xs => x.ok s && fine (x.act s) xs

theorem played {s0 : State} (h0 : Typed s0) : ∀ (xs : List Step) {s : State}, Timeline claimRules s0 s → fine s xs = true → Timeline claimRules s0 (play s xs)
  | [], _, run, _ => run
  | x :: xs, s, run, h => by
    rw [fine, Bool.and_eq_true] at h
    refine played h0 xs ?_ h.2
    cases x with
    | call who p f args =>
      have k := h.1
      simp only [Step.ok, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at k
      obtain ⟨⟨⟨r, hr, rfl, hf⟩, hw⟩, hg⟩ := k
      exact .call (d := 0) run hr hf ⟨hw, hw, fun g e => by rcases hg with k | k; exact k g; rw [Role.holds] at e; simp_all⟩ rfl trivial
    | wait n =>
      exact .elsewhere run ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, Nat.le_add_right _ _, (run.typed h0).congr rfl rfl⟩ (Nat.le_refl _) trivial
    | mint p a =>
      refine .elsewhere run ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, rfl, Nat.le_refl _, (run.typed h0).congr rfl rfl⟩ ?_ trivial
      · funext n q; simp [Step.act, State.setFt, clar_find]
      · show s.ft sbtc "sbtc-token" vault ≤ (s.setFt sbtc "sbtc-token" p (s.ft sbtc "sbtc-token" p + a)).ft sbtc "sbtc-token" vault
        simp only [State.setFt, true_and]
        split
        · next e => subst e; exact Nat.le_add_right _ _
        · exact Nat.le_refl _

/-- The owner sets the contracts up, waits a day, and a user deposits, asks for the money back, and has the claim funded three days later. -/
def story : List Step :=
  let members := [vault, accounts, reserve, reserveFund]
  members.map (fun p => .call owner hq "request-protocol-update" [.principal p, .bool true]) ++
  [.call owner accounts "request-asset-add" [.principal sbtc, .buff (List.replicate 32 0), .uint 8, .uint 100, .bool false], .wait 86400] ++
  members.map (fun p => .call owner hq "confirm-protocol-request" [.principal p]) ++
  [.call owner accounts "confirm-asset-request" [.principal sbtc], .mint user 50000, .call user vault "deposit" [.uint 50000, .none],
    .call user vault "request-redeem" [.uint 50000, .bool false], .wait 259200, .call user vault "fund-claim" [.uint 1]]

def told : State := play deployed story
#guard ((contractCall hbtc 12 other other vault "redeem" [.uint 1] told).result told).1 = some (.ok (.uint 50000))

/-- So property 17 is about states that exist: the rules allow the story, and it ends with a funded claim. -/
theorem told_by_the_rules : Timeline claimRules deployed told ∧ satsOf told.map 1 = 50000 :=
  ⟨played deployed_typed _ (.start trivial) (by decide +kernel), by decide +kernel⟩

check_axioms told_by_the_rules
check_axioms a_loss

end Hermetica.Example
