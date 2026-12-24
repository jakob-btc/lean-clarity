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
#guard (call (later asksRole.2 86399) owner hq "confirm-protocol-request" [.principal other]).1 matches some (.err _)
def hasIt := call (later asksRole.2 86400) owner hq "confirm-protocol-request" [.principal other]
#guard hasIt.1 = some (.ok (.bool true)) ∧ hasRole hasIt.2.map 6 other ∧ ¬ hasRole asksRole.2.map 6 other
-- The same for a setting.
def asksLimit := call state owner accounts "request-max-deviation-update" [.uint 7]
#guard (call (later asksLimit.2 86399) owner accounts "confirm-max-deviation-request" []).1 matches some (.err _)
#guard num (call (later asksLimit.2 86400) owner accounts "confirm-max-deviation-request" []).2 "max-deviation" = 7

/-! ## Reserve funds -/

def pays (s : State) (to : Principal) := call s user reserve "transfer" [.principal sbtc, .uint 1000, .principal to]
-- The user holds the protocol role here. A payment to an address without it is refused, until the owner has given it the role.
#guard (pays state other).1 matches some (.err _)
#guard (pays hasIt.2 other).1 = some (.ok (.bool true)) ∧ spendable (pays hasIt.2 other).2 other = 1000

/-! ## The cap on losses -/

def loses (s : State) (sats : Nat) := call s user controller "log-reward" [.uint sats, .bool false]
-- The limit is 100 basis points. A loss of 9000000 sats stays within it, and one of 20000000 doesn't.
#guard (loses state 9000000).1 = some (.ok (.bool true)) ∧ price (loses state 9000000).2 < price state
#guard price state * (9999 - 100) ≤ price (loses state 9000000).2 * 10000
#guard (loses { state with var := fun c n => if n = "max-reward" then some (.uint 10000) else state.var c n } 20000000).1 matches some (.err _)

/-- The rules of property 16 allow this loss. -/
theorem a_loss : Timeline lossRules state ((contractCall hbtc 12 user user controller "log-reward" [.uint 9000000, .bool false] state).result state).2 := by
  obtain ⟨r, hr, e, hf⟩ : ∃ r ∈ table, r.contract = controller ∧ "log-reward" ∈ r.fns := by decide +kernel
  have now : 0 < shares state := by decide +kernel
  have after : 0 < shares ((contractCall hbtc 12 user user controller "log-reward" [.uint 9000000, .bool false] state).result state).2 := by decide +kernel
  exact .call (d := 0) (.start now) hr hf (by rw [e]; exact fun h => absurd h (by decide)) (by rw [e]) after

/-! ## Redeeming -/

-- With a fee of 1%, a funded claim of 49999 sats pays 49500.
def withFee := call state user accounts "set-custom-exit-fee" [.principal user, .uint 100]
def ready := run (run (run withFee.2 user "deposit" [.uint 50000, .none]).2 user "request-redeem" [.uint 47523, .bool false]).2 user "fund-claim" [.uint 1]
#guard (run ready.2 other "redeem" [.uint 1]).1 = some (.ok (.uint 49500))
-- It is refused while redemptions are off, or if its user is on the blacklist.
#guard (run { ready.2 with var := fun c n => if n = "redeem-enabled" then some (.bool false) else ready.2.var c n } user "redeem" [.uint 1]).1 matches some (.err _)
def listed : State := (ready.2.setVar blacklist "soft-blacklist-enabled" (.bool true)).setMap blacklist "blacklist" (assetKey user)
  (some (.tuple [("full", .bool false), ("soft", .bool true)]))
#guard (run listed user "redeem" [.uint 1]).1 matches some (.err _)

check_axioms a_loss

end Hermetica.Example
