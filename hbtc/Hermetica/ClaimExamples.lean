import Hermetica.Callers
import Hermetica.Transactions

/-!
# The claim properties are not vacuous

A state that meets their assumptions, and a claim that goes from request to payment in it.
-/
namespace Hermetica.Example
open Clarity

def run (s : State) (who : Principal) (f : String) (args : List Value) : Option Value × State :=
  (transact hbtc 64 who vault f args s).result s

def asked := run state user "request-redeem" [.uint 0, .bool false]
-- Asking for nothing is refused.
#guard asked.1 matches some (.err _)

def owns := run state user "deposit" [.uint 50000, .none]
def claim := run owns.2 user "request-redeem" [.uint 47523, .bool false]
#guard claim.1 = some (.ok (.uint 1))
-- An unfunded claim can't be redeemed, and one that doesn't exist changes nothing in a batch.
#guard (run claim.2 user "redeem" [.uint 1]).1 matches some (.err _)
def paidFor := run claim.2 user "fund-claim" [.uint 1]
#guard paidFor.1 = some (.ok (.uint 49999))
#guard spendable paidFor.2 vault = 49999 ∧ satsOf paidFor.2.map 1 = 49999
def batch := run paidFor.2 (.standard 8) "redeem-many" [.list [.uint 9, .uint 1, .uint 1]]
#guard batch.1 matches some (.ok (.list [.err _, .ok (.uint 49999), .err _]))
#guard spendable batch.2 vault = 0 ∧ spendable batch.2 user = 59999
-- Nobody but its user can cancel a claim.
#guard (run claim.2 (.standard 8) "cancel-redeem" [.uint 1]).1 matches some (.err _)
#guard (run claim.2 user "cancel-redeem" [.uint 1]).1 matches some (.ok _)

/-- The state meets the assumptions of property 6. -/
theorem well_typed : Typed state ∧ ClaimsCovered state := ⟨typed, covered_at_first deployed_claims⟩

check_axioms well_typed

end Hermetica.Example
