#!/usr/bin/env python3
"""Plant bugs in copies of the hBTC contracts, and confirm that each breaks a proof.

usage: mutants.py [parallel jobs]
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
from mutants import main

CONTROLLER, STATE, HQ, VAULT, TOKEN = (f"contracts/mainnet/{n}.clar" for n in ("controller-hbtc-v1", "state-hbtc-v1", "hq-v1", "vault-hbtc-v1-2", "token-hbtc"))
# name, file, old text, new text (first occurrence after the anchor), anchor
CONTRACT = [
    ("covered loss: price change has the wrong sign", CONTROLLER, "is-add: true}", "is-add: false}", "(define-private (handle-loss-covered"),
    ("covered loss: management fee dropped from the shortfall", CONTROLLER, "(+ mgmt-fee reward)", "reward", "(define-private (handle-loss-covered"),
    ("covered loss: reserve fund pays one sat too little", CONTROLLER, "(- req-rf pending-rf)", "(- (- req-rf pending-rf) u1)", "(define-private (handle-loss-covered"),
    ("settle: reserve fund share sent to the fee collector", CONTROLLER, "pending-rf rf)", "pending-rf fee-collector)", "(define-public (settle-pending)"),
    ("settle: assets reduced by the fees only", CONTROLLER, "amount: total-pending", "amount: pending-fees", "(define-public (settle-pending)"),
    ("settle: anyone may call it", CONTROLLER, "(try! (contract-call? .hq-v1 check-is-manager contract-caller))", "true", "(define-public (settle-pending)"),
    ("state: pending reserve fund only ever grows", STATE, "(- current amount)", "(+ current amount)", "(define-private (update-pending-rf"),
    ("state: a reward also clears the management fee setting", STATE, "(var-set last-log-ts stacks-block-time)", "(begin (var-set mgmt-fee u0) (var-set last-log-ts stacks-block-time))", "(define-private (update-last-log-ts"),
    ("state: settling also switches rewards off", STATE, "(try! (check-max-deviation init-share-price", "(var-set reward-enabled false) (try! (check-max-deviation init-share-price", "(define-public (update-state"),
    ("hq: every address is a manager", HQ, "(get active (get-role address MANAGER))", "true", "(define-read-only (get-manager"),
    ("profit: the reserve fund's share is taken before fees", CONTROLLER, "(* reward-after-fees reserve-rate)", "(* reward reserve-rate)", "(define-private (handle-profit"),
    ("profit: performance fee not booked", CONTROLLER, "amount: total-fees", "amount: mgmt-fee", "(define-private (handle-profit"),
    ("uncovered loss: the reserve fund's payment isn't counted", CONTROLLER, "(- reward transfer-amount), is-add: false", "reward, is-add: false", "(define-private (handle-loss-exceeds"),
    ("state: no price limit", STATE, "(try! (check-max-deviation init-share-price new-share-price post-share-supply))", "true", "(define-public (update-state"),
    ("state: no update window", STATE, "(try! (check-update-window))", "true", "(define-public (update-state"),
    ("state: net assets include what is pending for the reserve fund", STATE, "(get-pending-fees) (get-pending-rf))", "(get-pending-fees))", "(define-read-only (get-net-assets"),
    ("state: anyone may call update-state", STATE, "(try! (contract-call? .hq-v1 check-is-protocol contract-caller))", "true", "(define-public (update-state"),
    ("reward: anyone may log one", CONTROLLER, "(try! (contract-call? .hq-v1 check-is-rewarder contract-caller))", "true", "(define-public (log-reward"),
    ("deposit: shares priced on total assets", STATE, "(net-assets (get-net-assets))", "(net-assets (get-total-assets))", "(define-read-only (convert-to-shares"),
    ("deposit: one share too many", STATE, "(/ (* assets-in total-supply) net-assets)", "(+ (/ (* assets-in total-supply) net-assets) u1)", "(define-read-only (convert-to-shares"),
    ("deposit: sBTC stays in the vault", VAULT, "assets contract-caller reserve none", "assets contract-caller current-contract none", "(define-public (deposit"),
    ("funding: claims are rounded up", VAULT, "(/ (* shares share-price) share-base)", "(/ (+ (* shares share-price) (- share-base u1)) share-base)", "(define-private (process-claim"),
    ("funding: a claim can be funded twice", VAULT, "(asserts! (is-none (get assets claim)) ERR_ALREADY_FUNDED)", "true", "(define-private (process-claim"),
    ("funding: anyone may skip the cooldown", VAULT, "(some is-manager)", "none", "(define-public (fund-claim "),
    ("funding many: a claim's shares are not burned", VAULT, "(+ (get total-shares accum) (get shares result))", "(get shares result)", "(define-private (fund-claim-iter"),
    ("funding many: anyone may call it", VAULT, "(try! (contract-call? .hq-v1 check-is-manager contract-caller))", "true", "(define-public (fund-claim-many"),
    ("claims: a paid claim stays open", VAULT, "(map-delete claims { claim-id: claim-id })", "true", "(define-private (redeem-internal"),
    ("claims: the fee collector gets the claim, not its user", VAULT, "assets-net current-contract user none", "assets-net current-contract fee-collector none", "(define-private (redeem-internal"),
    ("claims: the fee is paid out twice", VAULT, "transfer assets-net current-contract", "transfer assets current-contract", "(define-private (redeem-internal"),
    ("claims: paid before the cooldown ends", VAULT, "(asserts! (>= stacks-block-time (get ts claim)) ERR_NOT_COOLED_DOWN)", "true", "(define-private (redeem-internal"),
    ("claims: a failed payment deletes the claim", VAULT, "(asserts! (>= stacks-block-time (get ts claim)) ERR_NOT_COOLED_DOWN)", "(map-delete claims { claim-id: claim-id }) (asserts! (>= stacks-block-time (get ts claim)) ERR_NOT_COOLED_DOWN)", "(define-private (redeem-internal"),
    ("claims: a funded claim can be cancelled", VAULT, "(asserts! (is-none (get assets claim)) ERR_ALREADY_FUNDED)", "true", "(define-public (cancel-redeem"),
    ("claims: anyone may cancel one", VAULT, "(asserts! (is-eq contract-caller claim-user) ERR_NOT_AUTHORIZED)", "true", "(define-public (cancel-redeem"),
    ("claims: requesting leaves one share behind", VAULT, "transfer shares contract-caller", "transfer (- shares u1) contract-caller", ""),
    ("claims: numbers are reused", STATE, "(new-id (+ current-id u1))", "(new-id current-id)", "(define-public (increment-claim-id"),
    ("claims: anyone may send another's payout to Bitcoin", VAULT, "(asserts! (is-eq tx-sender (get user claim)) ERR_NOT_AUTHORIZED)", "true", "(define-private (redeem-peg-out-iter"),
    ("claims: funding doesn't pay the vault", VAULT, "transfer sbtc-token assets current-contract", "transfer sbtc-token assets fee-collector", ""),
    ("hBTC: anyone may move anyone's coins", TOKEN, "(asserts! (or (is-eq sender tx-sender) (is-eq sender contract-caller)) ERR_NOT_AUTHORIZED)", "true", "(define-public (transfer"),
    ("hq: anyone may claim ownership", HQ, "(asserts! (is-eq next contract-caller) ERR_NOT_NEXT_OWNER)", "true", "(define-public (claim-owner"),
    ("hq: ownership can be claimed early", HQ, "(try! (check-timelock (get ts entry)))", "true", "(define-public (claim-owner"),
    ("access: anyone may set the deposit cap", STATE, "(try! (contract-call? .hq-v1 check-is-owner contract-caller))", "true", "(define-public (set-deposit-cap"),
    ("access: confirming one setting changes another", STATE, "(confirm-var-update MAX_REWARD)", "(confirm-var-update MGMT_FEE)", ""),
    ("access: the guardian's switch checks for the wrong role", STATE, "check-is-guardian", "check-is-fee-setter", "(define-public (disable-vault"),
    ("access: a function the table doesn't list", HQ, "(define-public (disable-protocol)", "(define-public (extra) (ok true))\n(define-public (disable-protocol)", ""),
]
# A harmless change that the proofs must survive.
CONTROL = ("control: a different error code", CONTROLLER, "u104002", "u104999", "")

main(CONTRACT + [CONTROL], folder="hbtc", target="Hermetica")
