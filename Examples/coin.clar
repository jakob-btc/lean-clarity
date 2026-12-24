;; A standard token (SIP-010) for the bank example. Anyone can mint it.
(define-constant ERR_NOT_OWNER (err u100))
(define-fungible-token coin)

(define-public (transfer (amount uint) (sender principal) (recipient principal) (memo (optional (buff 34))))
  (begin
    (asserts! (is-eq tx-sender sender) ERR_NOT_OWNER)
    (try! (ft-transfer? coin amount sender recipient))
    (match memo note (print note) 0x)
    (ok true)))

(define-read-only (get-name) (ok "Coin"))
(define-read-only (get-symbol) (ok "COIN"))
(define-read-only (get-decimals) (ok u6))
(define-read-only (get-balance (who principal)) (ok (ft-get-balance coin who)))
(define-read-only (get-total-supply) (ok (ft-get-supply coin)))
(define-read-only (get-token-uri) (ok none))

(define-public (mint (amount uint) (recipient principal)) (ft-mint? coin amount recipient))
