;; A minimal token for the bank example. Anyone can mint it.
(define-constant ERR_NOT_OWNER (err u100))
(define-fungible-token coin)

(define-read-only (get-balance (who principal)) (ft-get-balance coin who))

(define-public (transfer (amount uint) (sender principal) (recipient principal))
  (begin
    (asserts! (is-eq tx-sender sender) ERR_NOT_OWNER)
    (ft-transfer? coin amount sender recipient)))

(define-public (mint (amount uint) (recipient principal)) (ft-mint? coin amount recipient))
