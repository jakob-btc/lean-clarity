;; A fee that only the owner can set.
(define-constant ERR_NOT_OWNER (err u300))
(define-data-var owner principal tx-sender)
(define-data-var fee uint u0)

(define-read-only (check-is-owner (who principal))
  (ok (asserts! (is-eq who (var-get owner)) ERR_NOT_OWNER)))

(define-public (set-fee (new uint))
  (begin
    (try! (check-is-owner contract-caller))
    (ok (var-set fee new))))
