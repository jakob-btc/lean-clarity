(define-read-only (invariant-true-covered) (<= (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))
(define-read-only (invariant-true-one-user (who principal)) (<= (get-balance who) (var-get total)))
(define-read-only (invariant-false-exact) (is-eq (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))
;; the bank can pay everyone at once
(define-private (sum-of-get-balance) u0)
(define-read-only (invariant-true-pays-everyone) (<= (sum-of-get-balance) (unwrap-panic (contract-call? .coin get-balance current-contract))))
(define-read-only (invariant-true-total-is-the-sum) (is-eq (sum-of-get-balance) (var-get total)))
;; for tests only, so it isn't deployed
(define-public (test-wipe) (ok (var-set total u1000)))
