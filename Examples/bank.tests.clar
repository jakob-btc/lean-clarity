(define-read-only (invariant-true-covered) (<= (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))
(define-read-only (invariant-true-one-user (who principal)) (<= (get-balance who) (var-get total)))
(define-read-only (invariant-false-exact) (is-eq (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))
;; for tests only, so it isn't deployed
(define-public (test-wipe) (ok (var-set total u1000)))
