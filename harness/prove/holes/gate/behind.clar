;; so this can never be deployed
(define-data-var n uint u0)
(is-ok (contract-call? 'SP000000000000000000002Q6VF78.oracle ping))
(unwrap-panic (contract-call? .gate get-flag))
(define-read-only (invariant-false-n) (is-eq (var-get n) u0))
(define-read-only (invariant-true-flag) (is-some (contract-call? .gate get-flag)))
