(define-read-only (invariant-true-reset) (is-eq (contract-call? .gate get-stage) u0))
(define-read-only (invariant-true-cleared) (is-eq (contract-call? .gate get-before) u0))
(define-read-only (invariant-true-stx (p principal)) (<= (stx-get-balance p) stx-liquid-supply))
(define-read-only (invariant-false-tie) (<= (var-get own) u5))
