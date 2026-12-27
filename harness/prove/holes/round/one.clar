;; each needs the other to be deployed first
(define-data-var n uint u0)
(define-public (f) (contract-call? .two g))
(define-read-only (invariant-false-n) (is-eq (var-get n) u5))
