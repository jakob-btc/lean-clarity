(define-read-only (h) true)
(define-public (g) (ok (contract-call? .one invariant-false-n)))
