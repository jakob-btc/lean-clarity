(define-read-only (invariant-true-started) (<= (var-get started) block-height))
(define-public (test-set (n uint)) (ok (var-set started n)))
