(define-read-only (invariant-false-x-small) (or (is-eq (var-get y) u1) (< (mixed-x) u5)))
(define-read-only (invariant-false-early) (or (not (var-get armed)) (< (mixed-height) u1000000)))
(define-private (any-call) true)
(define-private (test-false-x-stays) (let ((before (mixed-x))) (any-call) (ok (asserts! (is-eq before (mixed-x)) (err u1)))))
