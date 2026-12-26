(define-private (any-call) true)
(define-private (test-false-x-stays) (let ((before (var-get x))) (any-call) (ok (asserts! (is-eq before (var-get x)) (err u1)))))
