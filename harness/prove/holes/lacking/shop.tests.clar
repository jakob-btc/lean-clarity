(define-private (any-call) true)
(define-private (test-false-price-stays) (let ((before (price))) (any-call) (ok (asserts! (is-eq before (price)) (err u1)))))
