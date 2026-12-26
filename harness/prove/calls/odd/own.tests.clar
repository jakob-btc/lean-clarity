(define-private (any-call) true)
(define-private (test-false-keeps-stx) (let ((before (stx-get-balance (as-contract tx-sender)))) (any-call) (ok (asserts! (>= (stx-get-balance (as-contract tx-sender)) before) (err u1)))))
;; whose call is that?
(define-private (test-false-as-contract) (let ((before (var-get w))) (as-contract (any-call)) (ok (asserts! (is-eq before (var-get w)) (err u1)))))
(define-private (test-unclear-as-contract) (let ((before (var-get z))) (as-contract (any-call)) (ok (asserts! (is-eq before (var-get z)) (err u1)))))
