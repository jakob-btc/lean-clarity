(define-private (any-call) true)
(define-private (test-false-other) (let ((before (var-get x))) (any-call) (contract-call? .other one) (ok (asserts! (is-eq before (var-get x)) (err u1)))))
(define-private (test-false-stx) (let ((before (stx-get-balance tx-sender))) (any-call) (ok (asserts! (is-eq before (stx-get-balance tx-sender)) (err u1)))))
(define-private (test-false-stx-of-contract) (let ((before (stx-get-balance current-contract))) (any-call) (ok (asserts! (is-eq before (stx-get-balance current-contract)) (err u1)))))
