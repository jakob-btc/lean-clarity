(define-private (any-call) true)
(define-private (test-false-moves-nothing) (ok (asserts! (is-ok (restrict-assets? tx-sender () (any-call))) (err u1))))
(define-private (test-false-pays-nothing) (ok (asserts! (is-ok (restrict-assets? tx-sender () (try! (pay)))) (err u1))))
