;; The contract that is named in `visit-as` acts as this one.
(define-trait hook ((ping () (response bool uint))))
(define-data-var z uint u0)
(define-data-var w uint u0)
(define-public (visit-as (h <hook>)) (as-contract (contract-call? h ping)))
(define-public (set-z (n uint)) (begin (asserts! (is-eq tx-sender (as-contract tx-sender)) (err u1)) (ok (var-set z n))))
(define-public (set-w (n uint)) (ok (var-set w n)))
