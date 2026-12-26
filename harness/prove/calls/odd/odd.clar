;; `once` aborts the second time.
(define-trait hook ((ping () (response bool uint))))
(define-data-var x uint u0)
(define-data-var used bool false)
(define-public (once) (begin (unwrap-panic (if (var-get used) none (some true))) (var-set used true) (var-set x u99) (ok true)))
;; the contract that is named here can move the STX of whoever calls this
(define-public (visit (h <hook>)) (contract-call? h ping))
