(define-public (taken (x (buff 1))) (ok (len x)))

;; Tuples with different fields: the VM leaves the value of `default-to`, `if` and a function as it is
(define-map stakes uint { a: uint, more: uint })
(map-set stakes u1 { a: u5, more: u6 })
(define-read-only (stake-of (i uint)) (default-to { a: u0 } (map-get? stakes i)))
(define-public (stake-in (i uint)) (ok (stake-of i)))
(define-public (stake-out (i uint)) (begin (asserts! (is-eq i u1) (ok { a: u2 })) (ok { a: i, more: u1 })))
