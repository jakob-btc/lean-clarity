(define-data-var x uint u0)
(define-public (set-x (n uint)) (begin (asserts! (is-eq (* n u3) u370370367) (err u1)) (ok (var-set x n))))
(define-read-only (get-x) (var-get x))
