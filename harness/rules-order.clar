;; A function may be named like a definition. `f` still needs `y`, so `y` is set before the call to `var-set`.
(define-data-var x uint u0)
(define-public (f) (ok (define-z)))
(var-set x u1)
(define-private (define-z) (var-get y))
(define-data-var y uint (var-get x))
