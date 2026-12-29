;; What a test says when its own numbers may be too large
(define-data-var n uint u0)
(define-public (add (x uint)) (begin (var-set n (+ (var-get n) x)) (if (is-eq x u99) (err u9) (ok x))))
(define-public (put (x uint)) (begin (var-set n x) (if (is-eq x u99) (err u9) (ok x))))
