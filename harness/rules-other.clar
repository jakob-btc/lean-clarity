(define-data-var n uint u0)
(define-public (poke (a uint)) (begin (var-set n (+ (var-get n) a)) (if (> a u5) (err a) (ok (var-get n)))))
