;; It has a function of that name, too, which does nothing.
(define-private (any-call) true)
(define-read-only (one) (begin (any-call) u1))
