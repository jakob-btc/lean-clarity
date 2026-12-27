;; terms that are too long to be written out
(define-data-var x uint u0)
(define-data-var y uint u0)
(define-data-var armed bool false)
(define-public (set-x (n uint)) (begin (asserts! (is-eq (* n u3) u370370367) (err u1)) (ok (var-set x n))))
(define-read-only (mixed-x) (let ((a (bit-or (var-get x) (var-get x))) (b (bit-or a a)) (c (bit-or b b)) (d (bit-or c c)) (e (bit-or d d)) (f (bit-or e e)) (g (bit-or f f)) (h (bit-or g g))) (bit-or h h)))
(define-read-only (mixed-height) (let ((a (bit-or stacks-block-height stacks-block-height)) (b (bit-or a a)) (c (bit-or b b)) (d (bit-or c c)) (e (bit-or d d)) (f (bit-or e e)) (g (bit-or f f)) (h (bit-or g g))) (bit-or h h)))
(define-public (arm) (begin (asserts! (< (mixed-height) u1000000) (err u1)) (ok (var-set armed true))))
