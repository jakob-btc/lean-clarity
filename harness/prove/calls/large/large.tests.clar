(define-private (any-call) true)
(define-private (sum (a uint) (b uint)) (+ a b))

;; only a sum in the test itself is in the way, also in a function of its own, before `any-call`, or as a signed number
(define-private (test-unless-put (x uint)) (let ((more (+ x u1))) (match (put x) done (if (< (var-get n) more) (ok true) (err u1)) refused (ok true))))
(define-private (test-unless-helper (x uint) (y uint)) (let ((all (sum x y))) (match (put x) done (if (<= (var-get n) all) (ok true) (err u1)) refused (ok true))))
(define-private (test-unless-any) (let ((more (+ (var-get n) u1))) (any-call) (ok (asserts! (< u0 more) (err u1)))))
(define-private (test-unless-signed (x int)) (let ((more (+ x 1))) (ok (asserts! (> more x) (err u1)))))

;; the sum is the contract's, and then it's the call that aborts
(define-private (test-true-add (x uint)) (let ((before (var-get n))) (match (add x) done (if (>= (var-get n) before) (ok true) (err u1)) refused (ok true))))

;; these fail for another reason, too
(define-private (test-false-besides (x uint)) (let ((more (+ (var-get n) x))) (match (put x) done (if (is-eq (var-get n) more) (ok true) (err u1)) refused (ok true))))
(define-private (test-false-any (x uint)) (let ((before (var-get n)) (more (+ x u1))) (any-call) (ok (asserts! (is-eq (var-get n) before) (err more)))))

;; no sum is too large here, or it always is
(define-private (test-unclear-less (x uint)) (let ((left (- (var-get n) x))) (ok (asserts! (<= left (var-get n)) (err u1)))))
(define-private (test-unclear-always) (let ((more (+ u340282366920938463463374607431768211455 (+ u1 (var-get n))))) (ok (asserts! (> more u0) (err u1)))))
;; every case that counts is too large, or it's a sum that has nothing to do with `x`
(define-private (test-unclear-discard (x uint)) (begin (asserts! (> x u0) (ok false)) (ok (asserts! (> (+ x u340282366920938463463374607431768211455) u0) (err u1)))))
(define-private (test-unclear-guard (x uint)) (begin (asserts! (> x u170141183460469231731687303715884105727) (ok false)) (ok (asserts! (> (+ u340282366920938463463374607431768211455 u1) u0) (err u1)))))
;; the number is too long to say what it is
(define-private (mix (v uint)) (bit-xor v (bit-or v u1)))
(define-private (test-unclear-long (x uint)) (let ((y (+ (mix (mix (mix (mix (mix (mix (mix (mix (mix (mix x)))))))))) u1))) (ok (asserts! (> y u0) (err u1)))))
;; one that is discarded doesn't stop the others from counting
(define-private (test-unless-discard (x uint)) (begin (asserts! (> x u0) (ok false)) (ok (asserts! (> (+ x u1) u0) (err u1)))))
