;; What only .user may do. Most of the properties are false, but only after more calls or blocks than are tried at random.
(define-data-var open uint u0)
(define-data-var ticks uint u0)
(define-data-var late uint u0)
(define-data-var stage uint u7)

(define-public (tick) (ok (var-set ticks (+ (var-get ticks) u1))))
;; .user calls this if it is given as the hook
(define-public (run (x uint))
  (begin
    (asserts! (is-eq contract-caller .user) (err u1))
    (asserts! (>= (var-get ticks) u20) (err u2))
    (ok (var-set open x))))
;; the same, and .user acts as itself
(define-data-var open-as uint u0)
(define-public (run-as (x uint))
  (begin
    (asserts! (and (is-eq contract-caller .user) (is-eq tx-sender .user)) (err u1))
    (asserts! (>= (var-get ticks) u20) (err u2))
    (ok (var-set open-as x))))
;; .user calls this when it is deployed late
(define-public (set-late (x uint)) (begin (asserts! (is-eq contract-caller .user) (err u1)) (ok (var-set late x))))

;; .user calls this in a loop when it is deployed late, and clears `before` only then
(define-data-var before uint u5)
(define-data-var copied uint u0)
(define-data-var rounds (list 5 uint) (list u1))
(define-read-only (get-rounds) (var-get rounds))
(define-read-only (get-before) (var-get before))
(define-public (copy) (begin (asserts! (is-eq contract-caller .user) (err u1)) (ok (var-set copied (var-get before)))))
(define-public (clear) (begin (asserts! (is-eq contract-caller .user) (err u1)) (ok (var-set before u0))))
;; .user resets this when it is deployed, but it can get to 9 before
(define-read-only (get-stage) (var-get stage))
(define-public (climb) (ok (if (is-eq (var-get stage) u7) (var-set stage u8) (if (is-eq (var-get stage) u8) (var-set stage u9) true))))
(define-public (reset) (ok (var-set stage u0)))
