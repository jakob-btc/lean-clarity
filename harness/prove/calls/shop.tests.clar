(define-private (any-call) true)
(define-read-only (invariant-true-ids (n uint)) (or (<= n (var-get last)) (is-none (map-get? makers n))))
(define-read-only (invariant-false-cheap) (< (var-get price) u11))

;; one function
(define-private (test-true-fee-by-boss (n uint)) (let ((may (is-eq contract-caller boss))) (ok (asserts! (or (is-err (set-fee n)) may) (err u1)))))
(define-private (test-false-fee-by-sender (n uint)) (begin (asserts! (is-ok (set-fee n)) (ok false)) (ok (asserts! (is-eq n u5) (err u1)))))
(define-private (test-true-fee-at-most-100 (n uint)) (begin (asserts! (is-ok (set-fee n)) (ok false)) (ok (asserts! (<= (var-get fee) u100) (err u1)))))
(define-private (test-false-fee-at-most-99 (n uint)) (begin (asserts! (is-ok (set-fee n)) (ok false)) (ok (asserts! (<= (var-get fee) u99) (err u1)))))
(define-private (test-true-lower-undone) (let ((before (var-get price))) (if (is-ok (lower)) (ok false) (ok (asserts! (is-eq before (var-get price)) (err u1))))))
(define-private (test-false-lower-fails) (ok (asserts! (is-err (lower)) (err u1))))
;; the call that aborts ends the test, so it has changed nothing
(define-private (test-true-crash (n uint)) (ok (asserts! (<= (unwrap! (crash n) (err u2)) u5) (err u1))))
(define-private (test-false-crash (n uint)) (ok (asserts! (< (unwrap! (crash n) (err u2)) u5) (err u1))))
;; but its own code must not
(define-private (test-false-own-abort (n uint)) (begin (any-call) (ok (<= (- u5 n) u5))))
(define-private (test-false-own-unwrap) (begin (any-call) (ok (> (unwrap-panic (var-get id)) u0))))
(define-read-only (left (n uint)) (- u100 n))
(define-private (test-false-helper-abort) (begin (any-call) (ok (<= (left (var-get price)) u100))))
;; twice
(define-private (test-true-paid-once (n uint)) (begin (asserts! (is-ok (pay n)) (ok false)) (ok (asserts! (is-err (pay n)) (err u1)))))
(define-private (test-true-paid-when-due (n uint)) (match (map-get? debts n) d (begin (asserts! (is-ok (pay n)) (ok false)) (ok (asserts! (>= stacks-block-height (get due d)) (err u1)))) (ok false)))
(define-private (test-false-paid-later (n uint)) (match (map-get? debts n) d (begin (asserts! (is-ok (pay n)) (ok false)) (ok (asserts! (> stacks-block-height (get due d)) (err u1)))) (ok false)))
(define-private (test-true-init-once (n uint)) (begin (asserts! (is-ok (init n)) (ok false)) (ok (asserts! (is-err (init n)) (err u1)))))
(define-private (test-false-raise-twice) (begin (asserts! (is-ok (raise)) (ok false)) (ok (asserts! (is-err (raise)) (err u1)))))

;; any function
(define-private (test-true-id-stays) (let ((before (var-get id))) (any-call) (ok (asserts! (or (is-none before) (is-eq before (var-get id))) (err u1)))))
(define-private (test-false-id-stays-none) (let ((before (var-get id))) (any-call) (ok (asserts! (is-eq before (var-get id)) (err u1)))))
;; that it stays frozen has to be a part of this, for the calls that come one after the other in `visit`
(define-private (test-true-frozen-uri) (let ((before (var-get uri))) (asserts! (var-get frozen) (ok false)) (any-call) (ok (asserts! (and (var-get frozen) (is-eq before (var-get uri))) (err u1)))))
(define-private (test-false-uri) (let ((before (var-get uri))) (any-call) (ok (asserts! (is-eq before (var-get uri)) (err u1)))))
(define-private (test-true-stays-frozen) (let ((before (var-get frozen))) (any-call) (ok (asserts! (or (not before) (var-get frozen)) (err u1)))))
(define-private (test-false-maker-stays (n uint)) (let ((before (map-get? makers n))) (any-call) (ok (asserts! (or (is-none before) (is-eq before (map-get? makers n))) (err u1)))))
(define-private (test-true-last-rises) (let ((before (var-get last))) (any-call) (ok (asserts! (<= before (var-get last)) (err u1)))))
(define-private (test-false-last-by-two) (let ((before (var-get last))) (any-call) (ok (asserts! (or (is-eq before (var-get last)) (is-eq (+ before u2) (var-get last))) (err u1)))))
;; `burn-half` takes from anyone
(define-private (test-false-holder-spends (who principal)) (let ((before (ft-get-balance coin who))) (any-call) (ok (asserts! (or (>= (ft-get-balance coin who) before) (is-eq tx-sender who)) (err u1)))))
;; `till` raises it for anyone, and `lower` is for the boss
(define-private (test-false-price-by-boss) (let ((before (var-get price))) (any-call) (ok (asserts! (or (is-eq before (var-get price)) (is-eq contract-caller boss)) (err u1)))))
(define-private (test-true-price-lowered-by-boss) (let ((before (var-get price))) (any-call) (ok (asserts! (or (<= before (var-get price)) (is-eq contract-caller boss)) (err u1)))))
;; `tip` moves STX, and so may a contract that is called
(define-private (test-false-stx) (let ((before (stx-get-balance tx-sender))) (any-call) (ok (asserts! (is-eq before (stx-get-balance tx-sender)) (err u1)))))
(define-private (test-false-stx-account) (let ((before (get unlocked (stx-account tx-sender)))) (any-call) (ok (asserts! (is-eq before (get unlocked (stx-account tx-sender))) (err u1)))))
;; while `visit` runs, the contract that it calls can call others here, and `visit` again
(define-private (test-false-one-ping) (let ((before (var-get pings))) (any-call) (ok (asserts! (<= (var-get pings) (+ before u1)) (err u1)))))
(define-private (test-false-one-thing) (let ((a (var-get id)) (b (var-get last))) (any-call) (ok (asserts! (or (is-eq a (var-get id)) (is-eq b (var-get last))) (err u1)))))
;; as may someone who has something here
(define-private (test-false-maker-gives (n uint)) (let ((before (map-get? makers n))) (any-call)
  (ok (asserts! (or (is-none before) (is-eq before (map-get? makers n)) (is-eq before (some tx-sender))) (err u1)))))
;; a test may rely on properties only if they hold
(define-private (test-false-relies) (begin (any-call) (ok (asserts! (< (var-get price) u12) (err u1)))))
;; any-call stands for one call, so these can't be told
(define-private (test-false-two) (let ((before (var-get last))) (any-call) (any-call) (ok (asserts! (<= (var-get last) (+ before u1)) (err u1)))))
(define-private (some-call) (any-call))
(define-private (test-false-hidden) (let ((before (var-get last))) (some-call) (some-call) (ok (asserts! (<= (var-get last) (+ before u1)) (err u1)))))
;; loops in a test
(define-private (add-fee (n uint) (sum uint)) (+ sum (var-get fee)))
(define-private (test-false-loop (l (list 30 uint))) (begin (any-call) (ok (asserts! (< (fold add-fee l u0) u140) (err u1)))))
