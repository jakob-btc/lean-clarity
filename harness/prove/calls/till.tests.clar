(define-private (any-call) true)
(define-private (test-false-opened) (let ((before (var-get opened))) (any-call) (ok (asserts! (is-eq before (var-get opened)) (err u1)))))
(define-private (test-true-opened-rises) (let ((before (var-get opened))) (any-call) (ok (asserts! (<= before (var-get opened)) (err u1)))))
;; each round of a loop keeps to this, but not all together
(define-private (test-false-opened-by-one (n uint)) (let ((before (var-get opened))) (any-call) (ok (asserts! (<= (var-get opened) (+ before u1000000)) (err u1)))))
;; who has a key can hand it on. That can also be the contract that `visit` in `shop` calls, whoever called that
(define-private (test-false-key-from-holder (n uint)) (let ((before (map-get? keys n))) (any-call)
  (ok (asserts! (or (is-none before) (is-eq before (map-get? keys n)) (is-eq before (some tx-sender))) (err u1)))))
(define-private (test-false-key-stays (n uint)) (let ((before (map-get? keys n))) (any-call) (ok (asserts! (or (is-none before) (is-eq before (map-get? keys n))) (err u1)))))
(define-private (test-false-price-stays) (let ((before (contract-call? .shop get-price))) (any-call) (ok (asserts! (is-eq before (contract-call? .shop get-price)) (err u1)))))
