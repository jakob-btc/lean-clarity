;; Holds coins against claims, which are paid out later. Whether it can pay all of them together is a question about a sum.
(define-fungible-token coin)
(define-map claims uint { owner: principal, amount: uint })
(define-map tips principal uint)
(define-data-var last uint u0)
(define-data-var owed uint u0)

(define-public (faucet (amount uint)) (ft-mint? coin amount tx-sender))

(define-public (claim (amount uint))
  (let ((id (+ (var-get last) u1)))
    (try! (ft-transfer? coin amount tx-sender current-contract))
    (map-set claims id { owner: tx-sender, amount: amount })
    (var-set owed (+ (var-get owed) amount))
    (var-set last id)
    (ok id)))

(define-public (pay (id uint))
  (let ((c (unwrap! (map-get? claims id) (err u1))))
    (map-delete claims id)
    (var-set owed (- (var-get owed) (get amount c)))
    (as-contract? ((with-ft current-contract "coin" (get amount c)))
      (try! (ft-transfer? coin (get amount c) current-contract (get owner c))))))

(define-public (split (id uint) (part uint))
  (let ((c (unwrap! (map-get? claims id) (err u1))) (new (+ (var-get last) u1)))
    (asserts! (and (is-eq tx-sender (get owner c)) (<= part (get amount c))) (err u2))
    (map-set claims id (merge c { amount: (- (get amount c) part) }))
    (map-set claims new (merge c { amount: part }))
    (var-set last new)
    (ok new)))

;; moves the amount of one claim to another, which may be the same
(define-public (join (from uint) (to uint))
  (let ((a (unwrap! (map-get? claims from) (err u1))))
    (map-delete claims from)
    (let ((b (unwrap! (map-get? claims to) (err u1))))
      (ok (map-set claims to (merge b { amount: (+ (get amount a) (get amount b)) }))))))

;; pays one after the other
(define-private (pay-one (id uint) (done uint)) (match (pay id) x (+ done u1) e done))
(define-public (pay-all (ids (list 20 uint))) (ok (fold pay-one ids u0)))

;; a tip is recorded, but nothing is paid in for it once there is one
(define-public (tip (to principal) (amount uint))
  (begin
    (if (is-none (map-get? tips to)) (try! (ft-transfer? coin amount tx-sender current-contract)) true)
    (ok (map-set tips to amount))))
