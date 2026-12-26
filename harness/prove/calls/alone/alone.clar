;; What only the caller can do, in a project that calls nothing from outside.
(define-map keys uint principal)
(define-data-var paused bool false)
(define-public (take (n uint)) (begin (asserts! (is-none (map-get? keys n)) (err u1)) (ok (map-set keys n tx-sender))))
(define-private (hand (n uint) (to principal)) (if (is-eq (some tx-sender) (map-get? keys n)) (begin (map-set keys n to) to) to))
(define-public (hand-all (l (list 100 uint)) (to principal)) (ok (fold hand l to)))

;; a vault: shares are worth what is in it
(define-fungible-token share)
(define-data-var assets uint u0)
(define-read-only (price) (if (and (> (var-get assets) u0) (> (ft-get-supply share) u0)) (/ (* (var-get assets) u100000000) (ft-get-supply share)) u100000000))
(define-public (join (amount uint)) (let ((p (price)))
  (asserts! (> p u0) (err u5)) (try! (ft-mint? share (/ (* amount u100000000) p) tx-sender)) (ok (var-set assets (+ (var-get assets) amount)))))
;; one share too many
(define-public (join-more (amount uint)) (let ((p (price)))
  (asserts! (and (> p u0) (> amount u0)) (err u5)) (try! (ft-mint? share (+ (/ (* amount u100000000) p) u1) tx-sender)) (ok (var-set assets (+ (var-get assets) amount)))))
(define-public (leave (n uint)) (let ((p (price)))
  (try! (ft-burn? share n tx-sender)) (asserts! (> (var-get assets) (/ (* n p) u100000000)) (err u6)) (ok (var-set assets (- (var-get assets) (/ (* n p) u100000000))))))
;; rounded up
(define-public (leave-more (n uint)) (let ((p (price)) (worth (+ (/ (* n p) u100000000) u1)))
  (try! (ft-burn? share n tx-sender)) (asserts! (and (> (ft-get-supply share) u0) (> (var-get assets) worth)) (err u6)) (ok (var-set assets (- (var-get assets) worth)))))
