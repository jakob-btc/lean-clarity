;; A fee is asked for first and confirmed later. That it stays below its limit depends on what may be asked for.
(define-constant owner tx-sender)
(define-data-var fee uint u10)
(define-data-var late-fee uint u10)
(define-data-var cap uint u500)
(define-data-var used uint u0)
(define-map requests (string-ascii 8) { value: (optional uint), ts: uint })

(define-private (request (kind (string-ascii 8)) (value uint))
  (ok (map-set requests kind { value: (some value), ts: stacks-block-time })))
(define-private (confirm (kind (string-ascii 8)))
  (let ((r (unwrap! (map-get? requests kind) (err u2))))
    (asserts! (>= stacks-block-time (+ (get ts r) u86400)) (err u3))
    (map-delete requests kind)
    (ok (unwrap! (get value r) (err u4)))))

(define-public (request-fee (value uint))
  (begin
    (asserts! (is-eq tx-sender owner) (err u1))
    (asserts! (<= value u100) (err u5))
    (request "fee" value)))
(define-public (confirm-fee) (ok (var-set fee (try! (confirm "fee")))))
;; the limit is forgotten when nothing was asked for yet
(define-public (request-late-fee (value uint))
  (begin
    (asserts! (is-eq tx-sender owner) (err u1))
    (asserts! (or (<= value u100) (is-none (map-get? requests "late"))) (err u5))
    (request "late" value)))
(define-public (confirm-late-fee) (ok (var-set late-fee (try! (confirm "late")))))

;; the cap only goes down
(define-public (lower-cap (to uint))
  (begin
    (asserts! (and (is-eq tx-sender owner) (< to (var-get cap)) (<= (var-get used) to)) (err u1))
    (ok (var-set cap to))))
(define-public (use)
  (begin
    (asserts! (< (var-get used) (var-get cap)) (err u6))
    (ok (var-set used (+ (var-get used) u1)))))
