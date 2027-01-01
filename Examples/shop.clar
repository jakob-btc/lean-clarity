;; A shop that takes any token that its buyer names.
(define-trait token ((transfer (uint principal principal (optional (buff 34))) (response bool uint))))

(define-constant ERR_CLOSED (err u1))
(define-constant ERR_NOT_ADMIN (err u2))
(define-constant ERR_NOT_OWNER (err u3))
(define-constant ERR_NO_SALE (err u4))

(define-data-var owner principal tx-sender)
(define-data-var open bool true)
(define-map admins principal { active: bool })
(define-map sales { buyer: principal, coin: principal } uint)

(define-read-only (get-admin (who principal))
  (default-to { active: false } (map-get? admins who)))

(define-public (set-open (on bool))
  (begin
    (asserts! (get active (get-admin tx-sender)) ERR_NOT_ADMIN)
    (ok (var-set open on))))

(define-public (buy (coin <token>) (price uint))
  (begin
    (asserts! (var-get open) ERR_CLOSED)
    (try! (contract-call? coin transfer price tx-sender (var-get owner) none))
    (ok (map-set sales { buyer: tx-sender, coin: (contract-of coin) } price))))

;; The owner pays a sale back. The check comes after the payment, which is undone if it fails.
(define-public (refund (coin <token>) (buyer principal))
  (let ((sale { buyer: buyer, coin: (contract-of coin) })
        (paid (unwrap! (map-get? sales sale) ERR_NO_SALE)))
    (try! (contract-call? coin transfer paid tx-sender buyer none))
    (asserts! (is-eq tx-sender (var-get owner)) ERR_NOT_OWNER)
    (ok (map-delete sales sale))))
