;; A fee that only the owner can change, a day of Bitcoin blocks after asking for it, and never again once it is frozen.
(define-constant ERR_NOT_OWNER (err u400))
(define-constant ERR_FROZEN (err u401))
(define-constant ERR_NO_REQUEST (err u402))
(define-constant ERR_TOO_EARLY (err u403))
(define-constant NOTICE u144)
(define-data-var owner principal tx-sender)
(define-data-var frozen bool false)
(define-data-var fee uint u0)
(define-data-var changes uint u0)
(define-data-var next (optional { fee: uint, from: uint }) none)

(define-public (request-fee (new uint))
  (begin
    (asserts! (is-eq contract-caller (var-get owner)) ERR_NOT_OWNER)
    (ok (var-set next (some { fee: new, from: (+ burn-block-height NOTICE) })))))

(define-public (confirm-fee)
  (let ((request (unwrap! (var-get next) ERR_NO_REQUEST)))
    (asserts! (not (var-get frozen)) ERR_FROZEN)
    (asserts! (>= burn-block-height (get from request)) ERR_TOO_EARLY)
    (var-set fee (get fee request))
    (var-set changes (+ (var-get changes) u1))
    (ok (var-set next none))))

(define-public (freeze)
  (begin
    (asserts! (is-eq contract-caller (var-get owner)) ERR_NOT_OWNER)
    (ok (var-set frozen true))))
