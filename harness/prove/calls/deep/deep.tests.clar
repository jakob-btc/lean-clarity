;; `take` never looks at the deadline. Breaking this takes a token that the project doesn't have, and a day.
(define-private (test-false-no-late-deal (token <token-trait>) (id uint))
  (let ((deal (map-get? deals id)))
    (match (take token id)
      done (if (> stacks-block-height (default-to u0 (get until deal))) (err u1) (ok true))
      refused (ok true))))

;; The permission for one item stays.
(define-private (test-false-nobody-left (helper principal) (id uint))
  (if (and (is-eq (map-get? items id) (some tx-sender)) (not (is-eq helper tx-sender)) (is-ok (allow-all helper false)))
    (if (may-use helper id) (err u1) (ok true))
    (ok true)))

;; Only a listed token can be offered.
(define-private (test-true-only-listed (token <token-trait>) (amount uint) (price uint))
  (let ((known (default-to false (map-get? listed (contract-of token)))))
    (match (offer token amount price)
      id (if known (ok true) (err u1))
      refused (ok true))))

;; A token on the list may have any number of decimals above 6, and one may be there.
(define-read-only (invariant-false-none-listed (token principal))
  (is-none (map-get? listed token)))

(define-read-only (invariant-true-a-price (id uint))
  (match (map-get? deals id) deal (> (get price deal) u0) true))
