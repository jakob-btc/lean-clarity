;; it can never be deployed: nothing is minted for u0
(define-fungible-token coin)
(define-data-var n uint u0)
(unwrap-panic (ft-mint? coin u0 tx-sender))
(define-read-only (invariant-false-n) (is-eq (var-get n) u5))
