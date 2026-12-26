;; What moves is held against a limit, though no variable or balance is read.
(define-fungible-token coin)
(define-public (faucet) (ft-mint? coin u10 tx-sender))
(define-public (pay) (ft-transfer? coin u1 tx-sender current-contract))
(define-public (tip) (stx-transfer? u1 tx-sender current-contract))
