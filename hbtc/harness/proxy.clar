;; A user reaching the vault through another contract, so the signer is not the immediate caller.
(define-public (peg-out (id uint) (to { hashbytes: (buff 32), version: (buff 1) }) (max-fee uint))
  (contract-call? .vault-hbtc-v1-2 redeem-peg-out id to max-fee))
(define-public (peg-out-many (ids (list 1000 uint)) (to { hashbytes: (buff 32), version: (buff 1) }) (max-fee uint))
  (contract-call? .vault-hbtc-v1-2 redeem-peg-out-many ids to max-fee))
