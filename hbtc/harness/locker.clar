;; Harness only. Takes the address of sBTC's signer contract, which this simulated chain lacks, to lock tokens.
(define-public (lock (amount uint) (owner principal)) (contract-call? .sbtc-token protocol-lock amount owner 0x00))
