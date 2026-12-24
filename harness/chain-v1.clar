;; Clarity 1 gives the testnet address on every network
(define-public (owner-of-key (key (buff 33))) (ok (principal-of? key)))
