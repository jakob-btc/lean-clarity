;; From Clarity 5 on, the message isn't hashed again.
(define-public (verify-r1 (message (buff 32)) (signature (buff 64)) (key (buff 33))) (ok (secp256r1-verify message signature key)))
