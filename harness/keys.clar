;; Signatures, up to Clarity 4.
(define-data-var looked uint u0)
(define-private (look (key (buff 33))) (begin (var-set looked (+ (var-get looked) u1)) key))
;; a short message aborts before the signature is evaluated
(define-public (recover-first (m (buff 32)) (s (optional (buff 65)))) (ok (secp256k1-recover? m (unwrap! s (ok (err u99))))))
(define-public (recover (message (buff 32)) (signature (buff 65))) (ok (secp256k1-recover? message signature)))
;; the VM doesn't look at the key if the signature is malformed
(define-public (verify (message (buff 32)) (signature (buff 65)) (key (buff 33))) (ok (secp256k1-verify message signature (look key))))
(define-public (verify-r1 (message (buff 32)) (signature (buff 64)) (key (buff 33))) (ok (secp256r1-verify message signature (look key))))
(define-public (verify-twice (message (buff 32)) (signature (buff 65)) (key (buff 33)))
  (ok (secp256k1-verify message signature (if (secp256k1-verify message signature key) key (look key)))))
(define-public (owner-of-key (key (buff 33))) (ok (principal-of? key)))
