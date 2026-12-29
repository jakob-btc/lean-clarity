;; Values longer than their declared type. The type checker lets one through: it takes `first-of` to give one byte,
;; but a fold over an empty list gives its start, which has four.
(define-data-var v (buff 1) 0x00)
(define-map m (buff 1) (buff 1))
(define-map t { k: (buff 1) } { a: uint, b: (optional (buff 1)) })
(define-non-fungible-token n (buff 1))

(define-private (first-of (b (buff 4)) (acc (buff 4))) 0x01)
(define-private (long (l (list 2 (buff 4)))) (fold first-of l 0x01020304))

(define-public (var-put (l (list 2 (buff 4)))) (ok (var-set v (long l))))
(define-public (map-put-key (l (list 2 (buff 4)))) (ok (map-set m (long l) 0x00)))
(define-public (map-put-value (l (list 2 (buff 4)))) (ok (map-set m 0x01 (long l))))
(define-public (map-new-key (l (list 2 (buff 4)))) (ok (map-insert m (long l) 0x00)))
(define-public (map-new-value (l (list 2 (buff 4)))) (ok (map-insert m 0x01 (long l))))
(define-public (map-read (l (list 2 (buff 4)))) (ok (map-get? m (long l))))
(define-public (map-drop (l (list 2 (buff 4)))) (ok (map-delete m (long l))))
(define-public (tuple-key (l (list 2 (buff 4)))) (ok (map-set t { k: (long l) } { a: u1, b: none })))
(define-public (tuple-value (l (list 2 (buff 4)))) (ok (map-set t { k: 0x01 } { a: u1, b: (some (long l)) })))

(define-public (nft-new (l (list 2 (buff 4)))) (nft-mint? n (long l) tx-sender))
(define-public (nft-send (l (list 2 (buff 4)))) (nft-transfer? n (long l) tx-sender current-contract))
(define-public (nft-drop (l (list 2 (buff 4)))) (nft-burn? n (long l) tx-sender))
(define-public (nft-whose (l (list 2 (buff 4)))) (ok (nft-get-owner? n (long l))))

(define-read-only (owner-of (i (buff 1))) (nft-get-owner? n i))

;; The arguments of each kind of call
(define-private (own (b (buff 1))) (len b))
(define-private (both (b (buff 1)) (acc uint)) (+ (len b) acc))
(define-private (short (b (buff 1))) (is-eq (len b) u1))
(define-read-only (seen (b (buff 1))) (len b))
(define-public (taken (b (buff 1))) (ok (len b)))
(define-public (to-private (l (list 2 (buff 4)))) (ok (own (long l))))
(define-public (to-read-only (l (list 2 (buff 4)))) (ok (seen (long l))))
(define-public (to-public (l (list 2 (buff 4)))) (taken (long l)))
(define-public (to-other (l (list 2 (buff 4)))) (contract-call? .types-other taken (long l)))
(define-public (to-fold (l (list 2 (buff 4)))) (ok (fold both (list (long l)) u0)))
(define-public (to-map (l (list 2 (buff 4)))) (ok (map own (list (long l)))))
(define-public (to-filter (l (list 2 (buff 4)))) (ok (len (filter short (list (long l))))))

;; The VM counts what `filter` returns as a list of up to four, yet it takes one that fits as an argument
(define-private (first-item (x (buff 4)) (acc (list 4 uint))) (list u1))
(define-private (is-one (i uint)) (is-eq i u1))
(define-private (few (x (list 1 uint))) (len x))
(define-public (to-few (l (list 2 (buff 4)))) (ok (few (fold first-item l (filter is-one (list u1 u2 u3 u4))))))
(define-public (to-too-few (l (list 2 (buff 4)))) (ok (few (fold first-item l (list u1 u2)))))

;; Nothing checks these
(define-public (no-let (l (list 2 (buff 4)))) (let ((x (long l))) (ok (len x))))
(define-public (no-list (l (list 2 (buff 4)))) (ok (len (list (long l) (long l)))))

;; Results with different fields, from here and from another contract
(define-private (own-stake (i uint)) (if (is-eq i u1) { a: i } { a: i, b: i }))
(define-public (different (l (list 2 (buff 4)))) (ok (own-stake (len l))))
(define-public (different-read (l (list 2 (buff 4)))) (ok (contract-call? .types-other stake-of (len l))))
(define-public (different-in (l (list 2 (buff 4)))) (contract-call? .types-other stake-in (len l)))
(define-public (different-out (l (list 2 (buff 4)))) (contract-call? .types-other stake-out (len l)))
(define-public (different-field (l (list 2 (buff 4)))) (ok (get a (contract-call? .types-other stake-of (len l)))))
