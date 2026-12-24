;; What contracts from before Clarity 4 use: this one is deployed as Clarity 2.
(define-constant OWNER tx-sender)
(define-constant ME (as-contract tx-sender))
(define-constant ERR (err u401))
(define-data-var n uint u0)
(define-map seen principal (tuple (height uint) (count uint)))

(define-public (pay-out (a uint) (to principal)) (as-contract (stx-transfer? a tx-sender to)))
(define-public (owner-only (v uint)) (begin (asserts! (is-eq tx-sender OWNER) ERR) (ok (var-set n v))))
(define-public (as-who) (ok { me: ME, out: tx-sender, in: (as-contract { s: tx-sender, c: contract-caller }), nested: (as-contract (contract-call? .probe-callee who)) }))
;; as-contract keeps what its body changed, whatever its value
(define-public (kept (v uint)) (begin (is-err (as-contract (if (is-eq (var-set n v) false) (ok u0) (err u5)))) (ok (var-get n))))
(define-public (old-names (xs (list 5 uint)) (i uint)) (ok { at: (element-at xs i), idx: (index-of xs i), h: block-height, b: burn-block-height }))
(define-public (note)
  (let ((old (default-to (tuple (height u0) (count u0)) (map-get? seen tx-sender))))
    (map-set seen tx-sender (merge old (tuple (height block-height) (count (+ u1 (get count old))))))
    (ok (map-get? seen tx-sender))))
