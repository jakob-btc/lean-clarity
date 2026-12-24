;; The ways a contract passed as a trait reaches a call. `harness/traits.mjs` makes the contracts that are passed.
(define-trait t ((go (uint) (response uint uint)) (pay (uint) (response bool uint))))
(use-trait far .traits-other.t)
(define-data-var n uint u0)
(define-private (inner (x <t>) (a uint)) (contract-call? x go a))
(define-private (step (x <t>) (sum uint)) (+ sum (unwrap-panic (contract-call? x go u1))))
(define-public (plain (x <t>)) (begin (var-set n (+ (var-get n) u1)) (contract-call? x go (var-get n))))
(define-public (defined-elsewhere (x <far>)) (contract-call? x go u1))
(define-public (bound (x <t>)) (let ((y x)) (contract-call? y go u1)))
(define-public (through (x <t>)) (inner x u1))
(define-public (first (xs (list 2 <t>))) (let ((y (unwrap! (element-at? xs u0) (err u8)))) (contract-call? y go u1)))
(define-public (each (xs (list 2 <t>))) (ok (fold step xs u0)))
(define-public (matched (x (optional <t>))) (match x y (contract-call? y go u1) (err u7)))
(define-public (field (x { t: <t> })) (let ((y (get t x))) (contract-call? y go u1)))
;; the arguments come first
(define-public (asked (x <t>) (d uint)) (contract-call? x go (/ u1 d)))
;; an allowance that is exceeded counts before an abort, also of the check of the result
(define-public (limited (x <t>) (limit uint) (a uint)) (as-contract? ((with-stx limit)) (try! (contract-call? x pay a))))
;; a trait whose result is a contract passed as one
(define-trait echo ((back (<t>) (response <t> uint))))
(define-public (echoed (x <echo>) (y <t>)) (begin (try! (contract-call? x back y)) (ok true)))
;; the same, when something has moved before a contract that doesn't fit is found
(define-public (moved (x <t>) (limit uint)) (as-contract? ((with-stx limit)) (try! (stx-transfer? u1 tx-sender .pal)) (try! (contract-call? x pay u1))))
(define-public (go (a uint)) (ok a))
(define-public (fund (a uint)) (stx-transfer? a tx-sender current-contract))
