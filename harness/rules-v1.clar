;; Deployed as Clarity 1. Names that later versions took are the contract's own.
(define-constant stacks-block-height u7)
(define-constant chain-id u8)
(define-constant current-contract u9)
(define-private (slice? (x uint)) (+ x u1))
(define-public (names) (ok { h: stacks-block-height, c: chain-id, s: current-contract, f: (slice? u1), old: (is-eq block-height block-height) }))
(define-public (inner) (ok (as-contract tx-sender)))
