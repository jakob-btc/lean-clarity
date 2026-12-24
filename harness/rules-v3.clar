;; Deployed as Clarity 3.
(define-constant current-contract u9)
(define-public (names) (ok { h: stacks-block-height, t: tenure-height, s: current-contract, i: (as-contract tx-sender), e: (element-at? (list u4) u0) }))
