;; the registry isn't here, and may call set-ready
(unwrap-panic (contract-call? 'SP000000000000000000002Q6VF78.registry register))
(define-read-only (invariant-true-ready) (contract-call? .ready is-ready))
