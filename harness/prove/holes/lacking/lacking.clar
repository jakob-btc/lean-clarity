;; deployment needs a contract that isn't here
(define-data-var ready bool false)
(begin (is-ok (contract-call? 'SP000000000000000000002Q6VF78.registry register)) (var-set ready true))
(define-read-only (invariant-true-ready) (var-get ready))
