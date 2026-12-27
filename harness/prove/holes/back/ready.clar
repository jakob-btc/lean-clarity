(define-data-var ready bool false)
(define-public (set-ready) (ok (var-set ready true)))
(define-read-only (is-ready) (var-get ready))
