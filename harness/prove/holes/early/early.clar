;; it can be deployed, but not at the height at which the model begins
(define-data-var start uint (- burn-block-height u5000))
(define-read-only (invariant-true-started) (<= (var-get start) burn-block-height))
