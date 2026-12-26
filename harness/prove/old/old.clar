;; A sale that is asked for first and starts later. The start lies in the past only since what is asked for does.
(define-data-var asked uint u0)
(define-data-var started uint u0)
(define-public (ask) (ok (var-set asked block-height)))
(define-public (start) (ok (var-set started (var-get asked))))
