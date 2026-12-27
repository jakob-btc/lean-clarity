;; an outside contract that comes between these two may read this
(define-data-var p uint u1)
(define-public (set-p (n uint)) (ok (var-set p n)))
(define-read-only (get-p) (var-get p))
