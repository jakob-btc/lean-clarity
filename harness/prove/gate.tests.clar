(define-read-only (invariant-false-closed) (is-eq (var-get open) u0))
(define-read-only (invariant-false-closed-as) (is-eq (var-get open-as) u0))
(define-read-only (invariant-false-not-late) (is-eq (var-get late) u0))
(define-read-only (invariant-false-never-9) (not (is-eq (var-get stage) u9)))
(define-read-only (invariant-false-not-copied) (is-eq (var-get copied) u0))
;; .user has one of this name, too
(define-read-only (invariant-false-tie) (is-eq (var-get ticks) u0))
