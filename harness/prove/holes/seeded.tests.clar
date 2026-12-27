(define-read-only (invariant-false-small-claims (id uint)) (<= (default-to u0 (map-get? claims id)) u100))
(define-read-only (invariant-false-nothing-seeded) (is-eq (var-get most) u0))
