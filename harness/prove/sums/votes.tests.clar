;; only the first proposal
(define-read-only (first-vote (who principal)) (default-to u0 (map-get? votes { proposal: u1, voter: who })))
(define-private (sum-of-first-vote) u0)
(define-read-only (invariant-true-total) (is-eq (var-get total) (sum-of-first-vote)))

(define-read-only (any-vote (proposal uint) (who principal)) (default-to u0 (map-get? votes { proposal: proposal, voter: who })))
(define-private (sum-of-any-vote) u0)
(define-read-only (invariant-false-total-is-all) (is-eq (var-get total) (sum-of-any-vote)))

;; false only since the sum doesn't fit a number any more
(define-read-only (weight-of (who principal)) (default-to u0 (map-get? weights who)))
(define-private (sum-of-weight-of) u0)
(define-read-only (invariant-false-fits) (>= (sum-of-weight-of) u0))
(define-read-only (invariant-true-one-of-them (who principal)) (or (<= (weight-of who) (weight-of who)) (is-eq (sum-of-weight-of) u0)))

(define-read-only (is-taken (seat uint)) (if (is-some (map-get? seats seat)) u1 u0))
(define-private (sum-of-is-taken) u0)
(define-read-only (invariant-false-two-seats) (<= (sum-of-is-taken) u2))

(define-read-only (paid-by (who principal)) (default-to u0 (map-get? paid who)))
(define-read-only (sum-of-paid-by) u0)
(define-read-only (invariant-false-nothing-paid) (is-eq (sum-of-paid-by) u0))
;; two maps with the same key: a change in either counts
(define-read-only (held-for (who principal)) (if (is-some (map-get? on-hold who)) (paid-by who) u0))
(define-private (sum-of-held-for) u0)
(define-read-only (invariant-true-held-at-most-paid) (<= (sum-of-held-for) (sum-of-paid-by)))
(define-read-only (invariant-false-none-held) (is-eq (sum-of-held-for) u0))
;; the key is found through another map
(define-read-only (paid-in-seat (seat uint)) (match (map-get? seats seat) who (paid-by who) u0))
(define-private (sum-of-paid-in-seat) u0)
(define-read-only (invariant-false-through-a-map) (is-eq (sum-of-paid-in-seat) u0))
;; one entry counts for two arguments
(define-read-only (either (a uint) (b uint)) (if (is-some (map-get? seats a)) (if (is-some (map-get? seats b)) u1 u0) u0))
(define-private (sum-of-either) u0)
(define-read-only (invariant-false-either) (is-eq (sum-of-either) u0))
(define-read-only (either-way (a uint) (b uint)) (if (or (is-some (map-get? pairs { a: a, b: b })) (is-some (map-get? pairs { a: b, b: a }))) u1 u0))
(define-private (sum-of-either-way) u0)
(define-read-only (invariant-false-either-way) (<= (sum-of-either-way) (var-get paired)))
;; this one is about all that isn't there
(define-read-only (is-free (seat uint)) (if (is-some (map-get? seats seat)) u0 u1))
(define-private (sum-of-is-free) u0)
(define-read-only (invariant-false-none-free) (<= (sum-of-is-free) u0))
