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
;; two entries can be more than a number holds
(define-read-only (invariant-false-both-heavy) (or (not (var-get both-heavy)) (< (sum-of-weight-of) u0)))
;; the function for one entry may not write
(define-private (take (id uint)) (let ((n (default-to u0 (map-get? stock id)))) (map-delete stock id) n))
(define-private (sum-of-take) u0)
(define-read-only (invariant-true-taken) (is-eq (var-get stocked) (sum-of-take)))
(define-read-only (invariant-false-none-has-most) (not (var-get one-has-most)))
;; it takes only some of the keys
(define-read-only (code-of (k (buff 1))) (default-to u0 (map-get? codes k)))
(define-private (sum-of-code-of) u0)
(define-read-only (invariant-false-short-codes) (is-eq (var-get coded) (sum-of-code-of)))
(define-read-only (stock-of (id uint)) (default-to u0 (map-get? stock id)))
(define-private (sum-of-stock-of) u0)
;; written in another way, it isn't a sum
(define-private (sum-of-vote-of) (+ u0 u0))
(define-read-only (vote-of (who principal)) (default-to u0 (map-get? weights who)))
(define-read-only (invariant-false-not-quite) (is-eq (sum-of-vote-of) u0))
(define-read-only (as-voted (seat uint)) (if (is-some (map-get? seats seat)) (sum-of-vote-of) u0))
(define-private (sum-of-as-voted) u0)
(define-read-only (invariant-false-not-quite-inside) (is-eq (sum-of-as-voted) u0))
;; both may be the same entry
(define-read-only (invariant-true-stocked) (is-eq (var-get stocked) (sum-of-stock-of)))
(define-read-only (invariant-false-no-two-have-more) (not (var-get two-have-more)))
;; an entry that is gone no longer counts
(define-read-only (has-mark (who principal)) (if (is-some (map-get? marks who)) u1 u0))
(define-private (sum-of-has-mark) u0)
(define-read-only (invariant-false-marks-stay) (is-eq (sum-of-has-mark) (var-get marked)))
;; a sum of sums
(define-read-only (mark-and-stock (who principal)) (if (is-some (map-get? marks who)) (+ u1 (sum-of-stock-of)) u0))
(define-private (sum-of-mark-and-stock) u0)
(define-read-only (invariant-false-sum-of-sums) (is-eq (sum-of-mark-and-stock) (sum-of-has-mark)))
