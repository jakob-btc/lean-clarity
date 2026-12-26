(define-read-only (held) (ft-get-balance coin current-contract))

(define-read-only (open-claim (id uint)) (match (map-get? claims id) c (get amount c) u0))
(define-private (sum-of-open-claim) u0)
(define-read-only (invariant-true-pays-all-claims) (<= (sum-of-open-claim) (held)))
(define-read-only (invariant-true-owed-is-the-sum) (is-eq (var-get owed) (sum-of-open-claim)))
(define-read-only (invariant-true-pays-each) (<= (open-claim (var-get last)) (held)))
(define-read-only (invariant-false-owes-less) (< (sum-of-open-claim) (+ (held) (var-get owed))))
(define-read-only (invariant-false-few-claims) (<= (sum-of-open-claim) u1000))
(define-read-only (invariant-false-last-is-all) (is-eq (sum-of-open-claim) (open-claim (var-get last))))

;; how many there are
(define-private (is-open (id uint)) (if (is-some (map-get? claims id)) u1 u0))
(define-private (sum-of-is-open) u0)
(define-read-only (invariant-true-no-more-than-ids) (<= (sum-of-is-open) (var-get last)))
(define-read-only (invariant-false-all-ids-open) (is-eq (sum-of-is-open) (var-get last)))

(define-read-only (tip-of (who principal)) (default-to u0 (map-get? tips who)))
(define-private (sum-of-tip-of) u0)
(define-read-only (invariant-false-pays-tips) (<= (sum-of-tip-of) (held)))

;; these are no sums, and nothing can be said
(define-read-only (always-one (id uint)) (+ (open-claim id) u1))
(define-private (sum-of-always-one) u0)
(define-read-only (invariant-false-endless) (is-eq (sum-of-always-one) u0))
(define-read-only (by-owed (id uint)) (if (is-some (map-get? claims id)) (var-get owed) u0))
(define-private (sum-of-by-owed) u0)
(define-read-only (invariant-false-by-owed) (is-eq (sum-of-by-owed) u0))
(define-read-only (same-for-all (id uint) (other uint)) (open-claim id))
(define-private (sum-of-same-for-all) u0)
(define-read-only (invariant-false-same-for-all) (is-eq (sum-of-same-for-all) u0))
(define-read-only (hashed (id uint)) (open-claim (mod id u5)))
(define-private (sum-of-hashed) u0)
(define-read-only (invariant-false-hashed) (is-eq (sum-of-hashed) u0))
(define-private (sum-of-nothing-there) u0)
(define-read-only (invariant-false-nothing-there) (is-eq (sum-of-nothing-there) u0))
(define-private (test-false-sum-in-a-test (amount uint)) (if (is-ok (claim amount)) (if (is-eq (sum-of-open-claim) u0) (ok true) (err u1)) (ok false)))

;; two claims together, which may be the same one
(define-read-only (invariant-false-pays-any-two (a uint) (b uint)) (<= (+ (open-claim a) (open-claim b)) (held)))
