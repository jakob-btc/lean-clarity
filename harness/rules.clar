;; Rules that a reader wouldn't guess: what the VM evaluates though it doesn't need to, which checks it makes while it runs, and
;; how it deploys. One function per rule.
(define-trait poker ((poke (uint) (response uint uint))))

;; deployment: `peek` refers to `late`, so `late` is set before the call to `var-set` runs
(define-data-var early uint u0)
(define-read-only (peek) (var-get late))
(var-set early u2)
(define-data-var late uint (var-get early))
(define-data-var n uint u0)
(define-fungible-token t)

(define-constant OTHER .rules-other)
(define-constant FACE u"\u{1f600}\u{e9}")

(define-public (deployed) (ok { early: (var-get early), late: (peek), face: FACE }))

;; the fallbacks of `unwrap!`, `unwrap-err!` and `default-to` always run; those of `asserts!`, `and` and `or` only when needed
(define-public (eager-unwrap (v (optional uint)) (d uint)) (ok (unwrap! v (err (/ u10 d)))))
(define-public (eager-unwrap-err (v (response uint uint)) (d uint)) (ok (unwrap-err! v (err (/ u10 d)))))
(define-public (lazy-asserts (b bool) (d uint)) (begin (asserts! b (err (/ u10 d))) (ok u0)))
(define-public (eager-default (v (optional uint)) (d uint)) (ok (default-to (/ u10 d) v)))
(define-public (lazy-logic (b bool) (d uint)) (ok { a: (and b (is-eq (/ u10 d) u10)), o: (or b (is-eq (/ u10 d) u10)) }))
(define-public (order (a uint) (b uint)) (ok (- (begin (var-set n a) (var-get n)) (begin (var-set n b) (var-get n)))))

;; a contract can't call itself, though it finds out only after the arguments
(define-public (poke (a uint)) (begin (var-set n a) (ok a)))
(define-public (run (x <poker>) (d uint)) (contract-call? x poke (/ u10 d)))
(define-public (run-constant (a uint)) (contract-call? OTHER poke a))
(define-public (which (x <poker>)) (ok (is-eq (contract-of x) OTHER)))

;; tokens moved in one transaction are added up, and may not pass 128 bits
(define-public (around (times uint) (last bool) (to principal))
  (let ((big (pow u2 u127)) (me tx-sender))
    (try! (ft-mint? t big me))
    (if (> times u0) (try! (ft-transfer? t big me to)) true)
    (if (> times u1) (try! (ft-transfer? t (- big u1) to me)) true)
    (if (> times u1) (try! (ft-transfer? t u1 to me)) true)
    (if last (try! (ft-burn? t big me)) true)
    (ft-burn? t (ft-get-balance t me) me)))

;; an item may take the place of a shorter one if the list has room for it
(define-public (swap (i uint)) (ok (replace-at? (list 0x0102 0x02) i 0x0304)))

;; fields read from tuples that have others too; a field with the name of a built-in
(define-map row bool { a: uint, b: uint })
(map-set row true { a: u1, b: u2 })
(define-public (common (b bool)) (ok (get a (default-to { a: u3 } (map-get? row b)))))
(define-public (field-names) (ok (tuple (map u1) (fold u2))))
(define-public (big-powers (a uint) (b uint)) (ok (pow a b)))
;; the VM accepts a reserved name for a value, and aborts when it gets there
(define-public (reserved-match (v (response uint uint))) (ok (match v tx-sender u1 err u0)))
(define-public (reserved-late (v (response uint uint))) (ok (match v amount (+ amount u1) err u0)))
(define-public (reserved-let (b bool)) (ok (if b (let ((a u1) (true (/ a u0))) a) u0)))
