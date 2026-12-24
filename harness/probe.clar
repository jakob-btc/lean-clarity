;; One function per VM behaviour the model must reproduce.
(define-fungible-token coin)
(define-constant LIMITS { low: u5, high: u50 })
(define-data-var n uint u0)
(define-map book { id: uint, who: principal } { amount: uint, open: bool })
(map-set book { id: u9, who: tx-sender } { amount: LATER, open: true }) ;; runs once, at deployment
(define-constant LATER (+ LATEST u1)) ;; constants may come in any order
(define-constant LATEST u41)
(define-trait bumper ((bump-ok (uint) (response uint uint)) (who () (response { sender: principal, caller: principal, self: principal } uint))))

(define-private (set-n (v uint)) (begin (var-set n v) (if (> v u100) (err v) (ok v))))
(define-public (inner-err) (begin (var-set n u77) (if true (err u1) (ok true))))
(define-private (early (v uint)) (begin (asserts! (< v u10) u99) (var-set n v) v))
(define-private (acc (x uint) (total uint)) (+ total x))
(define-private (acc-checked (x uint) (r (response uint uint))) (let ((t (try! r))) (if (> x u9) (err x) (ok (+ t x)))))

;; arithmetic
(define-public (add (a uint) (b uint)) (ok (+ a b)))
(define-public (sub (a uint) (b uint)) (ok (- a b)))
(define-public (mul (a uint) (b uint)) (ok (* a b)))
(define-public (div (a uint) (b uint)) (ok (/ a b)))
(define-public (rem (a uint) (b uint)) (ok (mod a b)))
(define-public (power (a uint) (b uint)) (ok (pow a b)))
(define-public (many (a uint) (b uint) (c uint)) (ok { add: (+ a b c), mul: (* a b c), one: (+ a), eq: (is-eq a b c) }))
(define-public (listed (a uint) (b uint)) (ok (list a b u7)))
(define-public (sub3 (a uint) (b uint) (c uint)) (ok (- a b c)))
(define-public (div3 (a uint) (b uint) (c uint)) (ok (/ a b c)))
(define-public (cmp (a uint) (b uint)) (ok { lt: (< a b), le: (<= a b), gt: (> a b), ge: (>= a b), ne: (not (is-eq a b)) }))
(define-public (cmp-buff (a (buff 4)) (b (buff 4))) (ok { lt: (< a b), le: (<= a b), gt: (> a b), ge: (>= a b), len: (len a) }))
(define-public (buff-uint (a (buff 16))) (ok (buff-to-uint-be a)))
;; and/or stop early, so the division is never reached
(define-public (lazy (a uint)) (ok { a: (and (> a u0) (> (/ u10 a) u1)), o: (or (is-eq a u0) (> (/ u10 a) u1)) }))

;; commits and rollbacks
(define-public (private-err-keeps (v uint)) (begin (is-ok (set-n v)) (ok (var-get n))))
(define-public (public-err-reverts) (begin (var-set n u5) (is-ok (inner-err)) (ok (var-get n))))
(define-public (callee-ok-kept (by uint)) (ok (contract-call? .probe-callee bump-ok by)))
(define-public (callee-err-reverted (by uint)) (ok (contract-call? .probe-callee bump-err by)))
(define-public (callee-ok-then-err (by uint)) (begin (try! (contract-call? .probe-callee bump-ok by)) (err u3)))
(define-public (callee-abort (by uint)) (begin (var-set n u8) (ok (unwrap-panic (contract-call? .probe-callee bump-err by)))))

;; control flow
(define-public (early-private (v uint)) (ok (early v)))
(define-public (asserted (v uint)) (begin (var-set n v) (asserts! (> v u3) (err u33)) (ok (asserts! true (err u0)))))
(define-public (tried (v uint)) (ok (+ u1 (try! (set-n v)))))
(define-public (unwrapped (v (optional uint))) (ok (unwrap! v (err u44))))
(define-public (unwrapped-err (v (response uint uint))) (ok (unwrap-err! v (err u45))))
(define-public (panics (v (optional uint))) (begin (var-set n u9) (ok (unwrap-panic v))))
(define-public (matched (v (optional uint)) (r (response uint uint)))
  (ok { a: (match v x (+ x u1) u0), b: (match r x (+ x u1) e (+ e u2)) }))
(define-public (folded (xs (list 10 uint))) (ok (fold acc xs u0)))
(define-private (note-big (x uint)) (begin (var-set n (+ (var-get n) x)) (if (> x u5) (err x) (ok x))))
(define-public (mapped (xs (list 10 uint))) (ok { r: (map note-big xs), n: (var-get n) }))
(define-public (folded-checked (xs (list 10 uint))) (fold acc-checked xs (ok u0)))

;; data
(define-public (tuples (a uint))
  (let ((t { z: a, a: u1, m: { deep: (some a) } }))
    (ok { merged: (merge t { a: u9, b: u8 }), same: (is-eq t { a: u1, m: { deep: (some a) }, z: a }),
          deep: (get deep (get m t)), opt: (get a (some t)), low: (get low LIMITS), d: (default-to u7 none) })))
(define-public (maps (id uint) (amount uint))
  (let ((k { id: id, who: tx-sender }))
    (ok { first: (map-insert book k { amount: amount, open: true }), again: (map-insert book k { amount: u0, open: false }),
          read: (map-get? book { who: tx-sender, id: id }), set: (map-set book k { open: false, amount: u2 }),
          read2: (get amount (map-get? book k)), del: (map-delete book k), del2: (map-delete book k), gone: (map-get? book k) })))
(define-public (keep (id uint) (amount uint)) (ok (map-set book { id: id, who: tx-sender } { amount: amount, open: true })))

;; tokens
(define-public (mint (a uint) (to principal)) (ft-mint? coin a to))
(define-public (burn (a uint) (from principal)) (ft-burn? coin a from))
(define-public (send (a uint) (from principal) (to principal)) (ft-transfer? coin a from to))
(define-public (balances (p principal)) (ok { b: (ft-get-balance coin p), s: (ft-get-supply coin) }))

;; as-contract?
(define-public (who-as-contract) (as-contract? () (try! (contract-call? .probe-callee who))))
(define-public (who-direct) (contract-call? .probe-callee who))
(define-public (allowed (limit uint) (a uint) (to principal))
  (as-contract? ((with-ft current-contract "coin" limit)) (try! (ft-transfer? coin a current-contract to))))
(define-public (allowed-any (limit uint) (a uint) (to principal))
  (as-contract? ((with-stx u0) (with-ft current-contract "*" limit)) (try! (ft-transfer? coin a current-contract to))))
(define-public (allowed-twice (limit uint) (a uint) (to principal))
  (as-contract? ((with-ft current-contract "coin" limit))
    (try! (ft-transfer? coin a current-contract to)) (try! (ft-transfer? coin a current-contract to)) u5))
(define-public (not-allowed (a uint) (to principal))
  (as-contract? () (try! (ft-transfer? coin a current-contract to))))
(define-private (exit-inside (limit uint) (a uint) (to principal))
  (let ((r (as-contract? ((with-ft current-contract "coin" limit))
      (begin (try! (ft-transfer? coin a current-contract to)) (var-set n u61) (try! (if true (err u62) (ok true)))))))
    (var-set n u63) r))
;; the early exit skips `var-set n u63`, but keeps the transfer and u61
(define-public (exit-kept (limit uint) (a uint) (to principal))
  (ok { r: (exit-inside limit a to), n: (var-get n) }))
(define-public (abort-inside (limit uint) (a uint) (to principal))
  (ok (as-contract? ((with-ft current-contract "coin" limit))
      (begin (try! (ft-transfer? coin a current-contract to)) (unwrap-panic (if true none (some true)))))))
(define-public (sender-spends (a uint) (to principal))
  (as-contract? () (try! (as-contract? ((with-ft current-contract "coin" a)) (try! (ft-transfer? coin a current-contract to))))))

(define-public (standard (p principal)) (ok (is-standard p)))
(define-public (panics-err (v (response uint uint))) (ok { ok: (unwrap-panic v) }))
(define-public (panics-ok (v (response uint uint))) (ok (unwrap-err-panic v)))
(define-public (kinds (v (optional uint)) (r (response uint uint)))
  (ok { some: (is-some v), none: (is-none v), ok: (is-ok r), err: (is-err r), or7: (default-to u7 v),
        a: (get a (match v x (some { a: x }) none)), t: stacks-block-time, h: stacks-block-height, b: burn-block-height, self: current-contract }))

;; traits
(define-public (dynamic (c <bumper>) (by uint)) (ok { c: (contract-of c), r: (try! (contract-call? c bump-ok by)), who: (try! (contract-call? c who)) }))

;; events printed inside read-only functions, called from inside and from another contract
(define-read-only (say-here (x uint)) (begin (print { from: "here", x: x }) (+ x u1)))
(define-public (read-only-events (x uint))
  (let ((a (say-here x)) (b (contract-call? .probe-callee say x))) (print { a: a, b: b }) (if true (ok a) (err b))))
