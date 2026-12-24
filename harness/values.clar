;; Signed numbers, sequences, conversions and hashes: one function per VM behaviour.
(define-data-var n uint u0)
(define-constant LEAST -170141183460469231731687303715884105728)
(define-constant DIGEST (sha256 0x616263))
(define-constant TOTAL (fold + (list u1 u2 u3) u0))

;; signed numbers
(define-public (int-add (a int) (b int)) (ok (+ a b)))
(define-public (int-sub (a int) (b int)) (ok (- a b)))
(define-public (int-mul (a int) (b int)) (ok (* a b)))
(define-public (int-div (a int) (b int)) (ok (/ a b)))
(define-public (int-rem (a int) (b int)) (ok (mod a b)))
(define-public (int-pow (a int) (b int)) (ok (pow a b)))
(define-public (uint-pow (a uint) (b uint)) (ok (pow a b)))
(define-public (int-many (a int) (b int) (c int)) (ok { add: (+ a b c), sub: (- a b c), mul: (* a b c), one: (* a) }))
(define-public (int-neg (a int)) (ok (- a)))
(define-public (uint-neg (a uint)) (ok (- a)))
(define-public (int-cmp (a int) (b int)) (ok { lt: (< a b), le: (<= a b), gt: (> a b), ge: (>= a b), eq: (is-eq a b) }))
(define-public (constants) (ok { least: LEAST, digest: DIGEST, total: TOTAL, t: (tuple (b 1) (a (tuple (c u2)))) }))

;; bits and roots
(define-public (uint-bits (a uint) (b uint) (c uint))
  (ok { x: (bit-xor a b c), y: (xor a b), a: (bit-and a b c), o: (bit-or a b c), n: (bit-not a),
        l: (bit-shift-left a c), r: (bit-shift-right a c), far: (bit-shift-left a b) }))
(define-public (int-bits (a int) (b int) (c uint))
  (ok { x: (bit-xor a b), y: (xor a b), a: (bit-and a b a), o: (bit-or a b), n: (bit-not a),
        l: (bit-shift-left a c), r: (bit-shift-right a c) }))
(define-public (uint-root (a uint)) (ok (sqrti a)))
(define-public (int-root (a int)) (ok (sqrti a)))
(define-public (uint-log (a uint)) (ok (log2 a)))
(define-public (int-log (a int)) (ok (log2 a)))

;; conversions
(define-public (signed (a uint)) (ok (to-int a)))
(define-public (unsigned (a int)) (ok (to-uint a)))
(define-public (texts (a uint) (b int)) (ok { a: (int-to-ascii a), b: (int-to-ascii b), c: (int-to-utf8 a), d: (int-to-utf8 b) }))
(define-public (parsed (a (string-ascii 48)) (b (string-utf8 48)))
  (ok { a: (string-to-int? a), b: (string-to-int? b), c: (string-to-uint? a), d: (string-to-uint? b) }))
(define-public (from-bytes (a (buff 16)))
  (ok { a: (buff-to-int-be a), b: (buff-to-int-le a), c: (buff-to-uint-be a), d: (buff-to-uint-le a) }))
(define-public (serialized (a int) (b uint) (c bool) (d principal) (e (buff 8)) (f (string-ascii 8)) (g (string-utf8 8)) (h (optional int)) (i (response uint bool)))
  (ok { a: (to-consensus-buff? a), b: (to-consensus-buff? b), c: (to-consensus-buff? c), d: (to-consensus-buff? d), e: (to-consensus-buff? e),
        f: (to-consensus-buff? f), g: (to-consensus-buff? g), h: (to-consensus-buff? h), i: (to-consensus-buff? i),
        t: (to-consensus-buff? { zed: a, a: { who: d, b1: c }, a-long: f }), l: (to-consensus-buff? (list a 1 -1)) }))

;; hashes
(define-public (hash-bytes (a (buff 300)))
  (ok { a: (sha256 a), b: (sha512 a), c: (sha512/256 a), d: (hash160 a), e: (keccak256 a) }))
(define-public (hash-uint (a uint)) (ok { a: (sha256 a), b: (sha512 a), c: (sha512/256 a), d: (hash160 a), e: (keccak256 a) }))
(define-public (hash-int (a int)) (ok { a: (sha256 a), b: (sha512 a), c: (sha512/256 a), d: (hash160 a), e: (keccak256 a) }))

;; sequences
(define-public (lists (a (list 8 uint)) (b (list 8 uint)) (i uint) (j uint) (x uint))
  (ok { len: (len a), app: (append a x), cat: (concat a b), max: (as-max-len? a u3), at: (element-at? a i), idx: (index-of? a x),
        cut: (slice? a i j), put: (replace-at? a i x), eq: (is-eq a b) }))
(define-public (buffs (a (buff 8)) (b (buff 8)) (i uint) (j uint) (x (buff 1)))
  (ok { len: (len a), cat: (concat a b), max: (as-max-len? a u3), at: (element-at? a i), idx: (index-of? a x),
        cut: (slice? a i j), put: (replace-at? a i x) }))
(define-public (asciis (a (string-ascii 8)) (b (string-ascii 8)) (i uint) (j uint) (x (string-ascii 1)))
  (ok { len: (len a), cat: (concat a b), max: (as-max-len? a u3), at: (element-at? a i), idx: (index-of? a x),
        cut: (slice? a i j), put: (replace-at? a i x), lt: (< a b), le: (<= a b), gt: (> a b), ge: (>= a b) }))
(define-public (utf8s (a (string-utf8 8)) (b (string-utf8 8)) (i uint) (j uint) (x (string-utf8 1)))
  (ok { len: (len a), cat: (concat a b), max: (as-max-len? a u3), at: (element-at? a i), idx: (index-of? a x),
        cut: (slice? a i j), put: (replace-at? a i x), lt: (< a b), le: (<= a b), gt: (> a b), ge: (>= a b) }))

;; map, fold and filter: over any sequence, several at once, and with a built-in
(define-private (weigh (a uint) (b bool) (c (buff 1))) { a: a, b: b, c: c })
(define-private (big (x uint)) (begin (var-set n (+ (var-get n) x)) (> x u5)))
(define-private (not-a (c (string-ascii 1))) (not (is-eq c "a")))
(define-private (not-e (c (string-utf8 1))) (not (is-eq c u"e")))
(define-private (not-zero (b (buff 1))) (not (is-eq b 0x00)))
(define-private (reverse (c (string-ascii 1)) (acc (string-ascii 8))) (unwrap-panic (as-max-len? (concat c acc) u8)))
(define-private (count (c (string-utf8 1)) (acc uint)) (+ acc u1))
(define-public (mapped (xs (list 8 uint)) (bs (list 8 bool)) (c (buff 8)))
  (ok { all: (map weigh xs bs c), sum: (map + xs xs xs), not: (map not bs), hash: (map hash160 xs), bytes: (map buff-to-uint-be c),
        neg: (map - xs xs) }))
(define-public (folded (xs (list 8 uint)) (bs (list 8 bool)) (a (string-ascii 8)) (u (string-utf8 8)))
  (ok { sum: (fold + xs u0), and: (fold and bs true), or: (fold or bs false), rev: (fold reverse a ""), count: (fold count u u0) }))
(define-public (folded-sub (xs (list 8 uint)) (from uint)) (ok (fold - xs from)))
(define-public (filtered (xs (list 8 uint)) (bs (list 8 bool)) (c (buff 8)) (a (string-ascii 8)) (u (string-utf8 8)))
  (ok { xs: (filter big xs), n: (var-get n), bs: (filter not bs), c: (filter not-zero c), a: (filter not-a a), u: (filter not-e u) }))
