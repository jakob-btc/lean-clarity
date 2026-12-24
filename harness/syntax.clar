;; Literals and layouts the other contracts do not use, for the comparison with the official parser.
(use-trait bumper .probe.bumper)
(define-constant NUMBERS (list 0 -5 170141183460469231731687303715884105727)) ;; comment ( " {
(define-constant BIG u340282366920938463463374607431768211455)
(define-constant BYTES { empty: 0x, mixed: 0xAbCd09, tuple: { nested : 0x00 , more:u1 } })
(define-constant TEXT "quote \" slash \\ line \n tab \t semicolon ;; end")
(define-constant EMPTY "")
(define-constant WHO 'ST000000000000000000002AMW42H)
(define-constant THEM 'SM3VDXK3WZZSA84XXFKAFAF15NNZX32CTSG82JFQ4.sbtc-token)
(define-data-var v (optional { a: (string-ascii 10), b: (buff 2) }) none)
(define-read-only (odd-names? (a-1 uint) (b_2 int))
	(let ((x (+ a-1 u1)) (y b_2)) { x : x ,y: y,z:(is-eq x u3), }))
(define-public (use (c <bumper>)) (contract-call? c bump-ok u1))
