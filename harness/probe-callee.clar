;; Called by probe.clar.
(define-data-var n uint u0)
(define-read-only (get-n) (var-get n))
(define-public (bump-ok (by uint)) (begin (var-set n (+ (var-get n) by)) (if true (ok (var-get n)) (err u0))))
(define-public (bump-err (by uint)) (begin (var-set n (+ (var-get n) by)) (if true (err (var-get n)) (ok u0))))
(define-public (who) (if true (ok { sender: tx-sender, caller: contract-caller, self: current-contract }) (err u0)))
(define-read-only (say (x uint)) (begin (print { from: "callee", x: x }) x))
