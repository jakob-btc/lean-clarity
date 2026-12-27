;; a loop at deployment that isn't followed round by round
(define-map claims uint uint)
(define-data-var most uint u0)
(define-private (seed (i uint)) (begin (var-set most i) (map-set claims (* i u1000003) u5000)))
(map seed (list u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31))
