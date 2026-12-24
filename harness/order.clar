;; The VM runs definitions in the order of what they refer to. Its search for references counts comments in some places, so that one
;; can make a reference of a name, or hide one.
(define-data-var log uint u0)
(define-private (note (x uint)) (begin (var-set log (+ (* u10 (var-get log)) x)) x))
(define-public (get-log) (ok (var-get log)))

(define-data-var a { b: uint, n: uint } { b: u0, n: (note u1) })
(define-data-var c { n: uint, ;; the next name is taken for a reference
  d: uint } { n: (note u2), d: u0 })
(define-data-var d uint (note u3))
(define-data-var e { ;; the same, before the first
  f: uint } { f: (note u4) })
(define-data-var f uint (note u5))
(define-data-var g { h ;; between the name and its type
  : uint, i: uint } { h: (note u6), i: u0 })
(define-data-var h uint (note u7))
(define-data-var i uint (note u8))
(define-data-var j { k: ;; after the colon
  uint, l: uint } { k: (note u1), l: u0 })
(define-data-var k uint (note u2))
(define-data-var l uint (note u3))
(define-data-var m { x: uint, ;; two
  ;; of them
  o: uint } { x: (note u4), o: u0 })
(define-data-var o uint (note u5))

;; a trait first in a list
(define-trait trait-a ((f (<trait-b>) (response bool uint))))
(define-trait trait-b ((g () (response bool uint))))
(define-trait trait-c ((f ;; hidden
  (<trait-d>) (response bool uint))))
(define-trait trait-d ((g () (response bool uint))))
