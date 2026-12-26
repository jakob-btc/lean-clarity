;; Two maps that lead back to each other, and identifiers from a counter.
(define-data-var last uint u0)
(define-map names uint (string-ascii 8))
(define-map ids (string-ascii 8) uint)
(define-map notes uint uint)
(define-map notes-by uint uint)

(define-public (register (name (string-ascii 8)))
  (let ((id (+ (var-get last) u1)))
    (asserts! (is-none (map-get? ids name)) (err u1))
    (map-set names id name)
    (map-set ids name id)
    (var-set last id)
    (ok id)))

;; `renote` forgets to clear what led back before
(define-public (note (id uint) (what uint))
  (begin
    (asserts! (and (is-none (map-get? notes id)) (is-none (map-get? notes-by what))) (err u1))
    (map-set notes id what)
    (ok (map-set notes-by what id))))
(define-public (renote (id uint) (what uint))
  (begin
    (asserts! (is-some (map-get? notes id)) (err u1))
    (map-set notes id what)
    (ok (map-set notes-by what id))))
