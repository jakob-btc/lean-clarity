;; nothing ever sets the flag
(define-data-var flag (optional uint) none)
(define-read-only (get-flag) (var-get flag))
