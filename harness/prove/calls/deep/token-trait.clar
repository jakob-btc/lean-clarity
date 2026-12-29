(define-trait token-trait (
  (transfer (uint principal principal (optional (buff 34))) (response bool uint))
  (get-balance (principal) (response uint uint))
  (get-decimals () (response uint uint))))
