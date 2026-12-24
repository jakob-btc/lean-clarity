;; Holds coins for its users and remembers who put in how much.
(define-constant ERR_BALANCE (err u200))
(define-data-var total uint u0)
(define-map balances { owner: principal } { amount: uint })

(define-read-only (get-balance (owner principal))
  (default-to u0 (get amount (map-get? balances { owner: owner }))))

(define-public (deposit (amount uint))
  (begin
    (try! (contract-call? .coin transfer amount tx-sender current-contract none))
    (map-set balances { owner: tx-sender } { amount: (+ (get-balance tx-sender) amount) })
    (var-set total (+ (var-get total) amount))
    (ok true)))

(define-public (withdraw (amount uint))
  (let ((owner tx-sender) (balance (get-balance owner)))
    (asserts! (>= balance amount) ERR_BALANCE)
    (try! (as-contract? ((with-ft .coin "coin" amount))
      (try! (contract-call? .coin transfer amount current-contract owner none))))
    (map-set balances { owner: owner } { amount: (- balance amount) })
    (var-set total (- (var-get total) amount))
    (ok true)))
