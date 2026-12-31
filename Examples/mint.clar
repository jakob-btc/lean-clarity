;; A token that only the contracts and accounts on a list can create. The owner decides who is on it.
(define-trait hook ((minted (uint) (response bool uint))))
(define-constant ERR_NOT_OWNER (err u400))
(define-constant ERR_NOT_MINTER (err u401))
(define-fungible-token gold)
(define-data-var owner principal tx-sender)
(define-map minters principal bool)

(define-public (set-minter (who principal) (allowed bool))
  (begin
    (asserts! (is-eq contract-caller (var-get owner)) ERR_NOT_OWNER)
    (ok (map-set minters who allowed))))

(define-public (mint (amount uint) (recipient principal))
  (begin
    (asserts! (default-to false (map-get? minters contract-caller)) ERR_NOT_MINTER)
    (ft-mint? gold amount recipient)))

;; Also tells a contract about it, which can be any and can call this one again.
(define-public (mint-and-tell (amount uint) (recipient <hook>))
  (begin
    (try! (mint amount (contract-of recipient)))
    (contract-call? recipient minted amount)))
