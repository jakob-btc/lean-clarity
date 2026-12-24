;; Pays the same amount to two people, or to neither.
(define-public (pay-two (amount uint) (first principal) (second principal))
  (begin
    (try! (contract-call? .coin transfer amount tx-sender first none))
    (contract-call? .coin transfer amount tx-sender second none)))
