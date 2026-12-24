(define-public (about-block (h uint))
  (ok { time: (get-block-info? time h), vrf: (get-block-info? vrf-seed h), hash: (get-block-info? header-hash h), id: (get-block-info? id-header-hash h),
    burn: (get-block-info? burnchain-header-hash h), miner: (get-block-info? miner-address h),
    total: (get-block-info? miner-spend-total h), reward: (get-block-info? block-reward h) }))
(define-public (spent (h uint)) (ok (get-block-info? miner-spend-winner h)))
(define-data-var n uint u0)
;; since epoch 3.4 this aborts, without looking at the arguments
(define-public (back-then) (ok (at-block 0x0000000000000000000000000000000000000000000000000000000000000000 (var-get n))))
