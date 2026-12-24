;; What a contract can ask about the chain, and conversions of principals.
(define-read-only (block-info (h uint))
  { time: (get-stacks-block-info? time h), hash: (get-stacks-block-info? header-hash h), id: (get-stacks-block-info? id-header-hash h) })
(define-read-only (tenure-info (h uint))
  { time: (get-tenure-info? time h), vrf: (get-tenure-info? vrf-seed h), burn: (get-tenure-info? burnchain-header-hash h),
    miner: (get-tenure-info? miner-address h),
    total: (get-tenure-info? miner-spend-total h), reward: (get-tenure-info? block-reward h) })
;; the simulator knows the winner's spending only for the first block, and crashes for the others
(define-public (spent (h uint)) (ok (get-tenure-info? miner-spend-winner h)))
(define-read-only (burn-info (h uint))
  { hash: (get-burn-block-info? header-hash h), pox: (get-burn-block-info? pox-addrs h) })
(define-public (about-block (h uint)) (ok { block: (block-info h), tenure: (tenure-info h), burn: (burn-info h) }))
(define-public (hash-of (who principal)) (ok (contract-hash? who)))
(define-public (account (who principal)) (ok { account: (stx-account who), supply: stx-liquid-supply, sponsor: tx-sponsor? }))
(define-public (burn-some (amount uint))
  (let ((before stx-liquid-supply)) (try! (stx-burn? amount tx-sender)) (ok (- before stx-liquid-supply))))

(define-public (take-apart (who principal)) (ok (principal-destruct? who)))
(define-public (put-together (version (buff 1)) (hash (buff 20)) (name (string-ascii 40)))
  (ok { account: (principal-construct? version hash), contract: (principal-construct? version hash name) }))
(define-public (as-text (n uint) (i int) (b bool) (who principal) (bytes (buff 40)) (text (string-utf8 20)))
  (ok { n: (to-ascii? n), i: (to-ascii? i), b: (to-ascii? b), who: (to-ascii? who), bytes: (to-ascii? bytes), text: (to-ascii? text) }))

;; Reading serialized values.
(define-public (read-simple (b (buff 200)))
  (ok { u: (from-consensus-buff? uint b), i: (from-consensus-buff? int b), b: (from-consensus-buff? bool b), p: (from-consensus-buff? principal b),
    bytes: (from-consensus-buff? (buff 5) b), ascii: (from-consensus-buff? (string-ascii 5) b), utf8: (from-consensus-buff? (string-utf8 5) b) }))
(define-public (read-nested (b (buff 400)))
  (ok { o: (from-consensus-buff? (optional uint) b), r: (from-consensus-buff? (response bool int) b), l: (from-consensus-buff? (list 3 (buff 4)) b),
    t: (from-consensus-buff? { a: uint, b: (optional (list 2 int)) } b), t1: (from-consensus-buff? (tuple (a uint)) b),
    deep: (from-consensus-buff? { x: { a: uint }, y: (response (string-ascii 3) principal) } b) }))
