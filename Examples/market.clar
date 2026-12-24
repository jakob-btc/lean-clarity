;; Sells items for STX. The market holds an item for as long as it is listed.
(define-constant ERR_LISTING (err u400))
(define-constant ERR_SELLER (err u401))
(define-constant ERR_PRICE (err u402))
(define-non-fungible-token item uint)
(define-map listings uint { seller: principal, price: uint })

(define-read-only (owner-of (id uint)) (nft-get-owner? item id))
(define-public (mint (id uint)) (nft-mint? item id tx-sender))
(define-public (transfer (id uint) (to principal)) (nft-transfer? item id tx-sender to))

(define-private (send (id uint) (to principal))
  (as-contract? ((with-nft current-contract "item" (list id)))
    (try! (nft-transfer? item id current-contract to))))

(define-public (offer (id uint) (price uint))
  (begin
    (asserts! (> price u0) ERR_PRICE)
    (try! (nft-transfer? item id tx-sender current-contract))
    (map-set listings id { seller: tx-sender, price: price })
    (ok true)))

(define-public (cancel (id uint))
  (let ((listing (unwrap! (map-get? listings id) ERR_LISTING)))
    (asserts! (is-eq tx-sender (get seller listing)) ERR_SELLER)
    (map-delete listings id)
    (send id tx-sender)))

(define-public (buy (id uint))
  (let ((listing (unwrap! (map-get? listings id) ERR_LISTING)))
    (try! (stx-transfer? (get price listing) tx-sender (get seller listing)))
    (map-delete listings id)
    (send id tx-sender)))
