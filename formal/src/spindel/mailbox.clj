(ns ^:ansatz/lean spindel.mailbox
  "Mailbox extension of the layer-1 transition system. A send-code of zero
   denotes a receive, positive codes encode the opaque payload plus one."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

(a/structure MailArm [] (source Nat) (send-code Nat))
(a/inductive MailItem []
  (offer [x Nat] [v Nat])
  (shut [x Nat])
  (consume [st Nat] [x Nat] [k Nat] [fresh Nat])
  (put [st Nat] [x Nat] [v Nat] [k Nat] [fresh Nat])
  (select [st Nat] [arms (List MailArm)] [k Nat] [fresh Nat] [winner Nat]))

(a/defn mail-waiter [w :- World, x :- Nat, sending :- Bool, e :- EdgeRow] Bool
  (Bool.and (waiter-ok w x e)
            (if sending (Nat.blt 0 (:send-code e)) (Nat.beq 0 (:send-code e)))))
(a/defn mail-peer [w :- World, x :- Nat, sending :- Bool] Nat
  (min-id 0 (tbl-filter (mail-waiter w x sending) (:edges w))))
(a/defn mail-room [s :- SourceRow] Bool
  (Bool.or (Nat.beq 0 (:max s)) (Nat.blt (+ 1 (nat-len (:queue s))) (:max s))))
(a/defn mail-can-send [w :- World, s :- SourceRow] Bool
  (Bool.or (mail-room s) (Nat.blt 0 (mail-peer w (:id s) false))))
(a/defn mail-send [w :- World, x :- Nat, v :- Nat, peer :- Nat] World
  (let [u (source-upd w x source-bump)]
    (if (Nat.beq peer 0) (source-upd u x (source-enqueue v))
        (fire-edge (RunResult.mk res-ok v) u peer))))
(a/defn mail-take [w :- World, s :- SourceRow] World
  (match (edge-find w (mail-peer w (:id s) true))
    none (source-upd w (:id s) source-consume)
    (some e) (fire-edge (RunResult.mk res-ok 1)
                (if (nats-empty (:queue s)) (source-upd w (:id s) source-bump)
                    (source-upd (source-upd w (:id s) source-consume)
                                (:id s) (source-enqueue (- (:send-code e) 1))))
                (:id e))))
(a/defn mail-valid [w :- World, arms :- (List MailArm)] Bool
  (match arms nil true
    (cons h t) (match (source-find w (:source h))
                 none false
                 (some s) (Bool.and (Nat.beq sk-mailbox (:kind s)) (mail-valid w t)))))
(a/defn mail-ready [w :- World, h :- MailArm] Bool
  (match (source-find w (:source h))
    none false
    (some s) (Bool.or (Bool.not (:open s))
               (if (Nat.beq 0 (:send-code h))
                   (Bool.or (source-available s) (Nat.blt 0 (mail-peer w (:id s) true)))
                   (mail-can-send w s)))))
;; Winners are one-based. Zero parks the entire group.
(a/defn mail-choice [w :- World, i :- Nat, arms :- (List MailArm)] Nat
  (match arms nil 0
    (cons h t) (if (mail-ready w h) i (mail-choice w (+ 1 i) t))))
(a/defn mail-transfer [w :- World, i :- Nat, arms :- (List MailArm)] World
  (match arms nil w
    (cons h t) (if (Nat.beq i 1)
                 (match (source-find w (:source h))
                   none w
                   (some s) (if (Nat.beq 0 (:send-code h)) (mail-take w s)
                               (if (:open s) (mail-send w (:id s) (- (:send-code h) 1)
                                                       (mail-peer w (:id s) false)) w)))
                 (mail-transfer w (- i 1) t))))
(a/defn mail-members [eid :- Nat, i :- Nat, arms :- (List MailArm)] (List Member)
  (match arms nil (List.nil Member)
    (cons h t) (List.cons Member (Member.mk eid i) (mail-members (+ 1 eid) (+ 1 i) t))))
(a/defn mail-ids [arms :- (List MailArm)] (List Nat)
  (match arms nil (List.nil Nat)
    (cons h t) (List.cons Nat (:source h) (mail-ids t))))
(a/defn mail-wire [w :- World, a :- Nat, at :- Nat, arms :- (List MailArm)] World
  (match arms nil w
    (cons h t) (mail-wire (insert-edge-checked w
                            (EdgeRow.mk 0 ek-wait a (:source h) cont-restart at ph-armed
                                        false false 0 false 0 0 (:send-code h))) a at t)))
(a/defn mail-reserve [w :- World, arms :- (List MailArm)] World
  (match arms nil w (cons h t) (mail-reserve (bump w) t)))
(a/defn mail-park [w :- World, r :- RunRow, mode :- Nat, k :- Nat, arms :- (List MailArm)] World
  (let [aid (:next-id w)
        ds (mail-ids arms)
        act (ActRow.mk aid (:id r) mode (mail-members (+ aid 1) 0 arms)
                       (none-slots ds) (nat-len ds) k (List.nil Nat))]
    (run-upd (mail-wire (bump (act-ins w act)) aid (:effect-index r) arms) (:id r) run-tick-park)))
(a/defn mail-effect [w :- World, st :- Nat, mode :- Nat, taking :- Bool, k :- Nat, fresh :- Nat,
                     winner :- Nat, arms :- (List MailArm)] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r)
    (let [choice (if (Bool.and taking (Bool.not (run-current w st))) 0 (mail-choice w 1 arms))]
      (if (Bool.and (run-normal r)
           (Bool.and (Bool.not (in-cleanup w st))
            (Bool.and (Bool.or taking (run-of-task w r))
             (Bool.and (Nat.beq fresh (:next-id w))
              (Bool.and (Bool.not (nats-empty (mail-ids arms)))
               (Bool.and (mail-valid w arms)
                         (Bool.or (Nat.beq mode am-one) (Nat.beq choice winner))))))))
          (accept (if (Nat.beq choice 0) (mail-park w r mode k arms)
                      (mail-reserve (bump (run-upd (mail-transfer w choice arms) st run-tick)) arms)))
          (refuse w)))))
(a/defn mail-transition [w :- World, it :- MailItem] Outcome
  (match it
    (offer x v) (match (source-find w x)
                  none (refuse w)
                  (some s) (if (Bool.and (Bool.not (host-item-refused w (Item.post x v)))
                                         (Bool.and (open-kind sk-mailbox s) (mail-can-send w s)))
                             (accept (mail-send w x v (mail-peer w x false))) (refuse w)))
    (shut x) (match (source-find w x)
               none (refuse w)
               (some s) (if (Bool.and (Bool.not (host-item-refused w (Item.close x 0 0))) (open-kind sk-mailbox s))
                          (accept (close-source w x)) (refuse w)))
    (consume st x k fresh) (mail-effect w st am-one true k fresh 0 (List.cons MailArm (MailArm.mk x 0) (List.nil MailArm)))
    (put st x v k fresh) (mail-effect w st am-one false k fresh 0 (List.cons MailArm (MailArm.mk x (+ 1 v)) (List.nil MailArm)))
    (select st arms k fresh winner) (mail-effect w st am-select false k fresh winner arms)))
(a/defn mail-raw [w :- World, it :- MailItem] Outcome
  (then-cancel-losers w (mail-transition w it)))
(a/defn mail-step [w :- World, it :- MailItem] Outcome (then-rule-r (mail-raw w it)))
