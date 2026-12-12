(ns ^:ansatz/lean spindel.stream
  "Bounded push streams. Stream state is the furthest read prefix and max
   is capacity. A position retains its stream in tail and its index in max.
   A successful read advances credit and refills in wait-edge order."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.mailbox :refer :all]))

(a/structure Refill [] (payload Nat) (link Nat))
(a/inductive StreamItem []
  (offer [x Nat] [v Nat] [fresh Nat])
  (park [st Nat] [x Nat] [v Nat] [k Nat] [fresh Nat])
  (advance [x Nat] [link Nat] [idx Nat] [writes (List Refill)]))

(a/defn credit-open [s :- SourceRow] Bool
  (Bool.and (open-kind sk-stream s) (Nat.blt 0 (:max s))))
(a/defn stream-room [s :- SourceRow] Bool
  (Nat.blt (- (:version s) (:state s)) (:max s)))
(a/defn set-position-index [i :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) (:state s) (:version s) (:open s) (:handles s)
                (:queue s) (:rtask s) (:next s) (:tail s) (:fail s) i))
(a/defn set-prefix [i :- Nat, s :- SourceRow] SourceRow
  (SourceRow.mk (:id s) (:owner s) (:kind s) i (:version s) (:open s) (:handles s)
                (:queue s) (:rtask s) (:next s) (:tail s) (:fail s) (:max s)))
(a/defn credit-append [w :- World, s :- SourceRow, v :- Nat] World
  (source-upd (append-raw w (:id s) v (:tail s)) (:next-id w) (set-position-index (+ 1 (:version s)))))
(a/defn credit-refill [initial :- World, w :- World, x :- Nat, writes :- (List Refill)] Outcome
  (match (source-find w x)
    none (refuse initial)
    (some s)
    (let [eid (mail-peer w x true)]
      (match writes
        nil (if (Bool.and (stream-room s) (Nat.blt 0 eid)) (refuse initial) (accept w))
        (cons h t)
        (match (edge-find w eid)
          none (refuse initial)
          (some e)
          (if (Bool.and (stream-room s)
               (Bool.and (Nat.beq (:link h) (:next-id w))
                         (Nat.beq (+ 1 (:payload h)) (:send-code e))))
              (credit-refill initial (fire-edge (RunResult.mk res-ok 1)
                                      (credit-append w s (:payload h)) eid) x t)
              (refuse initial)))))))
(a/defn credit-advance [w :- World, x :- Nat, l :- Nat, i :- Nat, writes :- (List Refill)] Outcome
  (match (source-find w x)
    none (refuse w)
    (some s) (match (source-find w l)
      none (refuse w)
      (some p)
      (if (Bool.and (credit-open s)
           (Bool.and (Nat.beq sk-link (:kind p))
            (Bool.and (Nat.beq x (:tail p))
             (Bool.and (Bool.and (Nat.blt 0 (:next p)) (Nat.beq i (+ 1 (:max p))))
              (Bool.and (Nat.blt (:state s) i) (Nat.ble i (:version s)))))))
          (credit-refill w (source-upd w x (set-prefix i)) x writes)
          (refuse w)))))
(a/defn credit-park [w :- World, st :- Nat, x :- Nat, v :- Nat, k :- Nat, fresh :- Nat] Outcome
  (match (tok-run w st)
    none (refuse w)
    (some r) (match (source-find w x)
      none (refuse w)
      (some s)
      (if (Bool.and (credit-open s)
           (Bool.and (Bool.not (stream-room s))
            (Bool.and (run-of-task w r)
             (Bool.and (run-normal r)
              (Bool.and (Bool.not (in-cleanup w st)) (Nat.beq fresh (:next-id w)))))))
          (accept (mail-park w r am-one k (List.cons MailArm (MailArm.mk x (+ 1 v)) (List.nil MailArm))))
          (refuse w)))))
(a/defn credit-transition [w :- World, it :- StreamItem] Outcome
  (match it
    (offer x v fresh) (match (source-find w x)
      none (refuse w)
      (some s) (if (Bool.and (credit-open s)
                    (Bool.and (stream-room s)
                     (Bool.and (Nat.beq fresh (:next-id w)) (link-pending w (:tail s)))))
                   (accept (credit-append w s v)) (refuse w)))
    (park st x v k fresh) (credit-park w st x v k fresh)
    (advance x l i writes) (credit-advance w x l i writes)))
(a/defn credit-raw [w :- World, it :- StreamItem] Outcome
  (if (Bool.and (:released w) (Bool.not (slice-held w)))
      (refuse w) (then-cancel-losers w (credit-transition w it))))
(a/defn credit-step [w :- World, it :- StreamItem] Outcome (then-rule-r (credit-raw w it)))

;; Subscription credit is a refinement of the scalar prefix. It depends on
;; delivered offsets only, independent of how many replay positions survive.
(a/structure Subscriber [] (sid Nat) (prefix Nat))
(a/defn subscriber-prefix [high :- Nat, readers :- (List Subscriber)] Nat
  (match readers
    nil high
    (cons h t) (subscriber-prefix (if (Nat.blt (:prefix h) high) (:prefix h) high) t)))
(a/defn subscriber-room [cap :- Nat, tail :- Nat, high :- Nat, readers :- (List Subscriber)] Bool
  (Nat.blt (- tail (subscriber-prefix high readers)) cap))
(a/defn subscriber-update [sid :- Nat, i :- Nat, leave :- Bool, readers :- (List Subscriber)] (List Subscriber)
  (match readers
    nil (List.nil Subscriber)
    (cons h t)
    (if (Nat.beq sid (:sid h))
        (if leave t (List.cons Subscriber (if (Nat.blt (:prefix h) i) (Subscriber.mk sid i) h) t))
        (List.cons Subscriber h (subscriber-update sid i leave t)))))
