(ns ^:ansatz/lean spindel.op-join
  "C1 to S6 at item boundaries for one uncancelled await-op. The first
   settlement wins. Start return and settlement may arrive in either order."
  (:require [ansatz.core :as a]))

(a/load-init!)

;; Once delivery is possible, a continuation can publish a savepoint and
;; another handler can immediately try S8. A normal op can fire before T15.
(a/defn op-deliverable [joined :- Bool, returned :- Bool, settled :- Bool] Bool
  (if joined (Bool.and returned settled) settled))

(a/inductive OpCut [joined Bool] :in Prop
  :indices [returned Bool settled Bool delivered Bool acked Bool]
  (start :where [false false false false])
  (return-first :where [true false false false])
  (result-first :where [false true (op-deliverable joined false true) false])
  ;; Both events have occurred. An ordinary fire may run before the
  ;; acknowledgment item. Joined delivery happens only inside that item.
  (queued :where [true true false false])
  (early [h (= joined false)] :where [true true true false])
  (finish :where [true true (op-deliverable joined true true) true]))
