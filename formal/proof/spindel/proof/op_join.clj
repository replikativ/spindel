(ns ^:ansatz/lean spindel.proof.op-join
  "The continuation cannot see its own store operation as a second S6 resource."
  (:require [ansatz.core :as a]
            [spindel.op-join]))

(a/theorem joined-op-portable [r :- Bool, s :- Bool, d :- Bool, ack :- Bool]
  (=> (OpCut true r s d ack) (= d ack))
  (intro cut)
  (cases cut)
  (case [start] (exact rfl))
  (case [return-first] (exact rfl))
  (case [result-first] (exact rfl))
  (case [queued] (exact rfl))
  (case [early h] (cases h))
  (case [finish] (exact rfl)))

(a/theorem ordinary-op-can-block-consume []
  (OpCut false false true true false)
  (exact (OpCut.result-first false)))
