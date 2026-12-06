(ns ^:ansatz/lean spindel.skip
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.skip."
  (:require [ansatz.core :as a]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv]
            [spindel.inv.members.step]
            [spindel.completion.quiet-world]
            [spindel.completion.savepoint-owner]))

(a/defn skip-ids [n :- Nat, w :- World] World
  (match n zero w (succ k) (bump (skip-ids k w))))
