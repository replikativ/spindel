(ns ^:ansatz/lean spindel.inv.members.base
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.base."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.members.cascade :refer :all]))

(a/defn chain-to-edge-kinds [w :- World] Bool
  (Bool.and (chain-to-marks-waiting w) (Bool.and (alive-run-latest w) (edge-kinds w))))
