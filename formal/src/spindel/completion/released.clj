(ns ^:ansatz/lean spindel.completion.released
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.released."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.base :refer :all]))

;; ===========================================================================
;; Part A. Released stays released
;; ===========================================================================

(a/defn stays-released-rest [rb :- Bool, w :- World] Bool (Bool.or (Bool.not rb) (:released w)))
(a/defn stays-released [rb :- Bool, w :- World] Bool (Bool.and (well-formed w) (stays-released-rest rb w)))
