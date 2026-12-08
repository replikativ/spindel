(ns ^:ansatz/lean spindel.completion.drained
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.drained."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.base]
            [spindel.inv.acts]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.completion.quiet-world]
            [spindel.owned :refer :all]))

;; ---- the bundle: no marker with an id in nids
(a/defn fork-out [ids :- (List Nat), f :- ForkRow] Bool (Bool.not (fork-in ids f)))
(a/defn markers-gone-rest [nids :- (List Nat), w :- World] Bool (tbl-all (fork-out nids) (:forks w)))
(a/defn markers-gone [nids :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (markers-gone-rest nids w)))
