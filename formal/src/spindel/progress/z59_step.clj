(ns ^:ansatz/lean spindel.progress.z59-step
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.z59-step."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle]
            [spindel.inv.comp-facts :refer :all]
            [spindel.progress.z59 :refer :all]))

(a/defn z59-watch-rest [cid :- Nat, ep :- Nat, w :- World] Bool
  (Bool.or (Bool.and (dispatch-epoch-kept-rest cid ep w) (tbl-all (z59-nf cid) (:edges w)))
           (dispatch-epoch-kept-rest cid (+ ep 1) w)))
(a/defn z59-watch [cid :- Nat, ep :- Nat, w :- World] Bool
  (Bool.and (well-formed w) (z59-watch-rest cid ep w)))
