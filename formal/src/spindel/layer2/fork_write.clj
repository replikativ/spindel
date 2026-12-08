(ns ^:ansatz/lean spindel.layer2.fork-write
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.layer2.fork-write."
  (:require [ansatz.core :as a]
            [spindel.layer2.mvcc :refer :all]))

(a/defn mv-read-row [s :- MSt, w :- Nat, i :- Nat] (Option Nat)
  (mv-res (:h s) (:home s) w ((:fam s) w) i))
