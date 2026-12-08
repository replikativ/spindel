(ns ^:ansatz/lean spindel.top
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.top."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.base :refer [i5-seen]]
            [spindel.inv :refer [inv-i9 inv-i10-slice]]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.inv.members.step :refer [chain]]
            [spindel.completion.quiet-world :refer [i3]]
            [spindel.skip]))

;; ===========================================================================
;; Layer 1: one world
;; ===========================================================================

(a/defn inv [w :- World] Bool
  (Bool.and (chain w) (Bool.and (i5-seen w) (Bool.and (inv-i9 w) (Bool.and (inv-i10-slice w) (i3 w))))))

;; the worlds reachable from the empty world by steps (every item; a refused one changes nothing) and by
;; allocator skips (`bump`: an id taken by a sibling world, spindel.skip)
(a/inductive WorldReach [] :in Prop :indices [w World]
  (start [w World] [e (= w empty-world)] :where [w])
  (step [w World] [it Item] [r (WorldReach w)] :where [(:world (world-step w it))])
  (skip [w World] [r (WorldReach w)] :where [(bump w)]))
