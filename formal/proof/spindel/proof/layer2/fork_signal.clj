(ns ^:ansatz/lean spindel.proof.layer2.fork-signal
  "Observable payload in the one-signal semantic fork and source-write model."
  (:require [ansatz.core :as a]
            [spindel.layer2.fork-signal :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.step]
            [spindel.proof.step]
            [spindel.engine :refer [world-step]]
            [spindel.proof.engine]
            [spindel.layer2.sys :refer [derive-world sys-fork sys-step]]
            [spindel.proof.layer2.sys]))

(a/theorem derive-single-signal-payload [v :- Nat]
  (= (signal-payload (derive-world (single-signal-world v) 0) 3) (Option.some Nat v))
  (rfl))

(a/theorem write-single-signal-payload [before :- Nat, after :- Nat]
  (And (= (:accepted (world-step (single-signal-world before) (Item.write 3 after))) true)
       (= (signal-payload (:world (world-step (single-signal-world before) (Item.write 3 after))) 3)
          (Option.some Nat after)))
  (apply And.intro)
  (all_goals (rfl)))

(a/theorem derive-written-single-signal-payload [before :- Nat, after :- Nat]
  (= (signal-payload (derive-world (:world (world-step (single-signal-world before) (Item.write 3 after))) 0) 3)
     (Option.some Nat after))
  (rfl))

;; Project the actual layer-2 fork. The source world's shape comes from an
;; ordinary top-level creation. The child's ownership and mergeability may
;; vary without changing its inherited signal payload.
(a/theorem host-fork-single-signal-payload [cells :- (=> Nat Cell), source :- Nat, child :- Nat,
                                           owner :- Nat, mergeable :- Bool, v :- Nat]
  (=> (= (:unborn (cells source)) false)
      (= (:world (cells source)) (single-signal-world v))
      (= (signal-payload (:world (sys-fork cells source child owner mergeable child)) 3)
         (Option.some Nat v)))
  (intros born world)
  (rw [(fork-copy cells source child owner mergeable born) world]))

(a/theorem host-fork-single-signal-write-orders [cells :- (=> Nat Cell), source :- Nat, child :- Nat,
                                                owner :- Nat, mergeable :- Bool, before :- Nat, after :- Nat]
  (=> (Not (= child source))
      (= (:unborn (cells source)) false)
      (= (:sealed (cells source)) false)
      (= (:world (cells source)) (single-signal-world before))
      (And
        (= (signal-payload
             (:world (sys-fork (sys-step cells source (Item.write 3 after)) source child owner mergeable child)) 3)
           (Option.some Nat after))
        (= (signal-payload
             (:world (sys-step (sys-fork cells source child owner mergeable) source (Item.write 3 after) child)) 3)
           (Option.some Nat before))))
  (intros distinct born unsealed world)
  (have written-born (= (:unborn ((sys-step cells source (Item.write 3 after)) source)) false))
  (simp only [sys-step fupd-same cell-step born])
  (apply And.intro)
  (rw [(fork-copy (sys-step cells source (Item.write 3 after)) source child owner mergeable written-born)])
  (simp only [sys-step fupd-same cell-step cstep seal-shut unsealed world Bool.false_and])
  (rw [(step-frame (sys-fork cells source child owner mergeable) source (Item.write 3 after) child distinct)])
  (exact (host-fork-single-signal-payload cells source child owner mergeable before born world)))
