(ns ^:ansatz/lean spindel.inv.members.await-post
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.await-post."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.members.await-fill :refer :all]))

(a/defn current-members-parked [a :- Nat, rid :- Nat, ds :- (List Nat),
                    acc :- AwAcc] World
  (park-if (current-members-fill-prefix a ds acc (nat-distinct ds)) a rid))

(a/defn current-members-final-prefix [a :- Nat, rid :- Nat, ds :- (List Nat),
                         acc :- AwAcc, pre :- (List Nat)] World
  (nat-fold finalize-if-final (current-members-parked a rid ds acc) pre))
