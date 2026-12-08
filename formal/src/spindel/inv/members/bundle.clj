(ns ^:ansatz/lean spindel.inv.members.bundle
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.bundle."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [clojure.walk :as walk]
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
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.progress.measures :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.inv.marks-step :refer :all]))

;; ===========================================================================
;; Part A. The predicate
;; ===========================================================================

;; run keys: what the invariant reads of a run row (other than `alive`, read for task runs only)
(a/structure CurrentMembersRunKey [] (id Nat) (of Nat) (epoch Nat))
(a/defn current-members-run-key [r :- RunRow] CurrentMembersRunKey (CurrentMembersRunKey.mk (:id r) (:of r) (:epoch r)))
;; computation row c is k.of's and k is at or above its epoch (current, given e1a)
(a/defn current-members-cur [k :- CurrentMembersRunKey, c :- CompRow] Bool (Bool.and (Nat.beq (:id c) (:of k)) (Nat.ble (:epoch c) (:epoch k))))
;; e1a for one row
(a/defn current-members-e1 [k :- CurrentMembersRunKey, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) (:of k))) (Nat.ble (:epoch k) (:epoch c))))
(a/defn current-members-first [i :- Nat, a :- ActRow] Bool (Nat.beq (:id a) i))
;; a run row with id rid that is alive; every task row with id y has an alive run
(a/defn current-members-ral [rid :- Nat, r :- RunRow] Bool (Bool.and (Nat.beq (:id r) rid) (run-alive r)))
(a/defn current-members-tk [rs :- (List RunRow), y :- Nat, t :- TaskRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id t) y)) (tbl-any (current-members-ral (:run t)) rs)))
;; structure of a member edge (independent of the debtor's state): armed, a dep edge's creditor is the
;; run's computation, any other's the activation, and the activation is the first one with this member
(a/defn current-members-s [as :- (List ActRow), a :- ActRow, k :- CurrentMembersRunKey, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:phase e) ph-armed)
   (Bool.and (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (Nat.beq (:creditor e) (:of k)))
    (Bool.and (Bool.or (Nat.beq (:kind e) ek-dep) (Nat.beq (:creditor e) (:id a)))
              (opt-test (current-members-first (:id a)) (act-with-member (:id e) as))))))
;; the debtor of a member edge: a task's run is alive, a computation is strongly waiting (and the edge is a dep edge)
(a/defn current-members-m [cs :- (List CompRow), ts :- (List TaskRow), rs :- (List RunRow), e :- EdgeRow] Bool
  (Bool.and (tbl-all (current-members-tk rs (:debtor e)) ts)
            (Bool.or (Bool.not (tbl-has comp-id (:debtor e) cs))
                     (Bool.and (Nat.beq (:kind e) ek-dep) (tbl-all (hk-wif (:debtor e)) cs)))))
(a/defn current-members-eok [xm :- (List Nat), w :- World, a :- ActRow, k :- CurrentMembersRunKey, x :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id e) x))
    (Bool.and (current-members-s (:acts w) a k e) (Bool.or (reach-mem (:debtor e) xm) (current-members-m (:comps w) (:tasks w) (:runs w) e)))))
;; a member x exempt by id, or its edge exists and every edge with its id is good
(a/defn current-members-x [xm :- (List Nat), w :- World, a :- ActRow, k :- CurrentMembersRunKey, x :- Nat] Bool
  (Bool.or (reach-mem x xm) (Bool.and (tbl-has edge-id x (:edges w)) (tbl-all (current-members-eok xm w a k x) (:edges w)))))
;; the computation of a current run has not completed this epoch
(a/defn current-members-cs [k :- CurrentMembersRunKey, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) (:of k))) (Nat.blt (:done-epoch c) (:epoch c))))
(a/defn current-members-ob [xm :- (List Nat), w :- World, a :- ActRow, k :- CurrentMembersRunKey] Bool
  (Bool.or (reach-mem (:of k) xm)
    (Bool.or (Bool.not (tbl-any (current-members-cur k) (:comps w)))
             (Bool.and (tbl-all (current-members-cs k) (:comps w)) (tbl-all (current-members-x xm w a k) (act-contrib a))))))
(a/defn current-members-r [xm :- (List Nat), w :- World, a :- ActRow, k :- CurrentMembersRunKey] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) (:run a)))
   (Bool.and (Nat.blt (:of k) (:next-id w)) (Bool.and (tbl-all (current-members-e1 k) (:comps w)) (current-members-ob xm w a k)))))
(a/defn current-members-rr [xm :- (List Nat), w :- World, a :- ActRow, r :- RunRow] Bool (current-members-r xm w a (current-members-run-key r)))
(a/defn current-members-a [xm :- (List Nat), w :- World, a :- ActRow] Bool
  (Bool.and (Nat.blt (:run a) (:next-id w)) (tbl-all (current-members-rr xm w a) (:runs w))))
(a/defn current-members-rest [xm :- (List Nat), w :- World] Bool (tbl-all (current-members-a xm w) (:acts w)))
(a/defn current-members [xm :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (current-members-rest xm w)))

;; ===========================================================================
;; Part B. Transfer: a change of the computations, tasks, runs, edges and the allocator (the
;; activations kept) that keeps what the invariant reads
;; ===========================================================================

;; an edge e2 with e's id, kind, creditor and debtor, armed when e is
(a/defn current-members-ekq [e2 :- EdgeRow, e :- EdgeRow] Bool
  (Bool.and (Nat.beq (:id e) (:id e2))
   (Bool.and (Nat.beq (:kind e) (:kind e2))
    (Bool.and (Nat.beq (:creditor e) (:creditor e2))
     (Bool.and (Nat.beq (:debtor e) (:debtor e2))
               (Bool.or (Bool.not (Nat.beq (:phase e) ph-armed)) (Nat.beq (:phase e2) ph-armed)))))))
;; a run row r with r2's keys
(a/defn current-members-rkq [r2 :- RunRow, r :- RunRow] Bool
  (Bool.and (Nat.beq (:id r) (:id r2)) (Bool.and (Nat.beq (:of r) (:of r2)) (Nat.beq (:epoch r) (:epoch r2)))))


;; ---- edge removals: the removed ids are no member of a current, non-exempt activation
(a/defn current-members-fr [xm :- (List Nat), w :- World, x :- Nat, a :- ActRow, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) (:run a)))
   (Bool.or (reach-mem (:of r) xm)
    (Bool.or (Bool.not (tbl-any (current-members-cur (current-members-run-key r)) (:comps w)))
     (Bool.or (Bool.not (reach-mem x (act-contrib a))) (reach-mem x xm))))))
(a/defn current-members-fa [xm :- (List Nat), w :- World, x :- Nat, a :- ActRow] Bool (tbl-all (current-members-fr xm w x a) (:runs w)))
(a/defn current-members-free [xm :- (List Nat), w :- World, x :- Nat] Bool (tbl-all (current-members-fa xm w x) (:acts w)))

;; ---- the activations change (the other tables kept): every activation a2 afterwards comes from an
;; activation a with the same id and run, its members are a's, and a member's first activation stays
(a/defn current-members-ay [as :- (List ActRow), as2 :- (List ActRow), a :- ActRow, a2 :- ActRow, y :- Nat] Bool
  (Bool.and (reach-mem y (act-contrib a))
            (Bool.or (Bool.not (opt-test (current-members-first (:id a)) (act-with-member y as))) (opt-test (current-members-first (:id a2)) (act-with-member y as2)))))
(a/defn current-members-akq [as :- (List ActRow), as2 :- (List ActRow), a2 :- ActRow, a :- ActRow] Bool
  (Bool.and (Nat.beq (:id a) (:id a2)) (Bool.and (Nat.beq (:run a) (:run a2)) (tbl-all (current-members-ay as as2 a a2) (act-contrib a2)))))
