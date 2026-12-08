(ns ^:ansatz/lean spindel.progress.casc
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.progress.casc."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

;; ===========================================================================
;; Part A. The cascade bundle
;; ===========================================================================

;; every run row whose id is an activation's run is alive (no activation of a done run)
(a/defn run-ok-for [x :- Nat, r :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id r) x)) (run-alive r)))
(a/defn act-run-ok [rs :- (List RunRow), a :- ActRow] Bool (tbl-all (run-ok-for (:run a)) rs))
(a/defn acts-alive [w :- World] Bool (tbl-all (act-run-ok (:runs w)) (:acts w)))

(a/defn run-any [r :- RunRow] Bool true)
(a/defn alive-cnt [w :- World] Nat (tbl-count run-alive (:runs w)))
(a/defn row-cnt [w :- World] Nat (tbl-count run-any (:runs w)))
(a/defn active-ids [w :- World] (List Nat) (tbl-scan comp-id comp-active (:comps w)))

;; bounds: #alive runs <= alive, #run rows <= rows, the non-idle computations' ids = active
(a/structure Bound [] (alive Nat) (rows Nat) (active (List Nat)))
(a/defn cascade-bound-rest [b :- Bound, w :- World] Bool
  (Bool.and (acts-alive w)
   (Bool.and (Nat.ble (alive-cnt w) (:alive b))
    (Bool.and (Nat.ble (row-cnt w) (:rows b)) (nat-list-eq (active-ids w) (:active b))))))
(a/defn cascade-bound [b :- Bound, w :- World] Bool (Bool.and (well-formed w) (cascade-bound-rest b w)))
(a/defn bound-of [w :- World] Bound (Bound.mk (alive-cnt w) (row-cnt w) (active-ids w)))

(a/defn runs-of [w :- World] (List RunRow) (:runs w))

(a/defn covers-ids [A :- Type :implicit, idf :- (=> A Nat), p :- (=> A Bool), ids :- (List Nat), a :- A] Bool
  (Bool.or (Bool.not (p a)) (reach-mem (idf a) ids)))

(a/defn act-covered-run [x :- Nat, ids :- (List Nat), rs :- (List RunRow), a :- ActRow] Bool
  (if (act-of-run x a) (reach-mem (:id a) ids) (act-run-ok rs a)))

;; Z#53: closing a source wakes its waiters (T9 fills resume parked runs), so the run rows change
;; (act parked -> active) but keep their ids
(a/defn run-ids [w :- World] (List Nat) (tbl-ids run-id (:runs w)))

;; ---- follow-up jobs: at most #alive runs + 1

(a/defn job-wt [n :- Nat, j :- Job] Nat (match j (jcancel r rep) 1 (jretire r) 1 (jclose s) (+ n 1)))
(a/defn jobs-wt [n :- Nat, js :- (List Job)] Nat (match js nil 0 (cons h t) (+ (job-wt n h) (jobs-wt n t))))
;; the potential: |jobs| + n #jclose + (n+1) #alive runs + n #run rows
(a/defn cascade-pot [n :- Nat, w :- World, js :- (List Job)] Nat
  (+ (jobs-wt n js) (+ (* (+ n 1) (alive-cnt w)) (* n (row-cnt w)))))

;; ---- counts

(a/defn act-cnt [w :- World] Nat (tbl-count comp-active (:comps w)))

;; the round bundle: well-formed, acts-alive, #alive runs <= a, #non-idle computations <= k
(a/defn round-bound [a :- Nat, k :- Nat, w :- World] Bool
  (Bool.and (well-formed w) (Bool.and (acts-alive w) (Bool.and (Nat.ble (alive-cnt w) a) (Nat.ble (act-cnt w) k)))))

(a/defn cascade-tail [w :- World, js :- (List Job)] (List Nat)
  (List.append Nat (rep-list (job-zeros js) (List.cons Nat 0 (tbl-ids run-id (:runs w))))
    (rep-list (tbl-ids run-id (:runs w))
              (List.cons Nat 0 (List.cons Nat 0 (List.append Nat (tbl-ids run-id (:runs w)) (tbl-ids run-id (:runs w))))))))
