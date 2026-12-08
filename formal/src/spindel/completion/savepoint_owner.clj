(ns ^:ansatz/lean spindel.completion.savepoint-owner
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.savepoint-owner."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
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
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.i8 :refer :all]))

;; ---------------------------------------------------------------------------
;; The part savepoint-owner-alive
;;
;; 1. In words: every held savepoint resource z (`res-held`: kind savepoint, phase armed) has its owner below
;;    the allocator, and every run row with the owner's id is alive, has its `of` below the allocator, is no
;;    computation's run (no computation row has id `of`) and lists z in `resources`. `savepoint-owner-alive-rest`.
;; 2. View: comps (ids only), next-id, res, runs. Finer, column level: the run key `sv-run-key` (id, of,
;;    alive, resources).
;; 3. Exempt form: none at commit. Inside T14's local part and T12 the run dies before its resources are
;;    cancelled; the own proofs below close that gap within the composite (`sv-kill-cancel-res`).
;; 4. Cells: a run update that keeps the run key (the bundle's extra argument), or that parks the run (alive
;;    goes up); run, resource and computation deletes and Rule R's filter (fewer rows); inserts and `bump` (the
;;    allocator only grows; a new run's or computation's id is the allocator, above every owner and `of`);
;;    the computation edits of the edge cells keep the computation ids; a resource update that leaves the row
;;    unheld (cancel, fire).
;; 5. Content (:over): T14's local part and T12 (the run dies, then `cancel-res` cancels every held savepoint it
;;    lists; T12's computation branches complete a computation's run, which holds none), T17's arm (a new held
;;    savepoint of an alive task run, listed by `run-arm`), T15's ack (the acknowledged resource leaves its
;;    owner's list and the table). The facts from the path: the run is a row; T12's run has an entity (I1's R2,
;;    from the step's companion `i1-runs`, or the local retire's task); T17's run is alive and, for a savepoint,
;;    a task's run (transition's guard `arm-allowed`).
;; 6. Companions: i1-runs (R2, at T12).
;; ---------------------------------------------------------------------------

;; ===========================================================================
;; Part A. The predicate
;; ===========================================================================

(a/defn sv-run-ok [cs :- (List CompRow), n :- Nat, z :- ResRow, r :- RunRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) (:owner z)))
           (Bool.and (run-alive r) (Bool.and (Nat.blt (:of r) n)
                     (Bool.and (Bool.not (tbl-has comp-id (:of r) cs)) (nat-mem (:id z) (:resources r)))))))
(a/defn sv-res-ok [cs :- (List CompRow), rs :- (List RunRow), n :- Nat, z :- ResRow] Bool
  (Bool.or (Bool.not (res-held z)) (Bool.and (Nat.blt (:owner z) n) (tbl-all (sv-run-ok cs n z) rs))))
(a/defn sv-keys-ok [cs :- (List CompRow), rs :- (List RunRow), zs :- (List ResRow), n :- Nat] Bool
  (tbl-all (sv-res-ok cs rs n) zs))
(a/defn savepoint-owner-alive-rest [w :- World] Bool (sv-keys-ok (:comps w) (:runs w) (:res w) (:next-id w)))
(a/defn savepoint-owner-alive [w :- World] Bool (Bool.and (well-formed w) (savepoint-owner-alive-rest w)))

;; ---- runs: a run update keeps the run key, or parks the run (alive goes up); a delete; a new run above every owner
(a/structure SvRunKey [] (id Nat) (of Nat) (alive Bool) (resources (List Nat)))
(a/defn sv-run-key [r :- RunRow] SvRunKey (SvRunKey.mk (:id r) (:of r) (run-alive r) (:resources r)))
(a/structure SvUpKey [] (id Nat) (of Nat) (resources (List Nat)))
(a/defn sv-up-key [r :- RunRow] SvUpKey (SvUpKey.mk (:id r) (:of r) (:resources r)))

;; ===========================================================================
;; Part C. Own proofs: a run dies and its savepoints are cancelled; T17's arm; T15's ack
;; ===========================================================================

;; ---- cancel-res cancels every listed resource: a held row is either cancelled (its id is listed) or satisfies the part
(a/defn sv-clear [cs :- (List CompRow), rs :- (List RunRow), n :- Nat, L :- (List Nat), z :- ResRow] Bool
  (Bool.or (sv-res-ok cs rs n z) (nat-mem (:id z) L)))
(a/defn sv-arm-ok [cs :- (List CompRow), n :- Nat, q :- RunRow] Bool
  (Bool.and (run-alive q) (Bool.and (Nat.blt (:of q) n) (Bool.not (tbl-has comp-id (:of q) cs)))))

;; ===========================================================================
;; Part E. T21's wind-down leaves no run alive, so no held savepoint (with the part and I1's R1)
;;
;; The cascade cancels every run id of the world T21 starts from; the resource cancels and the closes before it
;; keep the run ids (`wind-start-run-ids`, `close-scope-keep-run-ids`). For each run q of the final world,
;; idle.clj Part G's `cascade-kill` at q's entity (every alive run of it is listed: all runs are) says q is dead.
;; ===========================================================================

(a/defn run-dead [q :- RunRow] Bool (Bool.not (run-alive q)))

;; no held savepoint after T21: its owner run exists (R1), is alive (the part), and no run is
(a/defn res-unheld [z :- ResRow] Bool (Bool.not (res-held z)))
