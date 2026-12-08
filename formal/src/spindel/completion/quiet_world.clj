(ns ^:ansatz/lean spindel.completion.quiet-world
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.quiet-world."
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
            [spindel.progress.measures]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]
            [spindel.completion.quiet :refer :all]
            [spindel.completion.savepoint-owner :refer :all]
            [spindel.inv.i11]
            [spindel.inv.i1-scopes]
            [spindel.inv.i5]
            [spindel.inv.i1-owners]
            [spindel.inv.i1-runs :refer [i1-runs]]
            [spindel.inv.routers-live :refer [routers-live-rest]]
            [spindel.inv.i8]
            [spindel.inv.comp-facts]
            [spindel.inv.i14]
            [spindel.inv.i10]
            [spindel.completion.open-scopes :refer [open-scopes-have-runs-rest open-scopes-have-runs os-need hw]]
            [spindel.ledger :refer [task-complete task-held task-srow scope-complete]]))

;; ===========================================================================
;; Part A. cleanup-runs-exist: every cleanup entry's run is a run row
;; ===========================================================================

(a/defn cl-run [rs :- (List RunRow), c :- CleanupRow] Bool (tbl-has run-id (:run c) rs))
(a/defn cleanup-runs-exist-rest [w :- World] Bool (tbl-all (cl-run (:runs w)) (:cleanup w)))
(a/defn cleanup-runs-exist [w :- World] Bool (Bool.and (well-formed w) (cleanup-runs-exist-rest w)))

;; ===========================================================================
;; Part B. The closure lemma: a quiet world holds only scopes
;; ===========================================================================

;; I3 as a state fact: the filter keeps every id (after every accepted step, `step-i3-total`)
(a/defn i3 [w :- World] Bool (tbl-all (keep-fn w) (all-ids w)))
;; C1c (question 10): and every open non-root scope lies in a run's run-scope subtree (spindel.completion.open-scopes `open-scopes-have-runs-rest`);
;; GK's savepoint and router clauses (spindel.completion.quiet); a registered router obligation's worker has a live
;; run, or the world is unborn and the obligation owed (spindel.inv.routers-live)
(a/defn quiet-world-inv [w :- World] Bool
  (Bool.and (chain-to-marks-waiting w) (Bool.and (host-roots-revoked-rest w) (Bool.and (cleanup-runs-exist-rest w) (Bool.and (i3 w)
    (Bool.and (open-scopes-have-runs-rest w) (Bool.and (savepoint-owner-alive-rest w) (Bool.and (savepoints-revoked-rest w)
    (Bool.and (routers-revoked-rest w) (routers-live-rest w))))))))))

;; ---- uniqueness: a scope id is no other row's id
(a/defn other-has [w :- World, x :- Nat] Bool
  (Bool.or (tbl-has comp-id x (:comps w)) (Bool.or (tbl-has task-id x (:tasks w)) (Bool.or (tbl-has run-id x (:runs w))
  (Bool.or (tbl-has source-id x (:sources w)) (Bool.or (tbl-has edge-id x (:edges w)) (Bool.or (tbl-has act-id x (:acts w))
  (tbl-has resource-id x (:res w)))))))))

;; ---- the quiet hypotheses: released, no run, no fork marker (C1c stage B), quiet-world-inv
(a/defn qh [w :- World] Bool
  (Bool.and (quiet-world-inv w) (Bool.and (:released w) (Bool.and (nats-empty (tbl-ids run-id (:runs w))) (forks-nil (:forks w))))))

;; Theorem (closure): a quiet world with quiet-world-inv holds only scopes: no computation (tombstones
;; included), task, run, source, edge, activation, resource, cleanup entry or fork marker. It says nothing about
;; the world's own publications: they are host data outside `all-ids` (so outside I3's statement), and with no
;; resource left none of them is armed, so none is a root (`quiet-no-armed-pub`)
(a/defn only-scopes [w :- World] Prop
  (And (= (:comps w) (List.nil CompRow)) (And (= (:tasks w) (List.nil TaskRow)) (And (= (:runs w) (List.nil RunRow))
  (And (= (:sources w) (List.nil SourceRow)) (And (= (:edges w) (List.nil EdgeRow)) (And (= (:acts w) (List.nil ActRow))
  (And (= (:res w) (List.nil ResRow)) (And (= (:cleanup w) (List.nil CleanupRow))
  (= (:forks w) (List.nil ForkRow)))))))))))
