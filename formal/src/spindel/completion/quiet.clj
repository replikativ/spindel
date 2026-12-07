(ns ^:ansatz/lean spindel.completion.quiet
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.completion.quiet."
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
            [spindel.inv.base :refer :all]
            [spindel.completion.released :refer :all]
            [spindel.inv.i1-runs :refer [i1-runs]]
            [spindel.completion.savepoint-owner :refer :all]
            [spindel.inv.marks-step :refer [chain-to-marks-waiting]]))

;; Part A (released stays released, `stays-released`, `step-released`) is spindel.completion.released.

;; ===========================================================================
;; Part B. K: once released no pending activation, no pin and no host-creditor edge (the roots T21 revokes stay
;; revoked: T8, T22 and pin are refused by transition once released). The own publications (root 6) are GK's
;; savepoint clause, Part C: T21's wind-down (spindel#405) cancels the parked run of every pending publication, so
;; no savepoint stays armed and root 6 is empty once released.
;; ===========================================================================

(a/defn host-free [w :- World, e :- EdgeRow] Bool (Bool.or (Bool.not (:released w)) (not-host e)))
;; §3.1 root 5 (a pending activation) is a live root before release; T21 abandons it with the host's roots, so the
;; facts hold once released
(a/defn host-roots-revoked-pending-rest [w :- World] Bool
  (Bool.or (Bool.not (:released w))
   (Bool.and (Nat.beq (:pending-act w) 0) (Bool.and (nats-empty (:pins w)) (tbl-all not-host (:edges w))))))
;; C1 quiet half, step (1): once released, every computation, task and source has handle count 0
;; (T21 zeroes them; transition refuses handle-new and every creation once released, Q8)
(a/defn h0-c [c :- CompRow] Bool (Nat.beq (:handles c) 0))
(a/defn h0-t [t :- TaskRow] Bool (Nat.beq (:handles t) 0))
(a/defn h0-s [s :- SourceRow] Bool (Nat.beq (:handles s) 0))
(a/defn hz-all [w :- World] Bool
  (Bool.and (tbl-all h0-c (:comps w)) (Bool.and (tbl-all h0-t (:tasks w)) (Bool.and (tbl-all h0-s (:sources w)) (Nat.beq (:base w) 0)))))
(a/defn host-roots-revoked-handles-rest [w :- World] Bool (Bool.or (Bool.not (:released w)) (hz-all w)))
(a/defn host-roots-revoked-rest [w :- World] Bool (Bool.and (host-roots-revoked-pending-rest w) (host-roots-revoked-handles-rest w)))
(a/defn host-roots-revoked [w :- World] Bool (Bool.and (well-formed w) (host-roots-revoked-rest w)))
;; §4.3: a world not yet released (the frame GK's router rows take through a link's end)
(a/defn unreleased-rest [w :- World] Bool (Bool.not (:released w)))
(a/defn unreleased [w :- World] Bool (Bool.and (well-formed w) (unreleased-rest w)))
;; ---- T21: revoke, then zero every handle (the fold over the comp/task/source/pub ids)
(a/defn h0-or-c [ys :- (List Nat), c :- CompRow] Bool (Bool.or (h0-c c) (nat-mem (comp-id c) ys)))
(a/defn h0-or-t [ys :- (List Nat), t :- TaskRow] Bool (Bool.or (h0-t t) (nat-mem (task-id t) ys)))
(a/defn h0-or-s [ys :- (List Nat), s :- SourceRow] Bool (Bool.or (h0-s s) (nat-mem (source-id s) ys)))

;; ===========================================================================
;; Part C. GK's savepoint clause: once released, no resource is an armed savepoint (root 6 is empty). T21's
;; wind-down cancels every run (spindel#405); an armed savepoint's owner run is alive (the part
;; savepoint-owner-alive, spindel.completion.savepoint-owner) and exists (I1's R1), so none is left
;; (`t21-no-held-savepoint`). After T21 no step arms one (T17's guard `arm-allowed`), and a resource edit only
;; cancels, fires or deletes. A bundle of its own beside GK: inside T21 the world is released before its savepoints
;; are cancelled, so the clause is carried over T21 as a whole (an own proof), while GK goes through T21's pieces.
;; ===========================================================================

(a/defn savepoints-revoked-rest [w :- World] Bool (Bool.or (Bool.not (:released w)) (tbl-all res-unheld (:res w))))
(a/defn savepoints-revoked [w :- World] Bool (Bool.and (well-formed w) (savepoints-revoked-rest w)))

;; ===========================================================================
;; Part D. GK's router clause (§4.3, PR 10(b)): once released, no router is running and none has a `Router`
;; allowance, so the routers add no root (`router-roots` is empty, `router-kept` holds of none at base 0). T21's
;; wind-down zeroes every allowance (`zero-handles`) and ends with the sweep (`oblig-sweep`): every router still
;; running runs its obligation, :cancelled (the engine's `router-sweep!`). After T21 no step creates a router
;; (transition's `world-released` guards) or runs an obligation's state back to running, and a handle edit only
;; drops or zeroes one. A bundle of its own beside GK, as the savepoint clause: inside T21 the world is released
;; while its routers still run, so the clause is carried over T21 as a whole (`routers-winding` inside it).
;; ===========================================================================

(a/defn router-revoked [x :- RouterRow] Bool (Bool.and (Bool.not (Nat.beq (:state x) rs-running)) (Nat.beq (:handles x) 0)))
(a/defn routers-revoked-rest [w :- World] Bool (Bool.or (Bool.not (:released w)) (tbl-all router-revoked (:routers w))))
(a/defn routers-revoked [w :- World] Bool (Bool.and (well-formed w) (routers-revoked-rest w)))
;; inside T21, from the zeroing on: no allowance, and every router is stopped or its ID is one the sweep has yet
;; to visit (ys)
(a/defn router-winding [ys :- (List Nat), x :- RouterRow] Bool
  (Bool.and (Bool.or (Bool.not (Nat.beq (:state x) rs-running)) (nat-mem (:id x) ys)) (Nat.beq (:handles x) 0)))
(a/defn routers-winding-rest [ys :- (List Nat), w :- World] Bool (tbl-all (router-winding ys) (:routers w)))
(a/defn routers-winding [ys :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (routers-winding-rest ys w)))
;; T21's zeroing: a router's count is 0 or its ID is one the fold has yet to zero
(a/defn h0-r [x :- RouterRow] Bool (Nat.beq (:handles x) 0))
(a/defn h0-or-r [ys :- (List Nat), x :- RouterRow] Bool (Bool.or (h0-r x) (nat-mem (router-id x) ys)))
