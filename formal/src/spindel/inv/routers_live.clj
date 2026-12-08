(ns ^:ansatz/lean spindel.inv.routers-live
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.routers-live."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.retain :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.i1-owners :refer :all]))

;; §4.3 routers: a router's close obligation is registered exactly while its row is running (the model has no
;; S-OBLIG table). A running router's worker task exists and has a live run (every end of that run raises the
;; obligation: T12, T14 and every cascade, T28), or the world is unborn and the obligation is owed (R-RT-8: raised
;; while unborn, it waits for the activation). A router that is not running names no worker (its transition and a
;; sealed router's row write 0), so a live run of a router's worker means that router is running. A part of
;; `quiet-world-inv`: an E4-released instance is exempt in layer 2 (`cq`; its owed obligations are dropped unexecuted).
;; The proof device: a running router's worker is the task its creation allocates, ID + 4 (`router-new-row`); with
;; the routers' distinct IDs (`routers-ok`) the running routers' workers are distinct (`workers-distinct`), the
;; property that matters: an obligation raised for a worker reaches its one router.
(a/defn worker-live [w :- World, k :- Nat] Bool (tbl-any (run-alive-of k) (:runs w)))
(a/defn router-live [w :- World, x :- RouterRow] Bool
  (if (Nat.beq (:state x) rs-running)
      (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
                (Bool.or (Bool.and (task-has w (:worker x)) (worker-live w (:worker x)))
                         (Bool.and (:unborn w) (nat-mem (:id x) (:owed w)))))
      (Nat.beq (:worker x) 0)))
(a/defn routers-live-rest [w :- World] Bool (tbl-all (router-live w) (:routers w)))
(a/defn routers-live [w :- World] Bool (Bool.and (well-formed w) (routers-live-rest w)))

;; two running routers have distinct workers
(a/defn worker-other [x :- RouterRow, y :- RouterRow] Bool
  (Bool.or (Bool.not (Nat.beq (:state y) rs-running)) (Bool.or (Nat.beq (:id y) (:id x)) (Bool.not (Nat.beq (:worker y) (:worker x))))))
(a/defn worker-own [rs :- (List RouterRow), x :- RouterRow] Bool
  (Bool.or (Bool.not (Nat.beq (:state x) rs-running)) (tbl-all (worker-other x) rs)))
(a/defn workers-distinct [w :- World] Bool (tbl-all (worker-own (:routers w)) (:routers w)))

;; ---------------------------------------------------------------------------
;; The part read through its view: the run keys (id, of, alive), the task keys (id, local), the router keys
;; (id, state, worker), `unborn`, `owed` and the allocator (routers-ok: IDs below it, no two alike).
;; ---------------------------------------------------------------------------

(a/structure TaskLK [] (id Nat) (local Bool))
(a/defn task-lk [t :- TaskRow] TaskLK (TaskLK.mk (:id t) (:local t)))
(a/defn task-lk-id [t :- TaskLK] Nat (:id t))
(a/defn task-lk-local [t :- TaskLK] Bool (:local t))
(a/defn task-lks [ts :- (List TaskRow)] (List TaskLK)
  (match ts nil (List.nil TaskLK) (cons h t) (List.cons TaskLK (task-lk h) (task-lks t))))
(a/structure RouterLK [] (id Nat) (state Nat) (worker Nat))
(a/defn router-lk [x :- RouterRow] RouterLK (RouterLK.mk (:id x) (:state x) (:worker x)))
(a/defn router-lk-id [x :- RouterLK] Nat (:id x))
(a/defn router-lks [xs :- (List RouterRow)] (List RouterLK)
  (match xs nil (List.nil RouterLK) (cons h t) (List.cons RouterLK (router-lk h) (router-lks t))))
(a/structure RLView [] (rks (List RunKey)) (tks (List TaskLK)) (xs (List RouterLK)) (unborn Bool) (owed (List Nat)) (n Nat))
(a/defn rl-view [w :- World] RLView
  (RLView.mk (run-keys (:runs w)) (task-lks (:tasks w)) (router-lks (:routers w)) (:unborn w) (:owed w) (:next-id w)))

(a/defn rk-live-of [k :- Nat, r :- RunKey] Bool (Bool.and (:alive r) (Nat.beq (:of r) k)))
(a/defn v-task [v :- RLView, k :- Nat] Bool (tbl-has task-lk-id k (:tks v)))
(a/defn v-local [v :- RLView, k :- Nat] Bool (opt-test task-lk-local (tbl-find task-lk-id k (:tks v))))
(a/defn v-live [v :- RLView, k :- Nat] Bool (tbl-any (rk-live-of k) (:rks v)))
(a/defn xk-live [v :- RLView, x :- RouterLK] Bool
  (if (Nat.beq (:state x) rs-running)
      (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
                (Bool.or (Bool.and (v-task v (:worker x)) (v-live v (:worker x)))
                         (Bool.and (:unborn v) (nat-mem (:id x) (:owed v)))))
      (Nat.beq (:worker x) 0)))

;; ---------------------------------------------------------------------------
;; Deferred within a step: the exempt form. A running router (worker ID + 4) may lack its witness when
;;   P  its worker is in P and is a task: the worker's run ended and its obligation is raised later in the
;;      step (T14's local part raises it at once, T12 after its cascade);
;;   L  (a flag) or QL (its ID is in QL), and its worker is a fork-local task (T28: under L the local runs retire, then
;;      `oblig-locals` visits the router IDs, held in QL until visited);
;;   O  its ID is in O (the activation: `act-owed` runs the owed obligations after clearing `unborn` and `owed`;
;;      a new router before its worker task).
;; ---------------------------------------------------------------------------

(a/defn xk-ex [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- RouterLK] Bool
  (Bool.and (Nat.beq (:state x) rs-running)
   (Bool.and (Nat.beq (:worker x) (+ (:id x) 4))
    (Bool.or (Bool.and (nat-mem (:worker x) P) (v-task v (:worker x)))
     (Bool.or (Bool.and (Bool.or L (nat-mem (:id x) QL)) (v-local v (:worker x)))
              (nat-mem (:id x) O))))))
(a/defn xk-live-x [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView, x :- RouterLK] Bool
  (Bool.or (xk-live v x) (xk-ex P QL O L v x)))
(a/defn xk-below [n :- Nat, x :- RouterLK] Bool (Nat.blt (:id x) n))
(a/defn rl-ok [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, v :- RLView] Bool
  (Bool.and (tbl-all (xk-below (:n v)) (:xs v))
   (Bool.and (nat-nodup (tbl-ids router-lk-id (:xs v))) (tbl-all (xk-live-x P QL O L v) (:xs v)))))
(a/defn routers-live-x-rest [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World] Bool (rl-ok P QL O L (rl-view w)))
(a/defn routers-live-x [P :- (List Nat), QL :- (List Nat), O :- (List Nat), L :- Bool, w :- World] Bool
  (Bool.and (well-formed w) (routers-live-x-rest P QL O L w)))
