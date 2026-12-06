(ns ^:ansatz/lean spindel.inv.i10
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i10."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.completion.released :refer :all]
            [spindel.inv.tomb :refer :all]))

;; ===========================================================================
;; Part A. Keys and the invariant
;; ===========================================================================

(a/structure I10CurrentRunKey [] (id Nat) (of Nat) (epoch Nat) (alive Bool) (wu Bool))
;; wu ("wound down"): the run is unwinding and the world is released (b = released), E2's exemption for
;; T21's wind-down (a cancelled current run still in cleanup)
(a/defn i10-current-run-key [b :- Bool, r :- RunRow] I10CurrentRunKey (I10CurrentRunKey.mk (:id r) (:of r) (:epoch r) (run-alive r) (Bool.and (run-unwinding r) b)))
(a/defn i10-current-run-key-id [k :- I10CurrentRunKey] Nat (:id k))
(a/structure I10CurrentCompKey [] (id Nat) (epoch Nat) (done Nat) (run Nat) (idle Bool))
(a/defn i10-current-comp-key [c :- CompRow] I10CurrentCompKey (I10CurrentCompKey.mk (:id c) (:epoch c) (:done-epoch c) (:run c) (:idle c)))
(a/defn i10-current-comp-key-id [k :- I10CurrentCompKey] Nat (:id k))
(a/structure I10CurrentTaskKey [] (id Nat) (run Nat))
(a/defn i10-current-task-key [t :- TaskRow] I10CurrentTaskKey (I10CurrentTaskKey.mk (:id t) (:run t)))
(a/defn i10-current-task-key-id [k :- I10CurrentTaskKey] Nat (:id k))
(a/defn i10-current-run-keys [b :- Bool, rs :- (List RunRow)] (List I10CurrentRunKey)
  (match rs nil (List.nil I10CurrentRunKey) (cons h t) (List.cons I10CurrentRunKey (i10-current-run-key b h) (i10-current-run-keys b t))))
(a/defn i10-current-comp-keys [cs :- (List CompRow)] (List I10CurrentCompKey)
  (match cs nil (List.nil I10CurrentCompKey) (cons h t) (List.cons I10CurrentCompKey (i10-current-comp-key h) (i10-current-comp-keys t))))
(a/defn i10-current-task-keys [ts :- (List TaskRow)] (List I10CurrentTaskKey)
  (match ts nil (List.nil I10CurrentTaskKey) (cons h t) (List.cons I10CurrentTaskKey (i10-current-task-key h) (i10-current-task-keys t))))

;; a run r of computation c: its epoch is at most C.epoch; a current run (R.epoch = C.epoch) is
;; C.run, C is not idle, and (`cur-fin`) the run is alive or C's result is of this epoch, unless C
;; is in the exempt list gxz (a computation demoted later in the same normalization round)
(a/defn cur-core [r :- I10CurrentRunKey, c :- I10CurrentCompKey, x :- Bool] Bool
  (Bool.or (Bool.not (Nat.beq (:of r) (:id c)))
   (Bool.and (Nat.ble (:epoch r) (:epoch c))
    (Bool.or (Bool.not (Nat.beq (:epoch r) (:epoch c)))
     (Bool.and (Nat.beq (:run c) (:id r)) (Bool.and (Bool.not (:idle c)) x))))))
(a/defn cur-fin [gxz :- (List Nat), r :- I10CurrentRunKey, c :- I10CurrentCompKey] Bool
  (Bool.or (reach-mem (:id c) gxz) (Bool.or (:alive r) (Bool.or (Nat.beq (:done c) (:epoch c)) (:wu r)))))
(a/defn cur-pair [gxz :- (List Nat), r :- I10CurrentRunKey, c :- I10CurrentCompKey] Bool (cur-core r c (cur-fin gxz r c)))
;; C.run names a run of C
(a/defn rof-pair [r :- I10CurrentRunKey, c :- I10CurrentCompKey] Bool
  (Bool.or (Nat.beq (:id r) 0) (Bool.or (Bool.not (Nat.beq (:id r) (:run c))) (Nat.beq (:of r) (:id c)))))
;; the runs in gkz are exempt (a run being retired: C.run is cleared before the row goes)
(a/defn rc-ok [gxz :- (List Nat), gkz :- (List Nat), r :- I10CurrentRunKey, c :- I10CurrentCompKey] Bool
  (Bool.or (reach-mem (:id r) gkz) (Bool.and (cur-pair gxz r c) (rof-pair r c))))
;; K.run names a run of K
(a/defn tof-pair [r :- I10CurrentRunKey, t :- I10CurrentTaskKey] Bool
  (Bool.or (Nat.beq (:id r) 0) (Bool.or (Bool.not (Nat.beq (:id r) (:run t))) (Nat.beq (:of r) (:id t)))))
(a/defn i10-current-run-ok [gxz :- (List Nat), gkz :- (List Nat), cks :- (List I10CurrentCompKey), tks :- (List I10CurrentTaskKey), n :- Nat, r :- I10CurrentRunKey] Bool
  (Bool.and (tbl-all (rc-ok gxz gkz r) cks) (Bool.and (tbl-all (tof-pair r) tks) (Nat.blt (:of r) n))))
(a/defn below0 [n :- Nat, x :- Nat] Bool (Bool.or (Nat.beq x 0) (Nat.blt x n)))
(a/defn i10-current-comp-ok [n :- Nat, c :- I10CurrentCompKey] Bool (Bool.and (Nat.ble 1 (:epoch c)) (below0 n (:run c))))
(a/defn i10-current-task-ok [n :- Nat, t :- I10CurrentTaskKey] Bool (below0 n (:run t)))
(a/defn i10-current-exempt-keys-ok [gxz :- (List Nat), gkz :- (List Nat), rks :- (List I10CurrentRunKey), cks :- (List I10CurrentCompKey), tks :- (List I10CurrentTaskKey), n :- Nat] Bool
  (Bool.and (tbl-all (i10-current-run-ok gxz gkz cks tks n) rks) (Bool.and (tbl-all (i10-current-comp-ok n) cks) (tbl-all (i10-current-task-ok n) tks))))
(a/defn i10-current-exempt-rest [gxz :- (List Nat), gkz :- (List Nat), w :- World] Bool
  (i10-current-exempt-keys-ok gxz gkz (i10-current-run-keys (:released w) (:runs w)) (i10-current-comp-keys (:comps w)) (i10-current-task-keys (:tasks w)) (:next-id w)))
(a/defn i10-current-exempt [gxz :- (List Nat), gkz :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (i10-current-exempt-rest gxz gkz w)))

(a/defn i10-current-run-key-up [k :- I10CurrentRunKey] I10CurrentRunKey (I10CurrentRunKey.mk (:id k) (:of k) (:epoch k) true (:wu k)))
(a/defn i10-current-run-key-down [k :- I10CurrentRunKey] I10CurrentRunKey (I10CurrentRunKey.mk (:id k) (:of k) (:epoch k) false (:wu k)))
;; a run cancelled in a released world (T21's wind-down): done, unwinding, released
(a/defn i10-current-run-key-wound [k :- I10CurrentRunKey] I10CurrentRunKey (I10CurrentRunKey.mk (:id k) (:of k) (:epoch k) false true))

;; a run made done: harmless when it is no current run of a computation outside gxz
(a/defn nc-c [gxz :- (List Nat), r :- I10CurrentRunKey, c :- I10CurrentCompKey] Bool
  (Bool.or (reach-mem (:id c) gxz) (Bool.or (Bool.not (Nat.beq (:of r) (:id c))) (Bool.not (Nat.beq (:epoch r) (:epoch c))))))

(a/defn dn-ok [gxz :- (List Nat), x :- Nat, cks :- (List I10CurrentCompKey), r :- I10CurrentRunKey] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) x)) (tbl-all (nc-c gxz r) cks)))

;; ---- the world keys

(a/structure I10CurrentView [] (rks (List I10CurrentRunKey)) (cks (List I10CurrentCompKey)) (tks (List I10CurrentTaskKey)) (n Nat))
(a/defn i10-current-view [w :- World] I10CurrentView (I10CurrentView.mk (i10-current-run-keys (:released w) (:runs w)) (i10-current-comp-keys (:comps w)) (i10-current-task-keys (:tasks w)) (:next-id w)))

;; a fresh computation (id = next-id) has epoch >= 1 and no run (T3: epoch 1, run none)
(a/defn fresh-ck [c :- CompRow] Bool (Bool.and (Nat.beq (:run c) 0) (Nat.ble 1 (:epoch c))))

(a/defn demand-ck [k :- I10CurrentCompKey] I10CurrentCompKey
  (I10CurrentCompKey.mk (:id k) (if (Nat.beq (:done k) 0) (:epoch k) (+ (:epoch k) 1)) (:done k) (:run k) false))

;; ===========================================================================
;; Part C. Transport: pair predicates over (id, of, epoch) of runs and (id, epoch, idle) of
;; computations, kept by every edit of the cascade, the cut and the entry (no run or computation
;; is created there, epochs and idleness do not change)
;; ===========================================================================

(a/structure RS10 [] (id Nat) (of Nat) (epoch Nat))
(a/defn rs10 [r :- RunRow] RS10 (RS10.mk (:id r) (:of r) (:epoch r)))
(a/defn rs10-id [k :- RS10] Nat (:id k))
(a/structure CS10 [] (id Nat) (epoch Nat) (idle Bool))
(a/defn cs10 [c :- CompRow] CS10 (CS10.mk (:id c) (:epoch c) (:idle c)))
(a/defn cs10-id [k :- CS10] Nat (:id k))
(a/defn rs10s [rs :- (List RunRow)] (List RS10)
  (match rs nil (List.nil RS10) (cons h t) (List.cons RS10 (rs10 h) (rs10s t))))
(a/defn cs10s [cs :- (List CompRow)] (List CS10)
  (match cs nil (List.nil CS10) (cons h t) (List.cons CS10 (cs10 h) (cs10s t))))

(a/defn cs-step [c :- CS10] CS10 (CS10.mk (:id c) (+ (:epoch c) 1) (:idle c)))
(a/defn i10-current-transport-row [nqr :- (=> RS10 CS10 Bool), cks :- (List CS10), r :- RS10] Bool (tbl-all (nqr r) cks))
(a/defn nqk [nqr :- (=> RS10 CS10 Bool), nqc :- (=> CS10 Bool), rks :- (List RS10), cks :- (List CS10)] Bool
  (Bool.and (tbl-all (i10-current-transport-row nqr cks) rks) (tbl-all nqc cks)))
(a/defn i10-current-transport-rest [nqr :- (=> RS10 CS10 Bool), nqc :- (=> CS10 Bool),
                 nqm :- (forall [r :- RS10, c :- CS10] (=> (= (nqr r c) true) (= (nqr r (cs-step c)) true))),
                       nqcm :- (forall [c :- CS10] (=> (= (nqc c) true) (= (nqc (cs-step c)) true))), w :- World] Bool
  (nqk nqr nqc (rs10s (:runs w)) (cs10s (:comps w))))
(a/defn i10-current-transport [nqr :- (=> RS10 CS10 Bool), nqc :- (=> CS10 Bool),
         nqm :- (forall [r :- RS10, c :- CS10] (=> (= (nqr r c) true) (= (nqr r (cs-step c)) true))),
         nqcm :- (forall [c :- CS10] (=> (= (nqc c) true) (= (nqc (cs-step c)) true))), w :- World] Bool
  (Bool.and (well-formed w) (i10-current-transport-rest nqr nqc nqm nqcm w)))

(a/structure KS10 [] (rks (List RS10)) (cks (List CS10)))
(a/defn ks10 [w :- World] KS10 (KS10.mk (rs10s (:runs w)) (cs10s (:comps w))))

;; ===========================================================================
;; Part D. Runs made done (cancel, complete): the cascade with its job condition
;; ===========================================================================

;; job condition: run x is no current run of a computation outside gxz (stated with `<`, which an
;; epoch step keeps)
(a/defn nc-cs [gxz :- (List Nat), r :- RS10, c :- CS10] Bool
  (Bool.or (reach-mem (:id c) gxz) (Bool.or (Bool.not (Nat.beq (:of r) (:id c))) (Nat.blt (:epoch r) (:epoch c)))))
(a/defn nc-run [gxz :- (List Nat), gkz :- (List Nat), x :- Nat, r :- RS10, c :- CS10] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) x)) (Bool.or (reach-mem (:id r) gkz) (nc-cs gxz r c))))
(a/defn tt-c [c :- CS10] Bool true)

(a/defn ncw [gxz :- (List Nat), gkz :- (List Nat), x :- Nat, w :- World] Bool (nqk (nc-run gxz gkz x) tt-c (rs10s (:runs w)) (cs10s (:comps w))))

;; a run made done whose rows (id x) are exempt or no current run outside gxz
(a/defn dn2-ok [gxz :- (List Nat), gkz :- (List Nat), x :- Nat, cks :- (List I10CurrentCompKey), r :- I10CurrentRunKey] Bool
  (Bool.or (reach-mem (:id r) gkz) (dn-ok gxz x cks r)))

;; ---- the job list condition

;; a cancel job: its run is no current run of a computation outside gxz (ncw), or the world is released (T21's
;; wind-down cancels every run; the cancelled current run is then wound down, E2's wu)
(a/defn ncr [gxz :- (List Nat), gkz :- (List Nat), x :- Nat, w :- World] Bool (Bool.or (ncw gxz gkz x w) (:released w)))
(a/defn job-ok [gxz :- (List Nat), gkz :- (List Nat), w :- World, j :- Job] Bool
  (match j (jcancel x rep) (ncr gxz gkz x w) (jretire x) true (jclose s) true))

;; ---- T13 retire: C.run cleared before the row goes (the run is exempt in between)

(a/defn idq [x :- Nat, Q :- (=> I10CurrentCompKey Bool), k :- I10CurrentCompKey] Bool (Bool.or (Bool.not (Nat.beq (:id k) x)) (Q k)))

(a/defn ck-clear [k :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id k) (:epoch k) (:done k) 0 (:idle k)))

(a/defn id-lt [n :- Nat, k :- I10CurrentRunKey] Bool (Nat.blt (:id k) n))

;; an existing run against an updated row of cid: it is not current there (its epoch is below)
(a/defn old-below [cid :- Nat, ep :- Nat, r :- I10CurrentRunKey] Bool
  (Bool.or (Bool.not (Nat.beq (:of r) cid)) (Nat.blt (:epoch r) ep)))


(a/defn newok [cid :- Nat, n :- Nat, ep :- Nat, g :- (=> I10CurrentCompKey I10CurrentCompKey), k :- I10CurrentCompKey] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) cid))
   (Bool.and (Nat.beq (:run (g k)) n) (Bool.and (Bool.not (:idle (g k)))
    (Bool.and (Nat.ble ep (:epoch (g k))) (Nat.ble (:epoch k) (:epoch (g k))))))))

(a/defn old-k [cid :- Nat, n :- Nat, ep :- Nat, g :- (=> I10CurrentCompKey I10CurrentCompKey), r :- I10CurrentRunKey, k :- I10CurrentCompKey] Bool
  (Bool.and (newok cid n ep g k) (Bool.or (Bool.not (Nat.beq (:id k) cid)) (old-below cid (:epoch (g k)) r))))
(a/defn old-row [gkz :- (List Nat), cid :- Nat, n :- Nat, ep :- Nat, g :- (=> I10CurrentCompKey I10CurrentCompKey), cks :- (List I10CurrentCompKey), r :- I10CurrentRunKey] Bool
  (Bool.or (reach-mem (:id r) gkz) (tbl-all (old-k cid n ep g r) cks)))

(a/defn bool-eq [a :- Bool, b :- Bool] Bool (Bool.and (Bool.or (Bool.not a) b) (Bool.or (Bool.not b) a)))
(a/defn ck-eq [a :- CompRow, b :- CompRow] Bool
  (Bool.and (Nat.beq (:epoch a) (:epoch b)) (Bool.and (Nat.beq (:done-epoch a) (:done-epoch b))
   (Bool.and (Nat.beq (:run a) (:run b)) (bool-eq (:idle a) (:idle b))))))

;; ---- T11: computation C keeps its epoch (or a later one), stays awake, and has no run at its
;; epoch through the predecessor's cancel, the cut and the entry (transport bundle instance)

(a/defn kc-r [gkz :- (List Nat), cid :- Nat, ep :- Nat, r :- RS10, k :- CS10] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) cid))
   (Bool.or (Bool.not (Nat.beq (:of r) cid)) (Bool.or (Nat.blt (:epoch r) ep) (reach-mem (:id r) gkz)))))
(a/defn kc-c [cid :- Nat, ep :- Nat, k :- CS10] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) cid)) (Bool.and (Nat.ble ep (:epoch k)) (Bool.not (:idle k)))))

(a/defn ck-set-run [n :- Nat, x :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id x) (:epoch x) (:done x) n (:idle x)))

;; ---- T4: a new task n with its run n + 1 (no computation has id n)

(a/defn cid-lt [n :- Nat, k :- I10CurrentCompKey] Bool (Nat.blt (:id k) n))

(a/defn ck-done [e :- Nat, k :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id k) (:epoch k) e (:run k) (:idle k)))

(a/defn ck-start [n :- Nat, k :- I10CurrentCompKey] I10CurrentCompKey
  (I10CurrentCompKey.mk (:id k) (if (Bool.and (:idle k) (Bool.not (Nat.beq (:done k) 0))) (+ (:epoch k) 1) (:epoch k)) (:done k) n false))

;; ---- the raw transition with nothing exempt: bundle i10-current = i10-current-exempt [] [] (T5 is proved there; every
;; other transition lemma is G10's, instantiated)

(a/defn i10-current [w :- World] Bool (i10-current-exempt (List.nil Nat) (List.nil Nat) w))
;; i10-current's rest part, for the tree (Q := i10-current-rest): i10-current-exempt's at empty exempt lists
(a/defn i10-current-rest [w :- World] Bool (i10-current-exempt-rest (List.nil Nat) (List.nil Nat) w))

;; ===========================================================================
;; Part H. Demotion: computation cid (exempt) ends with no current run (epoch step, or none
;; was current), then leaves the exempt list
;; ===========================================================================

(a/defn nc0 [gkz :- (List Nat), cid :- Nat, r :- I10CurrentRunKey, k :- I10CurrentCompKey] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) cid)) (Bool.or (Bool.not (Nat.beq (:of r) (:id k)))
   (Bool.or (Nat.blt (:epoch r) (:epoch k)) (reach-mem (:id r) gkz)))))
(a/defn nc0s [gkz :- (List Nat), cid :- Nat, r :- RS10, k :- CS10] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) cid)) (Bool.or (Bool.not (Nat.beq (:of r) (:id k)))
   (Bool.or (Nat.blt (:epoch r) (:epoch k)) (reach-mem (:id r) gkz)))))
(a/defn nck [gkz :- (List Nat), cid :- Nat, rks :- (List I10CurrentRunKey), cks :- (List I10CurrentCompKey)] Bool
  (tbl-all (fn [r :- I10CurrentRunKey] (tbl-all (nc0 gkz cid r) cks)) rks))

;; after the epoch step of cid: no run is current for cid (run epochs are at most the old epoch)
(a/defn ck-step [k :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id k) (+ (:epoch k) 1) (:done k) (:run k) (:idle k)))

;; demoted to idle: C.run := none, idle (no run is current for it)
(a/defn ck-idle [k :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id k) (:epoch k) (:done k) 0 true))

;; C1 Q6: the tombstone keeps C.run (stale), epoch and done-epoch; it is not idle
(a/defn ck-tomb [k :- I10CurrentCompKey] I10CurrentCompKey (I10CurrentCompKey.mk (:id k) (:epoch k) (:done k) (:run k) false))

;; ---- the combined bundle: P3's chain-start and i10-current

(a/defn chain-to-i10-current [w :- World] Bool (Bool.and (chain-start w) (i10-current w)))
