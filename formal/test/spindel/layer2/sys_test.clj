(ns spindel.layer2.sys-test
  "Loading spindel.layer2.sys kernel-checks the system of worlds (notes/LAYER2.md): every live world
  keeps the layer-1 bundle through a step, a fork, the fix-up of inherited resources and a drop, and
  a step or a fork changes no other cell."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [spindel.engine :as en]
            [spindel.proof.engine]
            [spindel.oracle :as o]
            [spindel.state :as s]
            [spindel.proof.state]
            [spindel.ledger :as lg]
            [spindel.layer2.fork-signal]
            [spindel.proof.layer2.fork-signal]
            [spindel.layer2.sys :as sys]
            [spindel.proof.layer2.sys]
            [spindel.retain :as retain]
            [spindel.proof.retain]
            [spindel.trust :as trust]
            [ansatz.surface.pp :as pp]
            [clojure.string :as str]
            [spindel.layer2.top]
            [spindel.proof.layer2.top]
            [spindel.proof.inv.i15]
            [spindel.proof.inv.i15-witness]))

(def theorems
  '[sinv-put step-frame sinv-step fork-refused fork-effect-refused fork-frame fork-copy sinv-fork chain-to-marks-waiting-fork-effect-world
    fork-effect-frame sinv-fork-effect
    chain-to-marks-waiting-fire-ack chain-to-marks-waiting-wake-one chain-to-marks-waiting-wake-all sinv-wake
    sinv-drop sinv-init pinv-publish sinv-resume instantiate-frame instantiate-copy instantiate-indep
    sinv-instantiate sinv-activate activate-born activate-once pinv-dispose sinv-abandon rinv-abandon
    chain-to-marks-waiting-items-run chain-to-marks-waiting-merge-world merge-refused diff-ids-self merge-unchanged merge-frame sinv-merge
    sinv-idle-release drop-step-comm
    cinv-step-q cinv-wake-q cinv-resume-q cinv-merge-q cinv-publish-q cinv-abandon-q
    qsinv-init qpinv-none qsinv-step qsinv-wake qsinv-resume qsinv-merge qsinv-publish qsinv-abandon qsinv-accept
    qsinv-complete qsinv-drop qsinv-idle-release qsinv-release-unborn qsinv-activate qsinv-fork qsinv-fork-effect
    qsinv-instantiate qpinv-publish qpinv-dispose
    ;; C1c stage A, proof stage
    jinv-init jinv-join jinv-deliver jinv-withdraw jinv-complete jinv-step jinv-publish jinv-abandon jinv-wake jinv-accept
    jinv-release-unborn jinv-drop jinv-idle-release jinv-resume jinv-activate jinv-merge jinv-fork jinv-fork-effect
    jinv-instantiate deliver-pending sinv-join sinv-deliver sinv-withdraw qsinv-join qsinv-deliver qsinv-withdraw
    cinv-join cinv-deliver cinv-withdraw once-deliver once-withdraw once-complete once-join final-stays
    complete-born-ledger born-complete-delivered born-abandon-none
    ;; C1c stage B, proof stage (HB discharged: the three are layer-1 items)
    owned-done-none drain-none own-released internal-refused hb-step hb-own hb-owned-done hb-drain own-is-step owned-done-is-step
    drain-clean sys-drain-clean fold-del-out markers-gone-rule-r
    well-formed-t-own well-formed-t-owned-done well-formed-t-drain root-scope-reserved-t-own refs-not-edges-t-own well-formed-fork-del well-formed-fork-ins-fresh fork-del-ids-ok
    sinv-own sinv-owned-done sinv-drain qsinv-own qsinv-owned-done qsinv-drain cinv-own cinv-owned-done cinv-drain
    jinv-own jinv-owned-done jinv-drain complete-no-markers
    ;; C2: seal, resolver, transfer (R6), descendant (R2)
    chain-to-marks-waiting-cstep rel-cstep qid-cstep quiet-world-inv-cstep sealed-write sinv-seal cinv-seal qsinv-seal jinv-seal
    merge-out-world merge-unsealed writes-refused writes-default-ok writes-default-no run-wr merge-default
    merge-release-refused sinv-merge-release cinv-merge-release-q qsinv-merge-release jinv-merge-release
    descendant-refl descendant-fork descendant-par par-xfer-reserve par-xfer-move descendant-xfer-reserve
    descendant-xfer-move
    tbl-all-nat-del cinv-disown-any sinv-xfer-reserve cinv-xfer-reserve qsinv-xfer-reserve jinv-xfer-reserve
    sinv-xfer-move cinv-xfer-move qsinv-xfer-move jinv-xfer-move
    sinv-unseal cinv-unseal qsinv-unseal jinv-unseal merge-seal-same
    ;; correctness stage 1: layer 2 on the top invariant `inv` (spindel.top), the system reachability
    inv-cstep inv-fire-ack inv-wake-one inv-wake-all inv-fork-effect-world inv-items-run inv-merge-world
    sinv-live-inv sysinv-mk sys-reach-inv
    ;; index freshness (review 2026-12-03)
    cfresh-put cfresh-mono cfresh-alloc cfresh-init cfresh-step cfresh-complete cfresh-fork cfresh-wake cfresh-skip
    cfresh-accept cfresh-drop cfresh-fork-effect-g cfresh-resume cfresh-abandon cfresh-instantiate-g cfresh-activate
    cfresh-merge cfresh-merge-release cfresh-seal cfresh-unseal cfresh-idle-release cfresh-release-unborn cfresh-join
    cfresh-deliver cfresh-withdraw cfresh-reown cfresh-disown cfresh-xfer-reserve cfresh-xfer-move cfresh-own
    cfresh-owned-done cfresh-drain cfresh-retire pfresh-none pfresh-publish pfresh-dispose
    sys-reach-fresh reach-unused-cell-dead reach-cell-zero-dead reach-unused-pub-dead])

(deftest theorems-kernel-checked
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))

;; The invariant theorems hold of refused transitions too (a refusal changes nothing), so the
;; compiled model is run: a published savepoint parks its run on an armed resource, a resume
;; (or an instance's activation) makes the run active outside its slice, and the child of a fork
;; effect starts with its run resumed. `arm` admits the savepoint kind, so the savepoint statements are not
;; empty; another kind layer 1 does not arm is refused.
(deftest savepoint-and-fork-effect-are-not-refused
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        run (fn [w] ((juxt :act :slice :resources) (s/run-find w (:id r))))
        z (:next-id w1)
        p (en/world-step w1 (sys/publish-item (:stamp r) 0 z))
        w2 (:world p)]
    (is (= [s/act-active true nil] (run w1)) "the run holds its slice")
    (is (true? (:accepted p)) "publish is accepted")
    (is (false? (:accepted (en/world-step w1 (it :arm (:stamp r) s/rk-native 0 z)))) "a resource kind layer 1 does not arm is refused")
    (is (= [s/act-parked false [z]] (run w2)) "the run is parked on the savepoint")
    (is (= [[z s/rk-savepoint s/rp-armed]] (map (juxt :id :kind :phase) (:res w2))))
    (is (= [z] (map :id (:pubs w2))) "an own publication, keyed by the savepoint resource (§3.1 root 6)")
    (is (some #{z} (retain/roots w2)) "and a root while armed")
    (let [w3 (sys/fire-ack w2 z s/res-ok 7)]
      (is (= [s/act-active false nil] (run w3)) "resumed: active, outside its slice")
      (is (empty? (:res w3))) (is (empty? (:acts w3)))
      (is (true? (:accepted (en/world-step w3 (it :schedule (:id r))))) "and schedulable"))
    (let [wf (sys/fork-effect-world w1 (:stamp r) 0 7)]
      (is (= [s/act-active false nil] (run wf)) "the fork effect's child: the run resumed at the effect")
      (is (empty? (:res wf)))
      (is (true? (:accepted (en/world-step wf (it :schedule (:id r)))))))))

;; S2/S7/S9 after spindel#405: resume and abandon act only on a pending publication (its savepoint armed in its
;; world); abandon keeps the basis (it still instantiates), dispose drops it.
(deftest publication-pending-guard
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        z (:next-id w1)
        w2 (:world (en/world-step w1 (sys/publish-item (:stamp r) 0 z)))
        cells (fn [_] (sys/->Cell w2 true 1 1 [] false 0 [] false [] [] false false w2 false true))
        pubs (fn [_] (sys/->Pub 1 z (:id r) w2 true true))
        ab (sys/sys-abandon cells pubs 0)]
    (is (true? (sys/pub-pending cells pubs 0)) "published: pending")
    (is (not= (:world (cells 1)) (:world (ab 1))) "abandon of a pending publication cancels its run")
    (is (false? (sys/pub-pending ab pubs 0)) "and ends it")
    (is (= (ab 1) ((sys/sys-resume ab pubs 0 7) 1)) "a resume after it changes nothing")
    (is (= (ab 1) ((sys/sys-abandon ab pubs 0) 1)) "nor does a second abandon")
    (is (true? (:live (pubs 0))) "the basis stays: it still instantiates")
    (is (false? (:live ((sys/pubs-dispose pubs 0) 0))) "dispose drops it")
    (let [rs (sys/sys-resume cells pubs 0 7)]
      (is (false? (sys/pub-pending rs pubs 0)) "a resume ends it too")
      (is (= (rs 1) ((sys/sys-abandon rs pubs 0) 1)) "and an abandon after it changes nothing"))))

;; Review 2026-12-03: a publish is recorded only when its arm is accepted. The reviewer's cases: an empty world (no
;; run with the stamp), a stale fresh id, a released world; each arm is refused, and the refused publish changes
;; neither the cell nor the publications (no live publication without an armed savepoint, no instance that could
;; never activate). The accepted control records a live, used, pending publication.
(deftest publish-admission
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        cell (fn [w] (sys/->Cell w true 0 0 [] false 0 [] false [] [] false false w false true))
        no-pubs (fn [_] (sys/->Pub 0 0 0 s/empty-world false false))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        wr (:world (en/world-step w1 (it :release-world)))
        publish (fn [w st fresh]
                  (let [cells (fn [_] (cell w))]
                    {:arm (:accepted (en/world-step w (sys/publish-item st 0 fresh)))
                     :cells (sys/sys-publish cells 1 st 0 fresh)
                     :pubs (sys/pubs-publish cells no-pubs 1 0 st 0 fresh)
                     :before cells}))]
    (doseq [[label w st fresh] [[:empty-world s/empty-world 5 (:next-id s/empty-world)]
                                [:stale-fresh-id w1 (:stamp r) (+ 3 (:next-id w1))]
                                [:released-world wr (:stamp r) (:next-id wr)]]]
      (let [{:keys [arm cells pubs before]} (publish w st fresh)]
        (testing (name label)
          (is (false? arm) "the arm is refused")
          (is (= (before 1) (cells 1)) "the cell is unchanged")
          (is (= (map no-pubs (range 3)) (map pubs (range 3))) "no publication is recorded")
          (is (false? (:live (pubs 0)))))))
    (let [{:keys [arm cells pubs]} (publish w1 (:stamp r) (:next-id w1))]
      (is (true? arm) "control: the arm is accepted")
      (is (= [true true (:next-id w1)] ((juxt :live :used :res) (pubs 0))) "a live, used publication")
      (is (true? (sys/pub-pending cells pubs 0)) "its savepoint is armed"))))

;; the refused retry: a second publish at a live publication's index while its run is parked. The arm is refused,
;; so nothing changes (the unconditional insert of the base replaced the pending publication here)
(deftest publish-refused-retry-changes-nothing
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        z (:next-id w1)
        c0 (fn [_] (sys/->Cell w1 true 0 0 [] false 0 [] false [] [] false false w1 false true))
        no-pubs (fn [_] (sys/->Pub 0 0 0 s/empty-world false false))
        c1 (sys/sys-publish c0 1 (:stamp r) 0 z)
        p1 (sys/pubs-publish c0 no-pubs 1 0 (:stamp r) 0 z)
        z2 (:next-id (:world (c1 1)))
        c2 (sys/sys-publish c1 1 (:stamp r) 0 z2)
        p2 (sys/pubs-publish c1 p1 1 0 (:stamp r) 0 z2)]
    (is (true? (sys/pub-pending c1 p1 0)) "the first publication is pending")
    (is (false? (:accepted (en/world-step (:world (c1 1)) (sys/publish-item (:stamp r) 0 z2)))) "the retry's arm is refused")
    (is (= (p1 0) (p2 0)) "the publication is not overwritten")
    (is (= (c1 1) (c2 1)))
    (is (true? (sys/pub-pending c2 p2 0)) "it stays pending")))

;; The allocation premises of `SysReach` (review 2026-12-03, PR #413). `sysreach-allocation-premises` pins that the
;; constructors carry them; the `admits-*` functions restate each constructor's premises (with `:used`, and without
;; it as the constructors stood before), so the tests below separate a fresh allocation from an overwrite by an
;; otherwise admissible operation.
(def ^:private cell-used ".15 Bool.false") ; Cell field 15 is `used`
(def ^:private pub-used ".5 Bool.false")   ; Pub field 5 is `used`
(defn- ctor-type [n] (pp/pp (trust/env) (.type (trust/lookup n))))
(deftest sysreach-allocation-premises
  (doseq [c '[SysReach.fork SysReach.fork-effect SysReach.instantiate]]
    (is (str/includes? (ctor-type c) (str "@Eq.{1} Bool (cells m)" cell-used)) (str c ": the target cell index is unused")))
  (is (str/includes? (ctor-type 'SysReach.publish) (str "@Eq.{1} Bool (pubs p)" pub-used)) "publish: the publication index is unused")
  (is (str/includes? (ctor-type 'SysReach.init) (str "@Eq.{1} Bool (cells 0).15 Bool.true")) "init: index 0 is reserved"))

(defn- kids-free? [cells m] (every? (fn [j] (not-any? #{m} (:kids (cells j)))) (range 10)))
(defn- admits-fork-old? [cells k m]
  (boolean (and (:live (cells k)) (kids-free? cells m) (not (:rpend (cells k))) (not (:released (:world (cells k)))))))
(defn- admits-fork? [cells k m] (and (admits-fork-old? cells k m) (not (:used (cells m)))))
(defn- admits-publish-old? [cells k] (boolean (and (:live (cells k)) (not (:rpend (cells k))))))
(defn- admits-publish? [cells pubs k p] (and (admits-publish-old? cells k) (not (:used (pubs p)))))

;; publish at a nonzero cell; after resume and reschedule the run arms again, an eligible second publish. Into the
;; used index it would replace the first publication (`pubs-publish` itself does not check): the premise excludes it.
;; Into a fresh index it is admitted, and the first publication stays.
(deftest publish-index-admission
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        free (sys/->Cell s/empty-world false 0 0 [] false 0 [] false [] [] false false s/empty-world false false)
        c0 (fn [k] (case (long k) 0 (assoc free :used true) 1 (sys/->Cell w1 true 0 0 [] false 0 [] false [] [] false false w1 false true) free))
        no-pubs (fn [_] (sys/->Pub 0 0 0 s/empty-world false false))
        z (:next-id w1)
        c1 (sys/sys-publish c0 1 (:stamp r) 0 z)
        p1 (sys/pubs-publish c0 no-pubs 1 0 (:stamp r) 0 z)
        c2 (-> (sys/sys-resume c1 p1 0 7) (sys/sys-step 1 (it :schedule (:id r))))
        z2 (:next-id (:world (c2 1)))]
    (is (true? (admits-publish? c0 no-pubs 1 0)) "the first publish: fresh index, admitted")
    (is (= [true true 1 z] ((juxt :live :used :cell :res) (p1 0))))
    (is (true? (:accepted (en/world-step (:world (c2 1)) (sys/publish-item (:stamp r) 0 z2)))) "the second arm is eligible")
    (testing "into the used index 0"
      (is (true? (admits-publish-old? c2 1)) "the constructor before the review admitted it")
      (is (false? (admits-publish? c2 p1 1 0)) "the unused-index premise excludes it")
      (is (= z2 (:res ((sys/pubs-publish c2 p1 1 0 (:stamp r) 0 z2) 0))) "it would have replaced the first publication"))
    (testing "into the fresh index 1"
      (let [p2 (sys/pubs-publish c2 p1 1 1 (:stamp r) 0 z2)]
        (is (true? (admits-publish? c2 p1 1 1)))
        (is (= [true true 1 z2] ((juxt :live :used :cell :res) (p2 1))))
        (is (= (p1 0) (p2 0)) "the first publication stays")))
    (is (true? (:used ((sys/pubs-dispose p1 0) 0))) "a disposed index stays used, so it stays excluded")))

;; fork targets: a live root (the reviewer's trace) and a dropped cell satisfy every premise the constructor had
;; before the review; the unused-index premise excludes both. A fresh target is admitted. Index 0 is reserved.
(deftest fork-target-admission
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        root (fn [w] (sys/->Cell w true 0 0 [] false 0 [] false [] [] false false w false true))
        free (sys/->Cell s/empty-world false 0 0 [] false 0 [] false [] [] false false s/empty-world false false)
        cells0 (fn [k] (case (long k) 0 (assoc free :used true) 1 (root s/empty-world) 2 (root w0) free))
        cells (sys/sys-drop (sys/sys-fork cells0 1 3 1 false) 3)
        fuel [1 2 3 4 5]]
    (is (= [false true] ((juxt :live :used) (cells 3))) "cell 3 was allocated and dropped")
    (doseq [[label m] [["a live root" 2] ["a dropped cell" 3]]]
      (testing label
        (is (true? (admits-fork-old? cells 1 m)) "the constructor before the review admitted it")
        (is (false? (admits-fork? cells 1 m)) "the unused-index premise excludes it")
        (is (not= (cells m) ((sys/sys-fork cells 1 m 1 false) m)) "sys-fork itself would overwrite it")))
    (is (false? (admits-fork? cells 1 0)) "index 0 is never allocated")
    (is (true? (admits-fork? cells 1 4)) "a fresh target is admitted")
    (let [f (sys/sys-fork cells 1 4 1 true)]
      (is (= [true true 1 1] ((juxt :live :used :parent :owner) (f 4))))
      (is (= (map cells [0 1 2 3 5]) (map f [0 1 2 3 5])) "no other cell changes")
      (is (true? (sys/descendant f 1 4 fuel)) "the fork descends from its parent")
      (is (false? (sys/descendant f 2 4 fuel)))
      (is (false? (sys/descendant f 1 2 fuel)) "a root descends from no other world"))
    (let [fe (sys/sys-fork-effect cells 2 4 (:stamp (first (:runs w0))) 0 7)]
      (is (true? (admits-fork? cells 2 4)))
      (is (= [true true 2 2] ((juxt :live :used :parent :owner) (fe 4))) "a fork effect allocates its child, owned by the forking world"))
    (let [inst (sys/sys-instantiate cells (fn [_] (sys/->Pub 2 99 0 w0 true true)) 0 5 2)]
      (is (= [true true 2] ((juxt :live :used :parent) (inst 5))) "an instance too, its parent the publishing cell"))))

;; `Cell.owner` is the owning world's cell index (transfer, `owned-under` and cleanup joins index the cell table
;; with it); the owner scope is separate: a counted marker's scope is `sys-own`'s argument. Fork cell 1 into 3 with
;; cell 2 live as well; the root scope id (2) differs from the owning world (1), so a scope passed as owner would
;; make world 2 the owner. A fork effect takes no owner argument: its child is owned by the forking world.
(deftest fork-owner-is-a-world
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 (:world (en/world-step s/empty-world (it :spawn-top s/root-scope-id 0 (:next-id s/empty-world) [] false)))
        r (first (:runs w0))
        w1 (:world (en/world-step w0 (it :schedule (:id r))))
        sc (en/cur-scope w1 r)
        root (fn [w] (sys/->Cell w true 0 0 [] false 0 [] false [] [] false false w false true))
        free (sys/->Cell s/empty-world false 0 0 [] false 0 [] false [] [] false false s/empty-world false false)
        cells (fn [k] (case (long k) 0 (assoc free :used true) 1 (root w1) 2 (root s/empty-world) free))
        f (sys/sys-fork cells 1 3 1 false)]
    (is (= 2 s/root-scope-id) "the scope id and the owning world differ")
    (is (= 1 (:owner (f 3))))
    (is (true? (sys/cleanup-owned-join f 1 1 3 [3])) "the owning world joins its child")
    (is (false? (sys/cleanup-owned-join f 2 2 3 [3])) "another live world does not")
    (is (not (str/includes? (ctor-type 'SysReach.fork-effect) "owner")) "the fork effect constructor takes no owner")
    (testing "a counted fork effect: the cell owner is the forking world, the marker's owner the run's scope"
      (let [fe (-> cells (sys/sys-fork-effect 1 4 (:stamp r) 0 7) (sys/sys-accept 1 4) (sys/sys-own 1 sc 4))]
        (is (not= 1 sc))
        (is (= 1 (:owner (fe 4))))
        (is (= [sc] (mapv :owner (filter #(= 4 (:child %)) (:forks (:world (fe 1)))))))
        (is (true? (sys/cleanup-owned-join fe 1 1 4 [4])))
        (is (false? (sys/cleanup-owned-join fe 2 2 4 [4])))))))

;; Merge and idle release, run on the worlds of the fork sample 14 (the parent at the fork commit
;; is the basis; the child, replayed from the cut (`derive-world`, fork = snapshot), wrote signal 3
;; and is quiescent at the end of its log).
(defn- fork-worlds []
  (let [pl (o/read-log "test/spindel/oracle/log-sample-14-parent.edn")
        cl (vec (filter :proj (o/read-log "test/spindel/oracle/log-sample-14-child.edn")))
        at (first (keep-indexed (fn [i c] (when (= :fork-host (first (:item c))) i)) pl))
        pr (o/replay pl :family? true :worlds? true)
        basis (nth (:worlds pr) at)
        cr (o/replay cl :family? true :init (o/derive-world basis 0) :worlds? true)]
    {:basis basis :parent (peek (:worlds pr)) :child (peek (:worlds cr))}))

(deftest merge-is-not-refused-and-refuses-a-conflict
  (let [{:keys [basis parent child]} (fork-worlds)
        it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        src (fn [w x] ((juxt :state :version) (s/source-find w x)))
        merged (sys/merge-world parent child basis sys/refuse-all true)]
    (is (= [3] (sys/diff child basis)) "the child changed signal 3")
    (is (empty? (sys/diff basis basis)))
    (is (true? (sys/merge-ok parent child basis sys/refuse-all true)) "a quiescent child, no parent write since the fork")
    (is (= (first (src child 3)) (first (src merged 3))) "the parent takes the child's value")
    (is (= (inc (second (src parent 3))) (second (src merged 3))) "as one write")
    (is (not= parent merged))
    (let [p2 (:world (en/world-step parent (it :write 3 99)))]
      (is (false? (sys/merge-ok p2 child basis sys/refuse-all true)) "the parent wrote the same source since the fork")
      (is (= p2 (sys/merge-world p2 child basis sys/refuse-all true)) "a refused merge changes nothing"))))

;; the compiled model applies a function argument one argument at a time
(defn- cur4 [f] (fn [x] (fn [b] (fn [p] (fn [c] (f x b p c))))))

;; C2 (option C): the resolver is asked for a conflicting source only, with (source base parent-value
;; child-value); its value is written, its refusal refuses the merge; an unsealed child is never merged
(deftest c2-resolver
  (let [{:keys [basis parent child]} (fork-worlds)
        it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        src (fn [w x] ((juxt :state :version) (s/source-find w x)))
        calls (atom [])
        rv (cur4 (fn [x b pv cv] (swap! calls conj [x b pv cv]) (+ pv cv)))
        p2 (:world (en/world-step parent (it :write 3 99)))]
    (is (false? (sys/merge-ok parent child basis sys/refuse-all false)) "unsealed: refused")
    (is (= parent (sys/merge-world parent child basis rv false)))
    (is (true? (sys/merge-ok parent child basis rv true)))
    (is (empty? @calls) "no conflict: the resolver is not asked")
    (is (= (sys/merge-world parent child basis sys/refuse-all true) (sys/merge-world parent child basis rv true)))
    (let [m (sys/merge-world p2 child basis rv true)]
      (is (= [[3 (first (src basis 3)) 99 (first (src child 3))]] (distinct @calls))
          "asked once per conflicting source: (source base parent-value child-value)")
      (is (= (+ 99 (first (src child 3))) (first (src m 3))) "the resolver's value is written")
      (is (= (inc (second (src p2 3))) (second (src m 3))) "as one write"))
    (is (false? (sys/merge-ok p2 child basis (cur4 (fn [_ _ _ _] nil)) true)) "a resolver refusal refuses the merge")
    (is (= p2 (sys/merge-world p2 child basis (cur4 (fn [_ _ _ _] nil)) true)) "and changes nothing")))

;; C2 seal (spec §9): a sealed cell refuses host admissions and host source changes, takes the rest;
;; merge! (the parent side, then the child's release) needs the child sealed
(deftest c2-seal-and-merge-release
  (let [{:keys [basis parent child]} (fork-worlds)
        it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        cell (fn [w sealed] (sys/->Cell w true 1 1 [] false 0 [] false [] [] sealed false w false true))
        cells (fn [mergeable?]
                (let [initial (fn [k] (cell (if (#{1 3} k) basis s/empty-world) false))
                      forked (sys/sys-fork initial 1 2 1 mergeable?)]
                  (fn [k] (case (long k)
                            1 (assoc (forked k) :world parent)
                            2 (assoc (forked k) :world child)
                            (forked k)))))
        sealed ((sys/sys-seal (cells true) 2) 2)
        w (:world sealed)]
    (is (true? (:sealed sealed)))
    (is (= (sys/derive-world basis 0) (:rworld sealed)) "the merge sees the recorded inherited values and versions")
    (is (= (:next-id basis) (:base (:rworld sealed))) "fork = snapshot: cut at the allocator")
    (is (false? (en/slice-held w)) "the host acts between slices")
    (is (= w (:world (sys/cell-step sealed (it :write 3 7)))) "a host write is refused")
    (is (not= w (:world (sys/cell-step (cell child false) (it :write 3 7)))) "unsealed it is taken")
    (is (= w (:world (sys/cell-step sealed (it :post 3 7)))) "so is any host source change")
    (is (not= w (:world (sys/cell-step sealed (it :spawn-top s/root-scope-id 1 (:next-id w) [] false))))
        "a spawn item is processed: admissions are refused at admission, before any item (Z#74)")
    (is (true? (:released (:world (sys/cell-step sealed (it :release-world))))) "release is taken")
    (let [c0 (cells true) c1 (sys/sys-merge-release c0 1 2 sys/refuse-all)]
      (is (= (map c0 [1 2]) (map c1 [1 2])) "unsealed: the system is unchanged"))
    (let [c0 (sys/sys-seal (cells true) 2) c1 (sys/sys-merge-release c0 1 2 sys/refuse-all)]
      (is (= (sys/merge-world parent child basis sys/refuse-all true) (:world (c1 1))) "the parent is merged")
      (is (true? (:released (:world (c1 2)))) "the child is released")
      (is (= (map c0 [1 2]) (map (sys/sys-merge-release c0 2 2 sys/refuse-all) [1 2])) "into itself: refused")
      (is (= (map c0 [1 2 3]) (map (sys/sys-merge-release c0 3 2 sys/refuse-all) [1 2 3]))
          "the unrelated world sees the same signal id but cannot receive the merge"))
    (let [c0 (sys/sys-seal (cells false) 2)]
      (is (= (map c0 [1 2]) (map (sys/sys-merge-release c0 1 2 sys/refuse-all) [1 2]))
          "an ordinary sealed fork is refused"))
    (let [c0 (sys/sys-seal (sys/sys-seal (cells true) 2) 1) c1 (sys/sys-merge-release c0 1 2 sys/refuse-all)]
      (is (= (map c0 [1 2]) (map c1 [1 2])) "a sealed parent refuses (Z#74)"))
    (is (true? (sys/settled child)) "the sample's child is settled (§9)")))

(deftest idle-release-fires-on-an-idle-world-only
  (let [{:keys [child]} (fork-worlds)
        it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        cell (fn [w] (sys/->Cell w true 1 1 [] false 0 [] false [] [] false false w false true))
        cells (fn [w] (fn [k] (cell (if (= k 2) w s/empty-world))))
        step (fn [w i] (let [o (en/world-step w i)] (is (:accepted o) (pr-str i)) (:world o)))
        ;; the host lets go: every handle dropped, every host edge removed
        w1 (reduce step child (for [x (concat (:comps child) (:tasks child) (:sources child)) _ (range (:handles x))]
                                (it :handle-drop (:id x))))
        w2 (reduce step w1 (for [e (:edges w1) :when (s/host-cred e)]
                             (if (= s/ek-observe (:kind e)) (it :unobserve (:id e)) (it :host-unawait (:id e)))))]
    (is (true? (sys/idle-world s/empty-world)))
    (is (false? (sys/idle-world child)) "the host still holds handles")
    (is (true? (:live ((sys/sys-idle-release (cells child) 2) 2))) "not idle: nothing is released")
    (is (true? (sys/idle-world w2)) "idle once the host let go")
    (is (false? (:live ((sys/sys-idle-release (cells w2) 2) 2))) "an idle world is released")
    (is (true? (:live ((sys/sys-idle-release (cells w2) 2) 3))) "and no other cell")))

;; sample 17 (engine feat/v2-merge): a mergeable host fork. The child writes s (twice) and t and its
;; observed computation reruns; the parent writes u; `merge!` adopts s and t as two host writes in
;; the parent (ascending id) and releases the child. The model's `merge-world` of the parent's
;; world before the merge, the child's last world and the basis is the engine's world after the
;; two writes.
(deftest sample-17-merge
  (let [pl (o/read-log "test/spindel/oracle/log-sample-17-parent.edn")
        cl (vec (filter :proj (o/read-log "test/spindel/oracle/log-sample-17-child.edn")))
        pr (o/replay pl :family? true :worlds? true)
        at (first (keep-indexed (fn [i c] (when (= :fork-host (first (:item c))) i)) pl))
        basis (nth (:worlds pr) at)
        cr (o/replay cl :family? true :init (o/derive-world basis 0) :worlds? true)
        child (peek (:worlds cr))
        before (nth (:worlds pr) (inc at))
        after (nth (:worlds pr) (+ at 3))]
    (is (= [19 0 0] ((juxt :checked :n-divergences :resyncs) pr)) "the parent, across fork and merge")
    (is (= [15 0 0] ((juxt :checked :n-divergences :resyncs) cr)) "the child, from the basis")
    (is (= [[:write 5 20] [:write 3 15] [:write 4 18]] (map :item (subvec pl (inc at) (+ at 4))))
        "the parent's own write, then the merge's two writes by ascending id")
    (is (= #{3 4} (set (sys/diff child basis))) "the child changed s and t")
    (is (true? (sys/merge-ok before child basis sys/refuse-all true)))
    (is (= (o/world->proj after) (o/world->proj (sys/merge-world before child basis sys/refuse-all true)))
        "the model's merge is the engine's world after the merge")
    (is (false? (sys/merge-ok after child basis sys/refuse-all true)) "a second merge conflicts: the parent's s and t moved")))

;; C0 (spec §4.3 Links and forks, L12): links are not part of a mergeable fork's basis; a stream the
;; fork appended to is, so that merge is refused
(deftest c0-merge-links-out-streams-in
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        step (fn [w i] (let [o (en/world-step w i)] (is (:accepted o) (pr-str i)) (:world o)))
        root s/root-scope-id
        l (:next-id s/empty-world)
        b1 (step s/empty-world (it :create-link-top root l))
        sx (:next-id b1)
        basis (step b1 (it :create-source-top root s/sk-stream 0 sx))
        tail (:tail (s/source-find basis sx))
        child (step basis (it :link-realize l 0 0 0))
        child2 (step basis (it :append sx 5 (:next-id basis)))]
    (is (pos? (:version (s/source-find child l))) "the child realized the link")
    (is (empty? (sys/diff child basis)) "a realized link is not in the diff")
    (is (true? (sys/merge-ok basis child basis sys/refuse-all true)))
    (is (= basis (sys/merge-world basis child basis sys/refuse-all true)) "nothing to adopt")
    (is (= [sx] (sys/diff child2 basis)) "an appended stream is")
    (is (pos? tail))
    (is (false? (sys/merge-ok basis child2 basis sys/refuse-all true)) "so that merge is refused (stream merge: later in C2)")))

;; ---------------------------------------------------------------------------
;; C1 (T21 completion, Z#67): accepted children, completion, E4, inherited resources (R1)

;; sample 27's world at its release: the cancelled run waits for its offload (one unretired run)
(defn- released-busy []
  (let [l (vec (filter :proj (o/read-log "test/spindel/oracle/log-sample-27-w.edn")))]
    (:world (en/world-step (reduce (fn [w c] (:world (en/world-step w (:item (o/adapt :table {:post (:proj c) :w w} (:item c))))))
                                   s/empty-world (subvec l 0 3))
                           [(o/ctor-idx :release-world)]))))

;; a world with a task run parked on a deferred (one unretired run)
(defn- prefix-world-c1 []
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        w0 s/empty-world k (:next-id w0)
        w1 (:world (en/world-step w0 (it :spawn-top s/root-scope-id 0 k [] false)))
        r (:run (first (filter #(= k (:id %)) (:tasks w1))))
        w2 (:world (en/world-step w1 (it :schedule r)))
        st (:stamp (first (filter #(= r (:id %)) (:runs w2))))
        w3 (:world (en/world-step w2 (it :create-source st s/sk-deferred 0 (:next-id w2))))]
    (:world (en/world-step w3 (it :await st [(dec (:next-id w3))] s/am-one 1 (:next-id w3) [])))))

(defn- c1-cell [w & {:keys [parent unborn pending] :or {parent 0 unborn false pending 0}}]
  (sys/->Cell w true parent parent [] unborn pending [] false [] [] false false w false true))
(defn- c1-cells [m] (fn [k] (get m k (c1-cell s/empty-world))))
(defn- released [w] (:world (en/world-step w [(o/ctor-idx :release-world)])))

(deftest c1-completion-and-acceptance
  (let [quiet (released s/empty-world)
        cells (c1-cells {1 (c1-cell quiet) 2 (c1-cell quiet :parent 1)})]
    (testing "a child completed before its acceptance: acknowledged at the acceptance (sample 23a)"
      (let [c1 (sys/sys-complete cells 2)
            c2 (sys/sys-accept c1 1 2)
            c3 (sys/sys-complete c2 1)]
        (is (true? (:complete (c1 2))))
        (is (= [2] (:kids (c2 1))))
        (is (true? (:complete (c3 1))) "the owner completes: its only child is done")))
    (testing "an accepted, unfinished child holds its owner"
      (let [c1 (sys/sys-accept cells 1 2)
            c2 (sys/sys-complete c1 1)
            c3 (sys/sys-complete (sys/sys-complete c2 2) 1)]
        (is (false? (:complete (c2 1))))
        (is (true? (:complete (c3 1))))))
    (testing "a collected child is done; a complete owner takes no new obligation"
      (let [c1 (sys/sys-accept cells 1 2)
            c2 (sys/sys-complete (sys/sys-drop c1 2) 1)
            c3 (sys/sys-accept c2 1 3)]
        (is (true? (:complete (c2 1))))
        (is (= [2] (:kids (c3 1))))))
    (testing "a world with runs left is not complete"
      (let [busy (released-busy)]
        (is (pos? (en/world-runs busy)))
        (is (false? (:complete ((sys/sys-complete (c1-cells {1 (c1-cell busy)}) 1) 1))))))))

(deftest c1-unborn-release
  (let [w (prefix-world-c1)
        cells (c1-cells {3 (c1-cell w :parent 1 :unborn true :pending 99)})
        c1 (sys/sys-release-unborn cells 3)
        c2 (sys/sys-complete c1 3)]
    (is (true? (:released (:world (c1 3)))))
    (is (= (dissoc w :released) (dissoc (:world (c1 3)) :released)) "nothing in it runs")
    (is (true? (:complete (c2 3))) "complete at once (sample 24), with its copied runs")
    (is (false? (sys/act-ok (c2 3))) "a later activation is refused")))

(deftest c1-unborn-release-world-is-e4
  (let [w (assoc (prefix-world-c1) :unborn true)
        cells (c1-cells {1 (c1-cell (prefix-world-c1)) 3 (c1-cell w :parent 1 :unborn true :pending 99)})
        rw [(o/ctor-idx :release-world)]]
    (is (= ((sys/sys-release-unborn cells 3) 3) ((sys/sys-item cells 3 rw) 3)) "an unborn cell's release-world is E4")
    (is (= (dissoc w :released) (dissoc (:world ((sys/sys-item cells 3 rw) 3)) :released)) "no T21, no sweep")
    (is (= ((sys/sys-step cells 1 rw) 1) ((sys/sys-item cells 1 rw) 1)) "a born cell's is T21")
    (let [c1 (sys/sys-item cells 3 rw)] (is (= c1 (sys/sys-item c1 3 rw)) "a released one refuses"))))

(deftest c1-activation-needs-an-armed-pending-savepoint
  (let [w (assoc (prefix-world-c1) :unborn true :pending-act 99 :owed [7])
        cells (c1-cells {3 (c1-cell w :parent 1 :unborn true :pending 99)})]
    ;; the engine refuses `:missing` (sp-res): the cell stays unborn, its owed obligations intact
    (is (false? (sys/act-ok (cells 3))) "no armed resource 99: refused")
    (is (= cells (sys/sys-activate cells 3 0)))
    (is (= [7] (:owed (:world ((sys/sys-activate cells 3 0) 3)))))))

(deftest c1-the-pending-savepoint-fires-only-by-activation
  ;; the reviewer's trace: the :cancel-activate prefix (one owed router, the pending savepoint armed); a raw fire of
  ;; it through generic ingress is refused, `sys-activate` takes the combined transition, then a release is T21
  (let [spec (get-in (o/read-log "test/spindel/oracle/log-sample-router.edn") [:samples :cancel-activate :spec])
        w0 (first (:worlds (:res (:inst (o/replay-family spec :strict? true :logged-only? true)))))
        z (:pending-act w0)
        cells (c1-cells {3 (c1-cell w0 :parent 1 :unborn true :pending z)})
        rw [(o/ctor-idx :release-world)]
        c1 (sys/sys-item cells 3 [(o/ctor-idx :resource-fire) z s/res-ok 1])]
    (is (true? (:unborn w0)))
    (is (= 1 (count (:owed w0))) "one owed obligation")
    (is (true? (en/act-due w0 z)) "the pending savepoint is armed")
    (is (= cells c1) "generic ingress refuses the pending fire")
    (let [c2 (sys/sys-activate c1 3 1)]
      (is (false? (:unborn (c2 3))) "born")
      (is (false? (:unborn (:world (c2 3)))))
      (is (empty? (:owed (:world (c2 3)))) "the owed obligation ran")
      (let [c3 (sys/sys-item c2 3 rw)]
        (is (= ((sys/sys-step c2 3 rw) 3) (c3 3)) "the release is T21")
        (is (true? (:released (:world (c3 3)))))))))

(deftest c1-fork-discharge
  (let [w (released-busy)
        z (:id (first (:res w)))
        cells (sys/sys-fork (c1-cells {1 (c1-cell w)}) 1 2 1 false)
        woken (sys/sys-wake cells 2)]
    (is (= s/rp-cancelling (:phase (first (:res w)))) "released with a cancelling offload")
    (is (some #{z} (:dormant (cells 2))) "inherited by the fork")
    (is (empty? (:res (:world (woken 2)))) "acknowledged at the fork's first turn (R1)")
    (is (= (:res w) (:res (:world (woken 1)))) "never touching the parent")))

;; question 9 (engine-v2 54e3df1): neither fork form is taken from an unborn instance, E4-released or
;; not (host `fork!` throws while W-UNBORN is set; the `(fork)` effect needs a run in a slice, and an
;; unborn instance drains none). The model refuses both: the system is unchanged.
(deftest c1-fork-of-unborn-refused
  (let [w (prefix-world-c1)
        r (first (:runs w))
        unborn (c1-cells {3 (c1-cell w :parent 1 :unborn true :pending 99)})
        e4 (sys/sys-release-unborn unborn 3)
        born (c1-cells {3 (c1-cell w :parent 1)})]
    (is (true? (:unborn (e4 3)))) (is (true? (:released (:world (e4 3)))) "E4: released, still unborn")
    (doseq [[label cells] [["an unborn instance" unborn] ["an E4-released instance" e4]]]
      (testing label
        (let [f (sys/sys-fork cells 3 4 3 false)
              fe (sys/sys-fork-effect cells 3 4 (:stamp r) 0 7)]
          (is (= [(cells 3) (cells 4)] [(f 3) (f 4)]) "host fork refused: no child, the source unchanged")
          (is (= [(cells 3) (cells 4)] [(fe 3) (fe 4)]) "fork effect refused"))))
    (testing "a born cell forks (both forms)"
      (let [f (sys/sys-fork born 3 4 3 false)
            fe (sys/sys-fork-effect born 3 4 (:stamp r) 0 7)]
        (is (= (sys/derive-world w 0) (:world (f 4))) "the child starts from the parent's world, derived")
        (testing "fork = snapshot: the cut is the allocator and the inherited rows carry no handle"
          (is (= (:next-id w) (:base (:world (f 4)))))
          (is (every? zero? (map :handles (concat (:comps (:world (f 4))) (:tasks (:world (f 4))) (:sources (:world (f 4)))))))
          (is (= (assoc w :base (:next-id w)) (assoc (:world (f 4)) :tasks (:tasks w) :sources (:sources w) :comps (:comps w)))
              "otherwise the parent's rows"))
        (is (= [3 3] [(:parent (f 4)) (:parent (fe 4))]))
        (is (= (born 3) (f 3) (fe 3)) "the parent unchanged")))))

;; ---------------------------------------------------------------------------
;; C1c stage A (spec Z#70): host joins (`on-joined` / `await-joined`): a cell's pending joins, admitted with no
;; row, edge, handle, id or item and also after release, delivered once the target task is complete or the world
;; is (abandonment), never inherited

;; prefix-world-c1's task (id 3) and the items that let it finish: the host delivers its deferred, the run takes
;; its slice and completes (T12 retires it; its run scope, which owns the deferred, is closed and removed)
(defn- finish-task [w]
  (let [it (fn [tag & fs] (into [(o/ctor-idx tag)] fs))
        k (:id (first (:tasks w)))
        r (:run (first (:tasks w)))
        d (:id (first (filter #(= s/sk-deferred (:kind %)) (:sources w))))]
    [k [(it :deliver d 5) (it :schedule r) (it :complete (:stamp (first (filter #(= r (:id %)) (:runs w)))) s/res-ok 1 true)]]))

;; the targets of a cell's live (pending) joins
(defn- pj [c] (mapv :target (filter #(= sys/js-pending (:st %)) (:joins c))))

(deftest c1c-join-delivered-at-target-completion
  (let [w (prefix-world-c1)
        [k items] (finish-task w)
        cells (sys/sys-join (c1-cells {1 (c1-cell w)}) 1 (sys/->TaskHandle 1 k))
        stepped (reduce (fn [cs i] (sys/sys-step cs 1 i)) cells items)
        w2 (:world (stepped 1))]
    (is (= [k] (pj (cells 1))) "pending: the task is running")
    (is (= (:world (cells 1)) w) "admission changes no row (no edge, handle or id)")
    (is (= [k] (pj ((sys/sys-deliver cells 1) 1))) "not delivered before the target completes")
    (is (true? (lg/task-complete w2 k)) "done, retired, its run scope removed")
    (is (= [k] (pj (stepped 1))) "a layer-1 step delivers nothing by itself")
    (is (= [] (pj ((sys/sys-deliver stepped 1) 1))) "delivered once the target is complete")
    (is (= [] (pj ((sys/sys-join (sys/sys-deliver stepped 1) 1 (sys/->TaskHandle 1 k)) 1))) "a join on a complete target is delivered at once")))

;; sample 31b: an unborn instance's copy of a task never runs; a join on it is delivered with the instance's
;; completion (E4: released before its activation, complete at once)
(deftest c1c-abandoned-join-delivered-at-completion
  (let [w (prefix-world-c1)
        k (:id (first (:tasks w)))
        c0 (sys/sys-join (c1-cells {3 (c1-cell w :parent 1 :unborn true :pending 99)}) 3 (sys/->TaskHandle 3 k))
        c1 (sys/sys-deliver (sys/sys-release-unborn c0 3) 3)
        c2 (sys/sys-complete c1 3)]
    (is (= [k] (pj (c0 3))))
    (is (= [k] (pj (c1 3))) "released, not complete: the target never completes")
    (is (false? (lg/task-complete (:world (c2 3)) k)))
    (is (true? (:complete (c2 3))))
    (is (= [] (pj (c2 3))) "delivered with the completion (abandonment)")))

;; sample 32 and the released half: admission has no released guard
(deftest c1c-join-after-release
  (let [busy (released-busy)
        kb (:id (first (:tasks busy)))
        cb (sys/sys-join (c1-cells {1 (c1-cell busy)}) 1 (sys/->TaskHandle 1 kb))
        w (prefix-world-c1)
        [k items] (finish-task w)
        done (released (reduce (fn [w i] (:world (en/world-step w i))) w items))
        cd (sys/sys-complete (c1-cells {1 (c1-cell done)}) 1)]
    (is (true? (:released busy)))
    (is (false? (lg/task-complete busy kb)) "cancelled, its run still in cleanup (the offload)")
    (is (= [kb] (pj (cb 1))) "admitted after release, pending")
    (is (true? (lg/task-complete done k)))
    (is (nil? (s/task-find done k)) "the typed handle still names the retired task")
    (is (= [] (pj ((sys/sys-join (c1-cells {1 (c1-cell done)}) 1 (sys/->TaskHandle 1 k)) 1))) "after release, complete target: at once")
    (is (true? (:complete (cd 1))))
    (is (= [] (pj ((sys/sys-join cd 1 (sys/->TaskHandle 1 k)) 1))) "on a complete world: at once")
    (is (= [] (pj ((sys/sys-join cd 1 (sys/->TaskHandle 1 kb)) 1))) "on a complete world, whatever the target")
    (testing "refused (unchanged): an id no handle names, a collected world"
      (is (= (cb 1) ((sys/sys-join cb 1 (sys/->TaskHandle 1 (:next-id busy))) 1)))
      (let [dropped (sys/sys-drop (c1-cells {1 (c1-cell w)}) 1)]
        (is (= (dropped 1) ((sys/sys-join dropped 1 (sys/->TaskHandle 1 k)) 1)))))))

(deftest task-join-refuses-reserved-id-and-foreign-handle
  (let [empty (c1-cells {1 (c1-cell s/empty-world)})
        w (prefix-world-c1)
        k (:id (first (:tasks w)))
        cells (c1-cells {1 (c1-cell w)})]
    (is (= (empty 1) ((sys/sys-join empty 1 (sys/->TaskHandle 1 1)) 1)))
    (is (= (cells 1) ((sys/sys-join cells 1 (sys/->TaskHandle 2 k)) 1)))
    (is (= [k] (pj ((sys/sys-join cells 1 (sys/->TaskHandle 1 k)) 1))))))

(deftest c1c-joins-not-inherited
  (let [w (prefix-world-c1)
        r (first (:runs w))
        k (:id (first (:tasks w)))
        cells (sys/sys-join (c1-cells {1 (c1-cell w)}) 1 (sys/->TaskHandle 1 k))
        f (sys/sys-fork cells 1 2 1 false)
        fe (sys/sys-fork-effect cells 1 2 (:stamp r) 0 7)
        inst (sys/sys-instantiate cells (fn [_] (sys/->Pub 1 99 (:id r) w true true)) 0 2 1)]
    (is (= [k] (pj (cells 1))))
    (is (= [0 0 0] (map #(count (:joins (% 2))) [f fe inst])) "a fork, a fork effect and an instance start with none")
    (is (= [[k] [k] [k]] (map #(pj (% 1)) [f fe inst])) "the parent keeps its own")
    (is (= (map :id (:tasks w)) (map :id (:tasks (:world (f 2))))) "the fork copies the rows (the task with them)")
    (is (= (sys/derive-world w 0) (:world (f 2))))))

;; question 12 / sample 33: withdrawal is a host-side mark on a pending join; delivery skips it, and a delivered join
;; stays delivered (the race's winner is final). Join ids count the admitted joins.
(deftest c1c-join-withdrawal
  (let [w (prefix-world-c1)
        [k items] (finish-task w)
        st (fn [c] (into {} (map (juxt :id :st) (:joins c))))
        c2 (-> (c1-cells {1 (c1-cell w)}) (sys/sys-join 1 (sys/->TaskHandle 1 k)) (sys/sys-join 1 (sys/->TaskHandle 1 k)))
        c1 (sys/sys-withdraw c2 1 0)
        stepped (reduce (fn [cs i] (sys/sys-step cs 1 i)) c1 items)
        done (sys/sys-deliver stepped 1)]
    (is (= [2 1] (map #(sys/pending-joins (:joins (% 1))) [c2 c1])) "2, then 1 live join")
    (is (= {0 sys/js-withdrawn 1 sys/js-pending} (st (c1 1))))
    (is (= (:world (c1 1)) w) "withdrawal changes no row")
    (is (= {0 sys/js-withdrawn 1 sys/js-delivered} (st (done 1))) "only the live join is delivered")
    (is (= 0 (sys/pending-joins (:joins (done 1)))))
    (is (= (st (done 1)) (st ((sys/sys-withdraw done 1 1) 1))) "a delivered join stays delivered")
    (is (= (st (done 1)) (st ((sys/sys-deliver done 1) 1))) "delivered at most once")
    (is (= (c2 1) ((sys/sys-join c2 1 (sys/->TaskHandle 1 0)) 1)) "a join on id 0 (none) is refused")))

;; ---------------------------------------------------------------------------
;; C1c stage B (Z#71, spindel.owned): owned forks. prefix-world-c1's task forks with the `(fork)` effect: the
;; child is counted on the forking run's current scope (its run scope), a fork marker in the parent's world.

(defn- marker-owners [w] (mapv :owner (:forks w)))
(defn- scope-row [w x] (first (filter #(= x (:id %)) (:scopes w))))

;; cell 1 runs prefix-world-c1; its task's run forks child cell 2 (the fork effect, its acceptance and count)
(defn- forked []
  (let [w (prefix-world-c1)
        r (first (:runs w))
        sc (en/cur-scope w r)
        c0 (c1-cells {1 (c1-cell w)})
        c1 (-> c0 (sys/sys-fork-effect 1 2 (:stamp r) 0 7) (sys/sys-accept 1 2) (sys/sys-own 1 sc 2))]
    {:w w :sc sc :mid (:next-id w) :cells c1}))

(deftest c1c-owned-fork-holds-its-scope
  (let [{:keys [w sc mid cells]} (forked)
        [k items] (finish-task w)
        done (reduce (fn [cs i] (sys/sys-step cs 1 i)) cells items)
        w2 (:world (done 1))
        od (sys/sys-owned-done done 1 sc mid)]
    (is (= (lg/task-srow k) sc) "the run's current scope is its run scope")
    (is (= [sc] (marker-owners (:world (cells 1)))) "counted: one marker on the run scope")
    (is (= [mid] (map :id (:forks (:world (cells 1))))) "the marker's id is the parent's fresh id (the child world's)")
    (is (empty? (:forks (:world (cells 2)))) "the child does not inherit its own marker (copied before the count)")
    (is (= 0 (en/world-runs w2)) "the task's run retired")
    (is (some? (scope-row w2 sc)) "its run scope stays: the owned fork holds it")
    (is (false? (:open (scope-row w2 sc))))
    (is (false? (lg/task-complete w2 k)) "so the task is not complete")
    (is (= [k] (pj ((sys/sys-deliver (sys/sys-join done 1 (sys/->TaskHandle 1 k)) 1) 1))) "a host join waits")
    (is (= (:world (done 1)) (:world ((sys/sys-owned-done done 1 sc (inc mid)) 1))) "owned-done of no marker: unchanged")
    (is (empty? (:forks (:world (od 1)))) "[:owned-done s child] drops the marker")
    (is (nil? (scope-row (:world (od 1)) sc)) "and the scope goes")
    (is (true? (lg/task-complete (:world (od 1)) k)) "the task completes")))

(deftest c1c-owned-fork-early-branch-not-counted
  (let [w (prefix-world-c1)
        r (first (:runs w))
        sc (en/cur-scope w r)]
    (is (= [sc] (marker-owners (:world ((sys/sys-own (c1-cells {1 (c1-cell w)}) 1 sc 2) 1)))))
    (is (empty? (:forks (:world ((sys/sys-own (c1-cells {1 (c1-cell (released w))}) 1 sc 2) 1)))) "released")
    (is (empty? (:forks (:world ((sys/sys-own (c1-cells {1 (c1-cell w)}) 1 99 2) 1)))) "no open scope 99")))

;; question 16: W-KIDS reaches zero (the child is collected) before the owner runs [:owned-done]: no completion
(deftest c1c-completion-waits-for-the-count
  (let [{:keys [w sc mid cells]} (forked)
        [_ items] (finish-task w)
        done (reduce (fn [cs i] (sys/sys-step cs 1 i)) cells items)
        rel (-> done (sys/sys-step 1 [(o/ctor-idx :release-world)]) (sys/sys-drop 2))
        c1 (sys/sys-complete rel 1)
        c2 (sys/sys-owned-done rel 1 sc mid)]
    (is (true? (:released (:world (rel 1)))))
    (is (= 0 (en/world-runs (:world (rel 1)))))
    (is (true? (sys/kid-done rel 2)) "the only accepted child is collected")
    (is (false? (:complete (c1 1))) "the count holds the completion")
    (is (true? (:complete (c2 1))) "owned-done ends with maybe-complete!")))

;; v4 L2 normalization: a fork of the parent inherits its markers (W-NORMALIZE); a scope kept only by them is
;; removed by the child's drain ([:normalize]); question 15: the child does not complete before it
(deftest c1c-normalization
  (let [{:keys [w sc mid cells]} (forked)
        [k items] (finish-task w)
        done (reduce (fn [cs i] (sys/sys-step cs 1 i)) cells items)
        f (sys/sys-fork done 1 3 1 false)
        rel (sys/sys-step f 3 [(o/ctor-idx :release-world)])
        dr (sys/sys-drain rel 3)]
    (is (= [mid] (:norm (f 3))) "the inherited marker is the child's W-NORMALIZE")
    (is (some? (scope-row (:world (f 3)) sc)) "the inherited scope stays in the child")
    (is (false? (lg/task-complete (:world (f 3)) k)))
    (is (false? (:complete ((sys/sys-complete rel 3) 3))) "released first (fast path): not complete before the drain")
    (is (empty? (:forks (:world (dr 3)))))
    (is (nil? (scope-row (:world (dr 3)) sc)) "the drain removes the scope")
    (is (true? (lg/task-complete (:world (dr 3)) k)))
    (is (true? (:complete (dr 3))) "the drain ends with maybe-complete!")
    (is (empty? (:norm (dr 3))))
    (is (= (dr 1) (rel 1) (done 1)) "the parent keeps its count")
    (testing "the parent's pending W-NORMALIZE is inherited too (a fork of the undrained child)"
      (is (= [mid] (:norm ((sys/sys-fork rel 3 4 3 false) 4)))))
    (testing "an unborn cell does not drain"
      (let [u (c1-cells {5 (assoc (c1-cell (:world (f 3)) :unborn true :pending 99) :norm [mid])})]
        (is (= (u 5) ((sys/sys-drain u 5) 5)))))))

;; C2 R6, the engine's protocol: reserve in the new owner, then move; a completion in between, a counted fork
;; or a cycle undoes or refuses it; lineage stays; unseal clears the flag unless released
(deftest c2-transfer-protocol
  (let [cell (fn [parent owner kids] (sys/->Cell s/empty-world true parent owner [] false 0 kids false [] [] false false s/empty-world false true))
        cells (fn [k] (case (long k) 1 (cell 0 0 [2 3]) 2 (cell 1 1 []) 3 (cell 1 1 []) (cell 0 0 [])))
        fuel [1 2 3 4]
        root s/root-scope-id
        r (sys/sys-xfer-reserve cells 2 3 fuel)
        mv (sys/sys-xfer-move r 2 3 [1 2 3])]
    (is (= [2] (:kids (r 3))) "reserved: the new owner holds a token")
    (is (= [2 3] (:kids (r 1))) "the old one still holds its own")
    (is (= [3 [3] [2]] [(:owner (mv 2)) (:kids (mv 1)) (:kids (mv 3))]) "moved")
    (let [done (fn [k] (if (= k 2) (assoc (r 2) :complete true) (r k)))
          u (sys/sys-xfer-move done 2 3 [1 2 3])]
      (is (= [1 nil] [(:owner (u 2)) (seq (:kids (u 3)))]) "completed meanwhile: the reservation is undone"))
    (is (= (map cells (range 4)) (map (sys/sys-xfer-reserve cells 2 1 fuel) (range 4))) "to the current owner: refused")
    (is (= 1 (:parent (mv 2))) "the lineage stays")
    (is (= (for [a (range 4) d (range 4)] (sys/descendant cells a d fuel))
           (for [a (range 4) d (range 4)] (sys/descendant mv a d fuel))) "no lineage answer changes")
    ;; 2 forked 4 (owner 2): a transfer of 2 into its own owned subtree is refused
    (let [c4 (fn [k] (case (long k) 2 (cell 1 1 [4]) 4 (cell 2 2 []) (cells k)))]
      (is (true? (sys/descendant c4 1 4 fuel)))
      (is (= (map c4 (range 5)) (map (sys/sys-xfer-reserve c4 2 4 fuel) (range 5))) "a cycle: refused"))
    ;; a counted fork: the old owner's world holds its marker; the move undoes the reservation
    (let [w1 (assoc s/empty-world :forks [(s/->ForkRow 9 2 7)])
          cc (fn [k] (if (= k 1) (assoc (r 1) :world w1) (r k)))
          u (sys/sys-xfer-move cc 2 3 [1 2 3])]
      (is (= [1 nil] [(:owner (u 2)) (seq (:kids (u 3)))]) "a counted (fork)-effect child does not move"))
    (let [sealed ((sys/sys-seal cells 2) 2)]
      (is (false? (:sealed ((sys/sys-unseal (fn [k] (if (= k 2) sealed (cells k))) 2) 2))) "unsealed")
      (let [rel (assoc sealed :world (assoc s/empty-world :released true))]
        (is (true? (:sealed ((sys/sys-unseal (fn [k] (if (= k 2) rel (cells k))) 2) 2))) "released: refused")))))

;; C2 (Z#74): §9 settledness; a child with an unretired run (sample 27: a cancelled run waits for its offload)
;; is not merged
(deftest c2-merge-needs-a-settled-child
  (let [busy (released-busy)
        w (assoc busy :released false)]
    (is (pos? (en/world-runs busy)))
    (is (false? (sys/settled w)))
    (is (false? (sys/merge-ok s/empty-world w s/empty-world sys/refuse-all true)) "an unretired run: refused")))


(deftest transfer-refuses-a-join-through-a-designated-owner
  ;; World 2 waits for 3. World 4 is designated to be owned by 3.
  ;; Move 2 into 4 after the reservation on 4 has succeeded.
  (let [cell #(sys/map->Cell {:live true :complete false :world s/empty-world :owner % :kids []})
        edges (fn [origin joining]
                (let [run {:finalizers [{:boundary [2 nil {:token {:origin origin} :joining joining :owner-world 3}]}]}]
                  {1 (cell 0) 2 (assoc-in (cell 1) [:world :runs] [run])
                   3 (cell 1) 4 (assoc (cell 3) :unborn true :kids [2])}))
        ids [1 2 3 4]]
    (doseq [[origin joining expected-owner] [[2 true 1] [2 false 4] [99 true 4]]]
      (let [moved (sys/sys-xfer-move (edges origin joining) 2 4 ids)]
        (let [before (update (edges origin joining) 4 assoc :kids [])
              reservation (sys/sys-xfer-reserve before 2 4 ids)]
          (is (= (= expected-owner 4) (boolean (seq (:kids (reservation 4)))))))
        (is (= expected-owner (:owner (moved 2))))
        (is (= (= expected-owner 4) (boolean (seq (:kids (moved 4))))))))))
