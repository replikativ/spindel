(ns org.replikativ.spindel.tests.lifecycle-test
  "Fork ownership (F2) and abandonment (S7): lifecycle design v2 E1-E6."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await sleep]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld
  ([] (vworld {}))
  ([opts] (core/world (merge {:verify? true :hook (verify/checking-hook *divergences*)} opts))))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- collected?
  "Collects until every weak reference in `ws` is cleared (or gives up)."
  [ws]
  (loop [n 0]
    (cond (every? #(nil? (.get ^java.lang.ref.WeakReference %)) ws) true
          (> n 40) false
          :else (do (System/gc) (Thread/sleep 25) (recur (inc n))))))

(defn- outcome [h]
  (try [:ok (core/value h 1000 ::timeout)] (catch Exception e [:err (ex-data e)])))

(deftest racing-releases-of-one-world-do-not-throw
  ;; T21 is idempotent: a release that finds another one in flight does
  ;; nothing, it is not a refused admission
  (dotimes [_ 500]
    (let [w (core/world)
          go (java.util.concurrent.CountDownLatch. 1)
          fs (doall (for [_ (range 4)]
                      (future (.await go)
                              (try (core/release-world! w) :ok (catch Throwable e e)))))]
      (.countDown go)
      (is (every? #{:ok} (map deref fs))))))

(deftest owner-close-releases-a-fork
  ;; F2: a fork made in a task is owned by its scope; the task's end releases
  ;; the child, cancelling its timer loop and running its finally
  (checked
   (let [w (vworld) fin (atom nil)]
     (binding [core/*world* w]
       (let [gate (core/deferred)
             t (task (let [[side _] (core/fork)]
                       (if (= side :child)
                         (try (loop [] (sleep 5) (recur)) (finally (reset! fin :ran)))
                         (await gate))))]
         (Thread/sleep 50)
         (is (nil? @fin) "the child's loop runs while its owner lives")
         (core/deliver! gate :go)
         (is (= [:ok :go] (outcome t)))
         (is (wait-until #(= :ran @fin)) "the owner's end released the child and ran its finally"))))))

(defn- stuck-fork!
  "A host fork with a run parked on a deferred nobody else can deliver."
  [w fin]
  (let [c (core/fork! w)
        d (core/deferred c)]
    (binding [core/*world* c]
      (task (try (await d) (finally (reset! fin :ran)))))
    c))

(deftest a-reachable-stuck-fork-is-released-by-its-owner
  ;; F2: the root scope's close (T21) releases the host forks still alive,
  ;; and their finalizers run
  (checked
   (let [w (vworld) fin (atom nil)
         c (stuck-fork! w fin)]
     (Thread/sleep 20)
     (is (nil? @fin))
     (core/release-world! w)
     (is (wait-until #(= :ran @fin)) "the owner's release released the child; its finally ran")
     (is (aget ^objects c rw/W-RELEASED)))))

(deftest a-dropped-stuck-host-fork-is-collected
  ;; Z#58: a host fork that nothing can act in any more (no handle, no
  ;; resource) is collected; its parked run can never resume, so its finally
  ;; never runs. Production world: verify mode's handle cleaners hold worlds.
  (let [w (core/world) fin (atom nil)
        probe (java.lang.ref.WeakReference. (stuck-fork! w fin))]
    (is (collected? [probe]))
    (is (nil? @fin))))

(deftest a-dropped-idle-fork-is-collected
  ;; E2: an idle fork is held weakly; dropped by the host it is collected
  (checked
   (let [w (vworld)
         probes (vec (repeatedly 20 #(java.lang.ref.WeakReference. (core/fork! w))))]
     (is (collected? probes)))))

(defn- unborn-instances [p n]
  (vec (repeatedly n #(java.lang.ref.WeakReference. (core/instantiate p)))))

(deftest a-dropped-unactivated-instance-runs-nothing
  ;; E4: an instance is unborn until activate!: dropped, it is collected without
  ;; activating its inherited timer or running the copied finalizers
  (checked
   (let [w (vworld) fin (atom 0) pubs (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [loop-t (task (try (loop [] (sleep 5) (recur)) (finally (swap! fin inc))))
             sp (task (core/savepoint :s nil))]
         (is (wait-until #(seq @pubs)))
         (let [probes (unborn-instances (first @pubs) 20)]
           (is (collected? probes) "inherited timers stayed dormant: nothing kept them alive")
           (is (zero? @fin) "no copied finalizer ran"))
         (core/abandon! (first @pubs))
         (core/cancel-task! loop-t)
         (is (wait-until #(= 1 @fin)) "only the source's own finalizer runs")
         (is (:spindel/cancelled (second (outcome sp)))))))))

(deftest activated-instances-are-owned-then-collected
  ;; E4/E2: activation gives the instance its marker; once its runs retire it
  ;; is idle, and a dropped batch is collected with no further parent activity
  (checked
   (let [w (vworld) pubs (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [t (task (inc (core/savepoint :s nil)))]
         (is (wait-until #(seq @pubs)))
         (let [p (first @pubs)
               probes (vec (for [i (range 20)]
                             (let [c (doto (core/instantiate p) (core/activate! i))]
                               (is (= [:ok (inc i)] (outcome (core/in-world c t))))
                               (java.lang.ref.WeakReference. c))))]
           (is (collected? probes) "a finished particle the host dropped is collected"))
         (core/abandon! (first @pubs)))))))

(defn- publish-and-drop! [w]
  (binding [core/*world* w]
    (task (core/savepoint :s nil))))

(deftest a-dropped-pending-publication-abandons
  ;; S7: the handler drops the publication without resuming: the run is
  ;; cancelled with ::abandoned
  (checked
   (let [w (vworld)]
     (core/install-handlers! w {:s (fn [_] nil)})
     (let [t (publish-and-drop! w)]
       (is (wait-until #(do (System/gc) (= [:err {:spindel/cancelled ::core/abandoned}] (outcome t)))))))))

(deftest a-resumed-publication-drops-quietly
  (checked
   (let [w (vworld)]
     (core/install-handlers! w {:s (fn [p] (core/resume! p 41))})
     (binding [core/*world* w]
       (let [t (task (inc (core/savepoint :s nil)))]
         (is (= [:ok 42] (outcome t)))
         (dotimes [_ 5] (System/gc) (Thread/sleep 10))
         (is (= [:ok 42] (outcome t)) "collection of a resumed publication changes nothing"))))))

(deftest publications-are-read-only
  (checked
   (let [w (vworld) pubs (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [t (task (core/savepoint :s 7))]
         (is (wait-until #(seq @pubs)))
         (let [p (first @pubs)]
           (is (= 7 (:payload p)))
           (is (thrown? Exception (assoc p :weight 1)) "no accidental copies"))
         (core/abandon! (first @pubs)))))))

(deftest owner-close-schedules-children-after-the-gate
  ;; E3: children are scheduled after the parent's gate is released: no
  ;; submission is made by a thread holding it
  (checked
   (let [parent (promise)
         under-gate (atom 0)
         ex (reify java.util.concurrent.Executor
              (execute [_ r]
                (when (and (realized? parent)
                           (.isHeldByCurrentThread ^java.util.concurrent.locks.ReentrantLock
                            (aget ^objects @parent rw/W-LOCK)))
                  (swap! under-gate inc))
                (.execute ^java.util.concurrent.Executor @hs/default-executor r)))
         w (vworld {:executor ex})
         fin (atom nil)]
     (deliver parent w)
     (binding [core/*world* w]
       (let [entered (promise)
             gate (core/deferred)
             t (task (let [[side _] (core/fork)]
                       (if (= side :child)
                         (try (deliver entered true) (await (core/deferred)) (finally (reset! fin :ran)))
                         (do (await gate) :parent-done))))]
         (is (deref entered 1000 false) "the child ran, scheduled after the parent's gate")
         (core/deliver! gate :go)
         (is (= [:ok :parent-done] (outcome t)))
         (is (wait-until #(= :ran @fin)) "the child was released at the task's end")
         (is (zero? @under-gate)))))))

(defn- held-gate-run
  "A world on `executor` whose slice holds the gate for 300 ms; meanwhile
   this thread delivers a deferred of it. [ms the delivery took, drainer
   submissions while the gate was held, the outcome of the waiting task]."
  [executor submissions]
  (let [w (core/world {:executor executor})
        d (binding [core/*world* w] (core/deferred))
        entered (promise)
        waiter (binding [core/*world* w] (task (await d)))]
    (future (binding [core/*world* w] (task (deliver entered true) (Thread/sleep 300))))
    (deref entered 1000 false)
    (reset! submissions 0)
    (let [t0 (System/nanoTime)
          _ (core/deliver! d :done)
          ms (/ (- (System/nanoTime) t0) 1e6)]
      (Thread/sleep 100)
      [ms @submissions (outcome waiter)])))

(deftest a-thread-losing-the-gate-returns-at-once
  ;; H2: the loser returns; the holder hands off after releasing the gate.
  ;; The loser used to reschedule the drainer, which spun on a busy gate
  (testing "on a pool"
    (let [n (atom 0)
          base (java.util.concurrent.Executors/newVirtualThreadPerTaskExecutor)
          ex (reify java.util.concurrent.Executor
               (execute [_ r] (swap! n inc) (.execute base r)))
          [_ spins result] (held-gate-run ex n)]
      (is (< spins 3) "no drainer runs while the gate is held")
      (is (= [:ok :done] result))))
  (testing "on an executor that runs the drainer in the caller (an H2 violation)"
    ;; a spin recursed on the delivering thread until the stack overflowed,
    ;; leaving the drainer flagged as scheduled: the delivery was stranded.
    ;; Now the drainer moves to a fresh thread (the submission throws)
    (let [n (atom 0)
          ex (reify java.util.concurrent.Executor
               (execute [_ r] (swap! n inc) (.run ^Runnable r)))
          [ms spins result] (held-gate-run ex n)]
      (is (< ms 100) "the delivery does not wait for the gate")
      (is (< spins 3))
      (is (= [:ok :done] result)))))

;; --- regressions from the astra phase review (m5-lifecycle-impl-astra-review.md)

(deftest discarding-a-fork-keeps-the-source-timer
  ;; 1: a fork's inherited timer is dormant; discarding the fork before its
  ;; first turn joins it locally and leaves the source's controller alone
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (sleep 100) :woke)]
         (Thread/sleep 10)
         (core/discard! (core/fork! w))
         (is (= [:ok :woke] (outcome t)) "the source's timer still fires"))))))

(deftest activation-after-the-owner-is-released
  ;; 2: the owner world is released; activating its instance releases the
  ;; instance instead of registering it in a closed root
  (checked
   (let [w (vworld) pubs (atom []) ran (atom false)]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (task (do (core/savepoint :s nil) (reset! ran true)))
       (is (wait-until #(seq @pubs)))
       (let [c (core/instantiate (first @pubs))]
         (core/release-world! w)
         (core/activate! c 1)
         (is (wait-until #(aget ^objects c rw/W-RELEASED)))
         (Thread/sleep 20)
         (is (false? @ran) "the instance's body did not run"))))))

(defn- dropped-session
  "A world whose handler keeps its publications; returns weak references to
   the world and the publication only."
  []
  (let [w (core/world) pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (binding [core/*world* w] (task (core/savepoint :s nil)))
    (wait-until #(seq @pubs))
    [(java.lang.ref.WeakReference. w) (java.lang.ref.WeakReference. (first @pubs))]))

(deftest a-dropped-session-is-collected
  ;; 3: world -> handler -> atom -> publication must not be kept alive by the
  ;; publication's own collection action
  (is (collected? (dropped-session))))

(deftest queued-activation-activates-dormant-work
  ;; 4: activate! through queued ingress (inline? false) still fails the other
  ;; inherited savepoints with ::forked
  (checked
   (let [w (vworld {:inline? false}) pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (binding [core/*world* w]
       (let [a (task (try (core/savepoint :s :a) (catch Exception e (if (:spindel/forked (ex-data e)) :forked (throw e)))))
             b (task (core/savepoint :s :b))]
         (is (wait-until #(= 2 (count @pubs))))
         (let [i (doto (core/instantiate (get @pubs :b)) (core/activate! :went))]
           (is (= [:ok :went] (outcome (core/in-world i b))))
           (is (= [:ok :forked] (outcome (core/in-world i a))) "the dormant savepoint was failed"))
         (core/abandon! (get @pubs :a))
         (core/abandon! (get @pubs :b)))))))

(deftest unborn-instances-refuse-reads
  ;; 5: a read would demand (run) computations in a world that never ran
  (checked
   (let [w (vworld) pubs (atom []) runs (atom 0)]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [x (core/signal 1)
             c (spin (swap! runs inc) (* 2 (org.replikativ.spindel.incremental.interval/get-new (track x))))
             _ (task (core/savepoint :s nil))]
         (is (wait-until #(seq @pubs)))
         (let [i (core/instantiate (first @pubs))]
           (is (= :unborn (try (core/value (core/in-world i c) 100 nil) (catch Exception e (when (:spindel/unborn (ex-data e)) :unborn)))))
           (is (thrown? Exception (core/observe! (core/in-world i c) (fn [_ _]))))
           (is (zero? @runs) "no computation ran in the unborn instance")
           (core/write! (core/in-world i x) 5)
           (is (= 5 (core/value (core/in-world (doto i (core/activate! nil)) x))) "writes before activation stay allowed"))
         (core/abandon! (first @pubs)))))))

(deftest discarding-an-unborn-instance-runs-nothing
  ;; 6: discard of an instance that never ran is a drop: no copied finalizer
  (checked
   (let [w (vworld) pubs (atom []) fin (atom 0)]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (task (try (core/savepoint :s nil) (finally (swap! fin inc))))
       (is (wait-until #(seq @pubs)))
       (let [i (core/instantiate (first @pubs))]
         (core/discard! i)
         (Thread/sleep 20)
         (is (aget ^objects i rw/W-RELEASED))
         (is (zero? @fin) "the copied finalizer did not run"))
       (core/abandon! (first @pubs))
       (is (wait-until #(= 1 @fin)) "the source's own finalizer runs once")))))

(deftest withdrawing-from-a-released-world-does-nothing
  ;; T21 drops every edge: an unobserve or a withdrawn host wait after the
  ;; release has nothing left to do, and is not refused
  (let [w (core/world)
        t (binding [core/*world* w] (task (await (core/deferred))))
        unobserve (core/observe! t (fn [_ _]))
        unawait (core/value-async t (fn [_ _]))]
    (core/release-world! w)
    (is (nil? (unobserve)))
    (is (nil? (unawait)))))
