(ns org.replikativ.spindel.tests.fork-init-test
  "Host fork with a private initial world state (`fork!` `:init-state`) and
   publication after acceptance (spec §8.1 F, H1); `instantiate` publishes
   an instance with all its birth fields set. The races are made
   deterministic: the family's atom maintenance is run synchronously on its
   own thread at registration, and the worlds' executor runs each handoff
   at once on a thread named like the submitting one (asynchronously, as H2
   requires of a world executor), so a test sees which thread handed off."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.impl.lifetime :as lt]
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
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(def ^:private in-flight (java.util.concurrent.atomic.AtomicLong.))

(def namesake
  "A world executor that runs each submission at once on a fresh thread
   named like the submitting thread. It is asynchronous (H2: never on the
   submitting thread's stack); `quiesce!` waits for its submissions."
  (reify java.util.concurrent.Executor
    (execute [_ r]
      (.incrementAndGet in-flight)
      (.start (Thread. ^Runnable #(try (.run ^Runnable r) (finally (.decrementAndGet in-flight)))
                       (.getName (Thread/currentThread)))))))

(defn- quiesce!
  "Waits until every handoff `namesake` started has finished (a drainer
   hands off further work before it ends)."
  []
  (wait-until #(zero? (.get ^java.util.concurrent.atomic.AtomicLong in-flight))))

(defn- on-thread
  "Runs `f` on a fresh thread named `nm` and waits for it."
  [nm f]
  (let [t (Thread. ^Runnable f ^String nm)]
    (.start t)
    (.join t 5000)
    nil))

(defmacro with-synchronous-maintenance
  "The family's atom maintenance runs at once, on its own thread, while the
   requesting thread waits: a registration with a stale sweep generation
   enters the new world before the registering call returns."
  [& body]
  `(with-redefs [hs/metadata-later! (fn ([f#] (on-thread "test-maintenance" f#))
                                      ([f# _#] (on-thread "test-maintenance" f#)))]
     ~@body))

(defn- stale-generation!
  "Advances the family's atom-sweep generation past every copy: a world
   registered next requests maintenance at once (lifetime/register-world!)."
  [w]
  (swap! (:generation (aget ^objects w rw/W-FAMILY)) inc))

(defn- member? [w id]
  (some? (hs/mget (:worlds (aget ^objects w rw/W-FAMILY)) id)))

(defn- committed? [w id]
  (boolean (some #(= [:fork-host id] (:item %)) (verify/log w))))

(defn- next-id [w] (#'engine/peek-id w))

(defn- recorder
  "A task body's record: [world-id world-state thread-name]."
  []
  (let [cw (core/current-world)]
    [(core/world-id cw) (core/world-state cw) (.getName (Thread/currentThread))]))

(deftest init-state-is-seen-by-the-first-slice-under-early-maintenance
  (checked
   (let [accepted (atom #{})
         verify (verify/checking-hook *divergences*)
         w (vworld {:executor namesake
                    :hook (fn [world item]
                            (verify world item)
                            (when (= :fork-host (first item))
                              (swap! accepted conj (second item))))})
         seen (atom [])]
     (stale-generation! w)
     (let [c (with-synchronous-maintenance
               ;; the fork from a host item of w, which first starts a task:
               ;; the child inherits it as runnable work
               (core/host-call! w (fn []
                                    (core/with-world w
                                      (task (swap! seen conj (let [r (recorder)]
                                                               (conj r (contains? @accepted (first r)))))))
                                    (core/fork! w {:init-state (fn [s _] (assoc s :k :init))}))))
           _ (quiesce!)
           cid (core/world-id c)
           mine (filterv #(= cid (first %)) @seen)]
       (is (= 1 (count mine)) "the child's copy of the task ran once")
       (is (= "test-maintenance" (nth (first mine) 2))
           "the child was entered by the family's maintenance, at registration")
       (is (true? (nth (first mine) 3)) "after the parent committed the fork")
       (is (= {:k :init} (second (first mine))) "its first slice sees the initial state")
       (is (= {} (core/world-state w)) "the parent's state is unchanged")
       (is (= {:k :init} (core/world-state c)))))))

(deftest a-default-owner-fork-is-published-after-its-commit
  (checked
   (let [obs (atom [])
         w (core/world {:verify? true
                        :hook (fn [w item]
                                (when (= :fork-host (first item))
                                  (swap! obs conj [:observer (second item) (member? w (second item))])))})
         register lt/register-world!
         regs (atom [])
         c (with-redefs [lt/register-world! (fn [family x id & more]
                                              (swap! regs conj [:register id (committed? w id)])
                                              (apply register family x id more))]
             (core/fork! w))
         cid (core/world-id c)]
     (is (= [[:observer cid false]] @obs) "no family membership at the commit")
     (is (= [[:register cid true]] @regs) "registered once, after the commit")
     (is (member? w cid))
     (testing "the (fork) effect's child and a savepoint basis are registered as before"
       (let [regs (atom [])
             pubs (atom [])]
         (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
         (with-redefs [lt/register-world! (fn [family x id & more]
                                            (swap! regs conj id)
                                            (apply register family x id more))]
           (core/with-world w
             (let [t (task (let [[side child] (core/fork)] (if (= side :parent) (core/world-id child) side)))
                   s (task (core/savepoint :s 1))]
               (is (some #{(core/value t 2000 ::timeout)} @regs) "the effect's child")
               (is (wait-until #(= 1 (count @pubs))))
               (is (some #{(core/world-id (engine/publication-basis (first @pubs)))} @regs) "the basis")
               (core/abandon! (first @pubs))
               (is (= ::core/cancelled (:type (ex-data (try (core/value s 2000 ::timeout) (catch Exception e e))))))))))))))

(deftest a-throwing-initializer-leaves-only-an-id-gap
  (checked
   (let [w (vworld)
         state (fn [] {:epoch (aget ^objects w rw/W-EPOCH)
                       :tokens (some-> (aget ^objects w rw/W-TOKENS) count) :log (count (verify/log w))})
         before (state)
         n (next-id w)
         got (atom nil)
         e (try (core/fork! w {:init-state (fn [s ctx]
                                             (reset! got [s ctx])
                                             (throw (ex-info "init failed" {::init true})))})
                nil
                (catch clojure.lang.ExceptionInfo e e))]
     (is (::init (ex-data e)) "the initializer's throw is the fork's")
     (is (= [{} {:world-id n}] @got) "called with the source state and the child's id")
     (is (= (inc n) (next-id w)) "the child's id stays unused")
     (is (= before (state)) "no epoch step, MVCC token or log item")
     (let [s (core/with-world w (core/signal 1))
           _ (is (= (+ 2 n) (next-id w)) "an ordinary allocation takes the next id")
           c (core/fork! w {:init-state (fn [s {:keys [world-id]}] (assoc s :id world-id))})]
       (is (= (+ 2 n) (core/world-id c)) "the next fork takes the id after it")
       (is (= [:fork-host (core/world-id c)] (:item (peek (verify/log w)))))
       (is (= {:id (core/world-id c)} (core/world-state c)) "the initializer saw the child's own id")
       (is (= 1 (core/value (core/in-world c s) 1000 ::timeout)))))))

(deftest a-throwing-observer-does-not-undo-an-accepted-fork
  (let [w (core/world {:verify? true
                       :hook (fn [_ item]
                               (when (= :fork-host (first item)) (throw (ex-info "observer failed" {}))))})
        seen (atom [])
        err (java.io.StringWriter.)
        c (binding [*err* err]
            (core/host-call! w (fn []
                                 (core/with-world w (task (swap! seen conj (recorder))))
                                 (core/fork! w {:init-state (fn [s _] (assoc s :k :init))}))))
        cid (core/world-id c)]
    (is (some? cid) "the fork returns the child")
    (is (committed? w cid) "the fork is accepted")
    (is (member? w cid) "and published")
    (is (wait-until #(some (fn [[id]] (= cid id)) @seen)) "the child was handed off")
    (is (= {:k :init} (second (first (filter #(= cid (first %)) @seen)))))
    (is (re-find #"commit observer failed" (str err)) "the observer's throw is reported")))

(deftest a-fork-queued-before-a-release-is-refused
  (checked
   (let [w (vworld)
         queued #(count (seq (aget ^objects w rw/W-INGRESS)))
         n (next-id w)]
     (let [f (with-held-gate [w :turn]
               (let [f (future (try (core/fork! w {:init-state (fn [s _] (assoc s :k 1))}) (catch Throwable t t)))]
                 (is (wait-until #(= 1 (queued))) "the fork is admitted and queued")
                 (core/release-world! w)               ; T21 first
                 f))]
       (let [r (deref f 2000 ::timeout)]
         (is (= ::core/released (:type (ex-data r))) "the fork is refused when its item runs")
         (is (= n (next-id w)) "no child id")
         (is (not-any? #(= :fork-host (first (:item %))) (verify/log w))))))))

(deftest a-fork-from-a-host-item-never-enters-the-child-under-the-parent-gate
  (checked
   (let [parent (promise)
         nested (atom 0)
         ex (reify java.util.concurrent.Executor
              (execute [_ r]
                (when (and (realized? parent) (hs/held? (aget ^objects @parent rw/W-LOCK)))
                  (swap! nested inc))
                (.execute ^java.util.concurrent.Executor namesake r)))
         w (vworld {:executor ex})
         seen (atom [])]
     (deliver parent w)
     (let [c (core/host-call! w (fn []
                                  (core/with-world w (task (swap! seen conj (recorder))))
                                  (core/fork! w {:init-state (fn [s _] (assoc s :k :init))})))
           cid (core/world-id c)]
       (is (zero? @nested) "no handoff runs under the parent's gate")
       (is (wait-until #(some (fn [[id]] (= cid id)) @seen)) "the child runs after the gate")
       (is (= {:k :init} (second (first (filter #(= cid (first %)) @seen)))))))))

(defn- release-refusing-observer
  "A commit observer that throws at every T21 (`[:release-world]`), after
   checking Rule R."
  []
  (let [check (verify/checking-hook *divergences*)]
    (fn [w item]
      (check w item)
      (when (= :release-world (first item)) (throw (ex-info "observer failed" {}))))))

(deftest a-fork-whose-insertion-fails-is-released-unpublished
  (checked
   (let [w (core/world {:verify? true :hook (release-refusing-observer)})
         register lt/register-world!
         n (next-id w)                       ; the child's id
         e (binding [*err* (java.io.StringWriter.)]
             (with-redefs [lt/register-world! (fn [family x id & more]
                                                ;; fails before the registry insertion
                                                (when (= id n) (throw (ex-info "registry full" {})))
                                                (apply register family x id more))]
               (try (core/fork! w) nil (catch clojure.lang.ExceptionInfo e e))))
         c (:child (ex-data e))]
     (is (:child (ex-data e)) "surfaced to the caller, with the child")
     (is (committed? w (core/world-id c)) "the fork stays accepted")
     (is (not (member? w (core/world-id c))) "no family membership")
     (is (true? (core/await-complete c 2000 ::timeout))
         "the child is released and completes, although the observer throws at its T21")
     (let [report (promise)]
       (core/observe-close! (core/close-world! w c) #(deliver report %))
       (is (= [] (deref report 2000 ::timeout))))
     (binding [*err* (java.io.StringWriter.)] (core/release-world! w))
     (is (true? (core/await-complete w 2000 ::timeout)) "the owner's obligation ended"))))

(def ^:private objects-class (Class/forName "[Ljava.lang.Object;"))

(defn- world-row? [x] (and (instance? objects-class x) (= rw/T-WORLD (aget ^objects x rw/TYPE))))

(deftest a-failure-after-insertion-is-the-published-childs
  ;; the insertion publishes the child (maintenance enters it at once), then
  ;; the sweep request fails: the fork returns its published child, whose
  ;; collection action was installed before the insertion
  (checked
   (let [w (vworld {:executor namesake})
         seen (atom [])
         err (java.io.StringWriter.)
         on-collect hs/on-collect!
         actions (atom {})
         fail-once (atom true)
         _ (stale-generation! w)
         c (with-redefs [hs/metadata-later! (fn [f & _]
                                              (on-thread "test-maintenance" f)
                                              (when (compare-and-set! fail-once true false)
                                                (throw (ex-info "scheduler down" {}))))
                         hs/on-collect! (fn [x action]
                                          (when (and (world-row? x) (not (identical? x w)))
                                            (swap! actions assoc (aget ^objects x rw/ID)
                                                   [action (member? w (aget ^objects x rw/ID))]))
                                          (on-collect x action))]
             (binding [*err* err]
               (core/host-call! w (fn []
                                    (core/with-world w (task (swap! seen conj (recorder))))
                                    (core/fork! w {:init-state (fn [s _] (assoc s :k :init))})))))
         _ (quiesce!)
         cid (core/world-id c)
         [action member-at-install] (get @actions cid)]
     (is (false? @fail-once) "the sweep request failed")
     (is (= [[cid {:k :init} "test-maintenance"]] (filterv #(= cid (first %)) @seen))
         "maintenance entered the child at its publication")
     (is (member? w cid) "the fork returned its published child")
     (is (committed? w cid))
     (is (re-find #"fork publication failed" (str err)) "the failure is reported")
     (is (false? member-at-install) "the collection action was installed before the insertion")
     (action)                                ; the child's collection
     (is (not (member? w cid)) "its collection removes its registry entry")
     (is (= :collected (.get ^java.util.concurrent.atomic.AtomicReference (aget ^objects c rw/W-KID-TOKEN))))
     (is (zero? (hs/kids-count (aget ^objects w rw/W-KIDS))) "and acknowledges its owner"))))

(deftest a-failed-collection-action-leaves-the-child-unpublished
  ;; sol's probe: a child whose collection action cannot be installed must
  ;; not strand its owner
  (checked
   (let [w (vworld)
         on-collect hs/on-collect!
         e (with-redefs [hs/on-collect! (fn [x action]
                                          (if (and (world-row? x) (not (identical? x w)))
                                            (throw (ex-info "cleaner failed" {}))
                                            (on-collect x action)))]
             (try (core/fork! w) nil (catch clojure.lang.ExceptionInfo e e)))
         c (:child (ex-data e))]
     (is (:child (ex-data e)) "a failure before the insertion: unpublished")
     (is (not (member? w (core/world-id c))) "never in the registry")
     (is (true? (core/await-complete c 2000 ::timeout)) "the child is released and completes")
     (core/release-world! w)
     (is (true? (core/await-complete w 2000 ::timeout)) "the owner is acknowledged and completes"))))

(deftest a-throwing-observer-cannot-block-a-release
  (binding [*divergences* (atom [])]
    (let [w (core/world {:verify? true :hook (release-refusing-observer)})]
      (binding [*err* (java.io.StringWriter.)] (core/release-world! w))
      (is (true? (core/await-complete w 2000 ::timeout)) "T21 commits and the world completes"))))

(deftest the-release-observer-sees-the-released-world
  (let [seen (atom [])
        w (core/world {:verify? true
                       :hook (fn [w item]
                               (when (= :release-world (first item))
                                 (swap! seen conj (aget ^objects w rw/W-RELEASED))))})]
    (core/release-world! w)
    (is (= [true] @seen) "T21 is complete when its observer runs")
    (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest the-checking-harness-records-its-own-errors
  (let [acc (atom [])]
    ((verify/checking-hook acc) (object-array 1) [:x])
    (is (= [[[:x] true]] (mapv (juxt :item (comp some? :observer-error)) @acc))
        "a check that throws is a divergence, not an empty list")))

(deftest a-failing-report-cannot-interrupt-a-fork
  (let [w (core/world {:verify? true
                       :hook (fn [_ item] (when (= :fork-host (first item)) (throw (ex-info "observer failed" {}))))})
        closed (proxy [java.io.Writer] []
                 (write [& _] (throw (java.io.IOException. "Stream closed")))
                 (flush [] (throw (java.io.IOException. "Stream closed")))
                 (close []))
        c (binding [*err* closed] (core/fork! w))]
    (is (member? w (core/world-id c)) "published and returned")
    (is (committed? w (core/world-id c)))))

(deftest a-queued-forks-child-is-handed-off-after-the-source-gate
  ;; the fork's reply is delivered from inside the drainer's turn; the
  ;; waiting caller must not run the child while that turn holds the gate
  (checked
   (let [w (vworld {:executor namesake})
         ^java.util.concurrent.locks.ReentrantLock lk (aget ^objects w rw/W-LOCK)
         queued #(count (seq (aget ^objects w rw/W-INGRESS)))
         seen (atom [])
         entered (promise)
         go (promise)]
     (let [[fork next-item]
           ;; no hand-off: the drainer below is the test's
           (with-held-gate [w :strand]
             ;; under the held gate: created at once, runnable, not run
             (core/with-world w
               (task (swap! seen conj [(core/world-id (core/current-world)) (.isLocked lk)])))
             (let [fork (future (core/fork! w {:init-state (fn [s _] (assoc s :k 1))}))
                   _ (is (wait-until #(= 1 (queued))) "the fork is queued")
                   next-item (future (core/host-call! w (fn [] (deliver entered true) (deref go 5000 nil))))]
               (is (wait-until #(= 2 (queued))) "and an item after it")
               [fork next-item]))
           drainer (future (#'engine/process! w))
           _ (is (deref entered 5000 false) "the drainer is inside the next item")
           c (deref fork 5000 ::timeout)
           cid (core/world-id c)]
       (is (= [] (filterv #(= cid (first %)) @seen))
           "the caller's reply did not run the child while the drainer holds the gate")
       (deliver go true)
       @drainer @next-item
       (is (wait-until #(some (fn [[id]] (= cid id)) @seen)))
       (is (= [[cid false]] (filterv #(= cid (first %)) @seen)) "the child ran after the gate was released")))))

(deftest separate-owner-forks-refuse-init-state
  (let [w (core/world) o (core/fork! w)]
    (is (= :init-state (:reason (ex-data (try (core/fork! w {:owner o :init-state identity}) nil
                                              (catch clojure.lang.ExceptionInfo e e))))))
    (is (some? (core/world-id (core/fork! w {:owner o}))) "without it, unchanged")
    (is (= {:a 1} (core/world-state (core/fork! w {:owner w :init-state (fn [s _] (assoc s :a 1))})))
        "the source itself is the default owner")))

(deftest instantiate-publishes-an-unborn-instance
  (checked
   (let [w (vworld {:executor namesake})
         pubs (atom [])
         seen (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     ;; one host item starts two tasks: the first publishes at its savepoint
     ;; while the second is still runnable, so the basis inherits it
     (core/host-call! w (fn []
                          (core/with-world w
                            (task (core/savepoint :s nil) (swap! seen conj (conj (recorder) :resumed)))
                            (task (swap! seen conj (recorder))))))
     (is (= 1 (count @pubs)))
     (stale-generation! w)
     (let [i (with-synchronous-maintenance
               (core/instantiate (first @pubs) {:init-state #(assoc % :k :init)}))
           iid (core/world-id i)
           mine #(filterv (fn [r] (= iid (first r))) @seen)]
       (quiesce!)
       (is (member? w iid) "published")
       (is (= [] (mine)) "maintenance at registration runs no inherited work: the instance is unborn")
       (is (= {:k :init} (core/world-state i)))
       (core/activate! i :go)
       (is (wait-until #(= 2 (count (mine)))))
       (is (= #{[iid {:k :init}]} (set (map #(subvec % 0 2) (mine))))
           "after activation the inherited work runs, and sees the initial state")
       (is (= 2 (count (mine))))
       (core/abandon! (first @pubs))))))

(deftest a-nested-fork-of-another-world-hands-off-after-the-enclosing-gate
  ;; a host item of `a` forks `b` (the claim path, which runs b's turn under
  ;; a's gate): b's after-gate work waits for a's gate too
  (checked
   (let [a (vworld)
         b (vworld {:executor namesake})
         ^java.util.concurrent.locks.ReentrantLock la (aget ^objects a rw/W-LOCK)
         seen (atom [])]
     ;; under b's held gate: created at once, runnable, not run; no hand-off,
     ;; so the child inherits it runnable
     (with-held-gate [b :strand]
       (core/with-world b
         (task (swap! seen conj [(core/world-id (core/current-world)) (.isLocked la)]))))
     (let [c (core/host-call! a (fn [] (core/fork! b)))
           cid (core/world-id c)]
       (is (wait-until #(some (fn [[id]] (= cid id)) @seen)))
       (is (= [[cid false]] (filterv #(= cid (first %)) @seen))
           "the child ran after a's gate was released, not under it")))))

(deftest a-savepoint-basis-never-runs
  ;; the basis is published while a sibling task is still runnable in its
  ;; copy, and its stale sweep generation has maintenance enter it at once
  (checked
   (let [w (vworld {:executor namesake})
         pubs (atom [])
         seen (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (stale-generation! w)
     (with-synchronous-maintenance
       (core/host-call! w (fn []
                            (core/with-world w
                              (task (core/savepoint :s nil) :after)
                              (task (swap! seen conj (recorder)))))))
     (quiesce!)
     (let [p (first @pubs)
           bid (core/world-id (engine/publication-basis p))]
       (is (member? w bid) "the basis is registered")
       (is (= [] (filterv #(= bid (first %)) @seen)) "no work runs in the basis")
       (testing "an instance of it runs the inherited work once activated"
         (let [i (doto (core/instantiate p) (core/activate! :go))]
           (is (wait-until #(some (fn [[id]] (= (core/world-id i) id)) @seen)))))
       (core/abandon! p)))))

(deftest a-fork-effects-child-runs-only-after-the-fork-commits
  ;; the child is published after `[:fork r c]`: maintenance forced at its
  ;; publication enters it, and its first slice finds the fork logged
  (checked
   (let [w (vworld {:executor namesake})
         seen (atom [])
         forked? (fn [cid] (boolean (some #(and (= :fork (first (:item %))) (= cid (nth (:item %) 2)))
                                          (verify/log w))))]
     (stale-generation! w)
     (with-synchronous-maintenance
       (core/with-world w
         (task (let [[side child] (core/fork)]
                 (if (= side :child)
                   (let [id (core/world-id (core/current-world))]
                     (swap! seen conj [id (forked? id) (.getName (Thread/currentThread))]))
                   (await (core/deferred)))))))
     (quiesce!)
     (is (= 1 (count @seen)) "the child's copy of the run resumed")
     (let [[_ logged? thread] (first @seen)]
       (is (= "test-maintenance" thread) "maintenance entered the child at its publication")
       (is (true? logged?) "after the parent logged [:fork r c]")))))

(deftest a-savepoint-basis-is-frozen
  ;; S1: no host operation reaches a basis; its instances keep the inherited
  ;; work and the publication-time state
  (checked
   (let [w (vworld {:executor namesake})
         pubs (atom [])
         seen (atom [])
         refusal (fn [f] (:reason (ex-data (try (f) nil (catch clojure.lang.ExceptionInfo e e)))))
         frozen? (fn [f] (= :frozen (refusal f)))
         ;; a handler (host code in the publishing world's gate) reaching the basis
         in-handler (atom nil)]
     (core/install-handlers! w {:s (fn [p]
                                     (swap! pubs conj p)
                                     (reset! in-handler (refusal #(core/install-handlers! (engine/publication-basis p) {:s (fn [_] :replaced)}))))})
     (core/host-call! w (fn []
                          (core/with-world w
                            (task (core/savepoint :s nil) :after)
                            (task (swap! seen conj (recorder))))))
     (let [p (first @pubs)
           b (engine/publication-basis p)
           bid (core/world-id b)]
       (let [child (core/fork! w {:owner b})]
         (is (true? (core/await-complete child 2000 false)) "a frozen basis cannot accept a child")
         (is (zero? (hs/kids-count (aget ^objects b rw/W-KIDS)))))
       (is (frozen? #(core/activate! b :go)) "activate! is refused")
       (is (frozen? #(core/swap-world! b assoc :k 1)) "a world-state change is refused")
       (is (frozen? #(core/send-world! b (fn [] nil))) "a sent item is refused")
       (is (frozen? #(core/with-world b (task :spawned))) "a spawn is refused")
       (is (frozen? #(core/install-handlers! b {:s (fn [_] :replaced)})) "nor can the host")
       (is (frozen? #(core/release-world! b)) "discard! is refused")
       (is (frozen? #(core/release-world! b)) "release-world! is refused")
       (is (frozen? #(core/close-world! w b)) "a close request is refused")
       (is (not (core/released? b)) "the basis stays an anchor until S9")
       (is (= [:s] (keys (aget ^objects b rw/W-SP-HANDLERS))) "its handler table is unchanged")
       (quiesce!)
       (is (= :frozen @in-handler) "a handler cannot change the basis's handler table")
       (is (= [] (filterv #(= bid (first %)) @seen)) "nothing ran in the basis")
       (let [i (doto (core/instantiate p) (core/activate! :go))
             iid (core/world-id i)]
         (is (wait-until #(some (fn [[id]] (= iid id)) @seen)) "an instance runs the inherited sibling")
         (is (= [[iid {}]] (mapv #(subvec % 0 2) (filterv #(= iid (first %)) @seen)))
             "with the basis's unchanged state"))
       (core/abandon! p)))))

(deftest a-fork-effects-unpublished-child-admits-no-work
  ;; the child's publication fails before its insertion: the run still gets
  ;; [:parent child], but the child takes no host work, and its queued
  ;; release completes it and acknowledges the run's scope
  (checked
   (let [w (vworld)
         on-collect hs/on-collect!
         fired (atom false)
         ran (atom false)
         err (java.io.StringWriter.)
         kid (promise)
         t (binding [*err* err]
             (with-redefs [hs/on-collect! (fn [x action]
                                            (if (and (world-row? x) (not (identical? x w))
                                                     (compare-and-set! fired false true))
                                              (throw (ex-info "cleaner failed" {}))
                                              (on-collect x action)))]
               (core/with-world w
                 (task (let [[side child] (core/fork)]
                         (if (= side :parent)
                           (do (deliver kid child)
                               (try (core/send-world! child #(reset! ran true)) :accepted
                                    (catch clojure.lang.ExceptionInfo e
                                      (if (= ::core/released (:type (ex-data e))) :refused (throw e)))))
                           :child))))))
         child (deref kid 2000 nil)]
     (is @fired "the insertion failed")
     (is (= :refused (core/value t 2000 ::timeout)) "no host work is admitted to the child")
     (is (not (member? w (core/world-id child))) "unpublished")
     (is (true? (core/await-complete child 2000 ::timeout)) "its queued release completes it")
     (let [report (promise)]
       (core/observe-close! (core/close-world! w child) #(deliver report %))
       (is (= [] (deref report 2000 ::timeout))))
     (is (false? @ran))
     (is (re-find #"fork publication failed" (str err)))
     (core/release-world! w)
     (is (true? (core/await-complete w 2000 ::timeout)) "the run's scope was acknowledged"))))

(deftest a-fork-effects-publication-failure-after-insertion-is-reported
  ;; the sweep request fails after the insertion: the child stays published,
  ;; and its copy of the run resumes
  (checked
   (let [w (vworld)
         err (java.io.StringWriter.)
         seen (atom [])
         _ (stale-generation! w)
         later hs/metadata-later!
         fail-once (atom true)
         kid (promise)
         t (binding [*err* err]
             (with-redefs [hs/metadata-later! (fn [f & more]
                                                (if (compare-and-set! fail-once true false)
                                                  (throw (ex-info "scheduler down" {}))
                                                  (apply later f more)))]
               (core/with-world w
                 (task (let [[side child] (core/fork)]
                         (if (= side :parent)
                           (do (deliver kid (core/world-id child))
                               (await (core/deferred)))   ; the run's scope keeps the child
                           (swap! seen conj (core/world-id (core/current-world)))))))))
         cid (deref kid 2000 nil)]
     (is (false? @fail-once) "the child's sweep request failed")
     (is (member? w cid) "published")
     (is (wait-until #(= [cid] @seen)) "the child's copy of the run resumed")
     (is (re-find #"fork publication failed" (str err)) "the failure is reported")
     (core/cancel-task! t))))
