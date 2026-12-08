(ns org.replikativ.spindel.tests.dom.render-fixture
  "Fixture of the DOM render tests (phase-d design §5.3, addendum
   §3.8.12). On the JVM each test body runs twice: on an inline world, and
   on `{:inline? false :budget 8}`, both with a manual executor the test
   steps, in verify mode. Reads go through `value-async` while the
   executor is pumped: a blocking read would wait for steps the test must
   take. An inline caller (including a verify-mode handle cleaner) may
   still own a turn when the executor queue is empty. Check for runnable
   work under the gate before declaring the world settled.

   On CLJS a body runs once, on an inline world without a time slice: its
   operations complete before they return (within the budget), so settling
   is a no-op and reads answer synchronously."
  (:require #?(:clj [clojure.test :refer [is testing]]
               :cljs [cljs.test :refer-macros [is testing async]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core]
            #?(:cljs [org.replikativ.spindel.impl.host :as hs])
            #?(:cljs [org.replikativ.spindel.impl.rows :as rw])
            #?(:clj [org.replikativ.spindel.testing.verify :as verify])
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.dom.discharge :as disch])
  #?(:clj (:import [java.util.concurrent Executor LinkedBlockingQueue])))

#?(:clj
   (defn manual-executor
     "[executor queue]: the executor keeps its runnables until the test runs them."
     []
     (let [q (LinkedBlockingQueue.)]
       [(reify Executor (execute [_ r] (.add q r))) q])))

(def max-steps
  "A deadline on every loop of the fixture: a run that does not settle in
   this many steps fails instead of hanging."
  100000)

(def wait-ms
  "A deadline on every wait of the fixture, in milliseconds."
  10000)

#?(:clj
   (defn pump!
     "Runs the queued runnables until none is left. Returns how many ran.
      Throws after `max-steps` runnables (work that never settles)."
     [^LinkedBlockingQueue q]
     (loop [n 0]
       (if-let [r (.poll q)]
         (if (< n max-steps)
           (do (.run ^Runnable r) (recur (inc n)))
           (throw (ex-info "pump!: the world did not settle" {:steps n})))
         n))))

#?(:clj
   (defn- settle-world! [w q]
     (let [deadline (+ (System/nanoTime) (* wait-ms 1000000))]
       (loop [answer nil]
         (when (>= (System/nanoTime) deadline)
           (throw (ex-info "settle!: no idle turn before the deadline" {:ms wait-ms})))
         (pump! q)
         (if answer
           (case (deref answer 1 :waiting)
             :settled nil
             :pending (recur nil)
             :waiting (recur answer))
           ;; Sample between items, including during teardown after release.
           ;; Outstanding timers and parked computations may legitimately remain.
           (let [answer (promise)]
             (#'engine/internal! w #(deliver answer (if (#'engine/work-pending? w) :pending :settled)))
             (recur answer)))))))

(def configs
  "The world configurations every test runs on."
  #?(:clj [{:label "inline" :opts {}}
           {:label "non-inline, budget 8" :opts {:inline? false :budget 8}}]
     ;; no time slice: a turn ends only at its budget, so an inline
     ;; operation completes before it returns however slow the host is
     :cljs [{:label "inline" :opts {:slice-ms 0}}]))

(defn with-world
  "Calls `(f env)` with a fresh world bound, made with `opts` (JVM: in
   verify mode, with a manual executor). env: :w, :inline?, :settle!, the
   mock discharge's map under :mock, and on the JVM the executor's queue
   under :q."
  [opts f]
  #?(:clj
     (let [[ex q] (manual-executor)
           divergences (atom [])
           w (core/world (merge {:verify? true :hook (verify/checking-hook divergences) :executor ex} opts))
           env {:w w :q q :inline? (not (false? (:inline? opts)))
                :settle! #(settle-world! w q)
                :mock (mock/make-mock)}]
       (disch/collect-violations!)
       (try
         (core/with-world w (f env))
         (finally
           (core/release-world! w)
           (settle-world! w q)
           (is (empty? @divergences) (str "Rule R divergences: " (vec (take 3 @divergences)))))))
     :cljs
     (let [w (core/world (merge {:slice-ms 0} opts))
           env {:w w :inline? true :settle! (constantly 0) :mock (mock/make-mock)}]
       (disch/collect-violations!)
       (try
         (core/with-world w (f env))
         (finally (core/release-world! w))))))

#?(:cljs
   (defn guard-done
     "`done` of an async test with a deadline: if it is not called within
      `wait-ms`, the test fails and ends instead of hanging. Idempotent."
     [done]
     (let [fin (atom false)
           t (js/setTimeout (fn []
                              (when (compare-and-set! fin false true)
                                (is false (str "the test did not finish within " wait-ms " ms"))
                                (done)))
                            wait-ms)]
       (fn []
         (when (compare-and-set! fin false true)
           (js/clearTimeout t)
           (done))))))

(defn each-world
  "Calls `(f env)` once per configuration, each in its own `testing`."
  [f]
  (doseq [{:keys [label opts]} configs]
    (testing label (with-world opts f))))

(defn settle!
  "Pumps `env`'s executor to exhaustion."
  [env]
  ((:settle! env)))

(defn call!
  "Calls `(f)` and returns its value. JVM: on another thread while pumping
   `env`'s executor, for host operations that wait for their item, which a
   non-inline world processes only when the test pumps."
  [env f]
  #?(:clj (let [fut (future (f))
                deadline (+ (System/currentTimeMillis) wait-ms)]
            (loop []
              (settle! env)
              (cond (realized? fut) (do (settle! env) @fut)
                    (> (System/currentTimeMillis) deadline)
                    (do (future-cancel fut)
                        (throw (ex-info "call!: no answer before the deadline" {:ms wait-ms})))
                    :else (do (Thread/sleep 1) (recur)))))
     :cljs (f)))

(defn idle!
  "Whether `env`'s world becomes idle (`core/idle?`) once its handed-off
   work has run. On the JVM a host item can enter ingress after a settle
   without being stranded work: a handle drop the collector enqueues when it
   finds a dropped handle (more of them the more the JVM collects, as under
   load). So the world is settled and sampled again until it is idle or the
   deadline (`wait-ms`) passes; stranded work never lets it become idle.
   On CLJS it is sampled once."
  [env]
  #?(:clj (let [deadline (+ (System/currentTimeMillis) wait-ms)]
            (loop []
              (cond (call! env #(core/idle? (:w env))) true
                    (> (System/currentTimeMillis) deadline) false
                    :else (do (settle! env) (Thread/sleep 1) (recur)))))
     :cljs (core/idle? (:w env))))

(defn read!
  "The settled value of `h`, read with value-async while pumping. Throws
   an error result."
  [env h]
  #?(:clj (let [p (promise)]
            (core/value-async h (fn [v err?] (deliver p [v err?])))
            (loop [i 0]
              (settle! env)
              (if (realized? p)
                (let [[v err?] @p] (if err? (throw v) v))
                (if (< i 5000)
                  (do (Thread/sleep 1) (recur (inc i)))
                  (throw (ex-info "read! timed out" {}))))))
     :cljs (let [r (volatile! ::none)]
             (core/value-async h (fn [v err?] (vreset! r [v err?])))
             (let [[v err? :as x] @r]
               (cond (= ::none x) (throw (ex-info "read!: not settled synchronously" {}))
                     err? (throw v)
                     :else v)))))

(defn render!
  "render! of root `h` on `env`'s mock with container :container; settles.
   Returns the mount."
  [env h]
  (let [ctl (render/render! :container h (:discharge (:mock env)))]
    (settle! env)
    ctl))

(defn async-world
  "Calls `(f env done)` with a fresh world made with `opts` bound, for a
   test whose work outlasts the operation that starts it (a turn budget):
   on CLJS handed off work runs in later macrotasks, on the JVM on a
   manual executor when `(:settle! env)` runs it. The test ends at
   `(done)` or at the deadline (`wait-ms`); either way the fns the test
   put in `(:cleanups env)` run (an unmount), then the world is released.
   On CLJS this is the deftest's async value."
  [opts f]
  #?(:clj (let [[ex q] (manual-executor)
                w (core/world (assoc opts :executor ex))
                cleanups (atom [])
                p (promise)]
            (try (core/with-world w (f {:w w :settle! #(settle-world! w q) :cleanups cleanups} #(deliver p true)))
                 (is (true? (deref p wait-ms false)) "the test completes")
                 (finally
                   (doseq [c @cleanups] (c))
                   (core/release-world! w)
                   (settle-world! w q))))
     :cljs (async done*
                  (let [w (core/world opts)
                        active? (volatile! true)
                        cleanups (atom [])
                        done (guard-done (fn []
                                           (vreset! active? false)
                                           (doseq [c @cleanups] (c))
                                           (core/release-world! w)
                                           (js/setTimeout done* 0)))]
                    (core/with-world w
                      (f {:w w :settle! (constantly 0) :cleanups cleanups :active? active?} done))))))

(defn on-revision
  "Calls `(k x)` once the mount's revision reaches `n`, `x` the waiter's
   answer. JVM: runs the handed off work first."
  [env mount n k]
  #?(:clj (settle! env))
  (render/on-revision mount n k))

(defn after-turns
  "Continues outside the revision callback once the world's handed-off
   turns have run. On JS, sample between macrotasks without issuing a
   host item that could itself drive stranded work."
  [env f]
  #?(:clj (do (settle! env) (f))
     :cljs (let [scheduled (aget (:w env) rw/W-SCHEDULED)]
             (letfn [(step []
                       (when @(:active? env)
                         (if (some? (hs/aref-get scheduled))
                           (js/setTimeout step 0)
                           (f))))]
               (js/setTimeout step 0)))))

(defn unmount! [env mount] (call! env #(render/unmount! mount)) (settle! env))
(defn stop! [env mount] (call! env #(render/stop! mount)) (settle! env))

(defn write!
  "Writes `v` to source `h` (a host item; it does not wait) and settles."
  [env h v]
  (core/write! h v)
  (settle! env))

(defn run-deferred!
  "Runs the mock's deferred work (the deferred-effect flushes) and settles."
  [env]
  (mock/run-deferred! (:discharge (:mock env)))
  (settle! env))

(defn leftovers
  "What a torn-down mount left behind, as a vector of keywords; empty when
   the mock's registry, the store, the ledger, the container and the mock's
   live tree model are empty, the committed vdom is nil and the phase is
   :unmounted."
  [env mount]
  (let [{:keys [elements discharge]} (:mock env)]
    (cond-> []
      (not= :unmounted (render/phase mount)) (conj [:phase (render/phase mount)])
      (seq @elements) (conj :registry)
      (seq (mock/children discharge :container)) (conj :container)
      (some pos? (vals (mock/live-state discharge))) (conj [:mock-live (mock/live-state discharge)])
      (not (render/clean? mount)) (conj :mount-state))))

(defn violations
  "The integrity violations collected since the last drain."
  []
  (disch/drain-violations!))
