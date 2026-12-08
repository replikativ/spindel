;; C1 log samples for the oracle (samples 22-27): each world's own log, plus a
;; `log-sample-N-observations.edn` sidecar. World completion and child tokens are
;; derived state, never log items; the sidecar records them at host checkpoints:
;;   [{:step i10-task-view :log-length {world-name n} :obs {world-name {...}}} ...]
;; :log-length is the length of that world's log at the checkpoint. Per world:
;; :complete? :released? :runs (unretired runs, W-RUNS) :kids (owned child
;; obligations, nil before the first) :token (its own kid cell: :none = not yet
;; accepted, :installed = accepted by its owner, :done = completed or collected and
;; acknowledged; nil for a world nobody can own, such as a fresh root).
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-c1.clj
(ns samples-c1
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld
  ([acc] (vworld acc {}))
  ([acc opts] (core/world (merge {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))} opts))))

(defn- obs [^objects w]
  {:complete? (core/complete? w)
   :released? (boolean (aget w rw/W-RELEASED))
   :runs (long (or (aget w rw/W-RUNS) 0))
   :kids (when-let [k (aget w rw/W-KIDS)] (hs/kids-count k))
   :token (when-let [^java.util.concurrent.atomic.AtomicReference c (aget w rw/W-KID-TOKEN)]
            (let [v (.get c)] (cond (nil? v) :none (= :done v) :done :else :installed)))})

(defn checkpoint!
  "Records the observations of `worlds` ({name world}) after the host step `step`,
   once the worlds have had a moment to settle."
  [sidecar worlds step]
  (Thread/sleep 60)
  (swap! sidecar conj {:step step
                       :log-length (into (sorted-map) (map (fn [[n w]] [n (count (verify/log w))])) worlds)
                       :obs (into (sorted-map) (map (fn [[n w]] [n (obs w)])) worlds)}))

(defn finish! [n worlds sidecar acc]
  (gs/expect-agrees! acc (str n))
  (doseq [[nm w] worlds]
    (prn (dump! (str dir "log-sample-" n "-" (name nm) ".edn") (verify/log w))))
  (spit (str dir "log-sample-" n "-observations.edn") (with-out-str (clojure.pprint/pprint @sidecar)))
  (prn :sample n :divergences @acc))

(defn- stubborn
  "Host work that ignores interruption until `stop` is delivered."
  [stop started]
  (fn []
    (deliver started true)
    (loop [] (when-not (realized? stop) (try (Thread/sleep 5) (catch InterruptedException _)) (recur)))
    :stopped))

;; 22 (T14): a host [:cancel r] on a run whose scope holds a task, a nested explicit scope
;; with its own task, and a fork made by the run's `(fork)` effect (owned by the run's
;; scope). One :cancel item; the subtree (both scoped tasks, the fork) is derived.
(let [acc (atom []) sc (atom []) w (vworld acc) kid (promise) parked (promise)]
  (core/with-world w
    (let [t (task (let [[side _child] (core/fork)]
                    (if (= side :child)
                      (await (core/deferred))
                      (core/with-scope
                        (task (await (core/deferred)))
                        (core/with-scope
                          (task (await (core/deferred)))
                          (deliver kid _child)
                          (deliver parked true)
                          (await (core/deferred)))))))
          child (deref kid 2000 nil)
          _ (deref parked 2000 nil)
          ws {:parent w :child child}]
      (checkpoint! sc ws :parked)
      (core/cancel-task! t)
      (checkpoint! sc ws :cancelled)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-item! (verify/log w) :cancel "22: one host cancel of the run")
      (gs/expect-item! (verify/log w) :fork "22: the run forks a child owned by its scope")
      (gs/expect! (core/complete? w) "22: the world completes at release")
      (finish! 22 ws sc acc))))

;; 23a: a host fork whose owner's gate is busy at fork time; the child is released and
;; completes before its owner accepts it, then the owner is released and completes.
(let [acc (atom []) sc (atom []) src (vworld acc) _ (core/with-world src (core/signal 0))
      owner (core/fork! src) hold (promise) holding (promise) left (promise)]
  ;; the holder occupies the owner's gate from `holding` until `hold`, and marks `left` when it lets go
  (future (core/host-call! owner (fn [] (deliver holding true) (deref hold 30000 nil) (deliver left true) nil)))
  (gs/expect! (true? (deref holding 2000 nil)) "23a: the holder occupies the owner's gate before the fork")
  (let [child (core/fork! src {:owner owner})
        ws {:src src :owner owner :child child}]
    (checkpoint! sc ws :forked-owner-busy)
    (gs/expect! (not (realized? left)) "23a: the owner's gate is busy at the fork")
    (core/release-world! child)
    (gs/expect! (true? (core/await-complete child 2000 :timeout)) "23a: the child completes while its owner is busy")
    (checkpoint! sc ws :child-complete)
    (gs/expect! (not (realized? left)) "23a: the owner's gate is still busy at the child's completion")
    (deliver hold true)
    (gs/expect! (true? (deref left 2000 nil)) "23a: the holder lets go")
    (checkpoint! sc ws :owner-free)
    (core/release-world! owner)
    (core/await-complete owner 2000 :timeout)
    (core/release-world! src)
    (core/await-complete src 2000 :timeout)
    (checkpoint! sc ws :all-released)
    (gs/expect! (= 2 (count (gs/entries (verify/log src) :fork-host true))) "23a: two host forks of src")
    (gs/expect! (every? core/complete? [src owner child]) "23a: every world completes")
    (finish! "23a" ws sc acc)))

;; 23b: an instance activated (born, owned by its owner's root scope), released at once;
;; it completes and acknowledges its owner, which then completes at release.
(let [acc (atom []) sc (atom []) w (vworld acc) pubs (atom {})]
  (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
  (core/with-world w
    (task [:resumed (core/savepoint :choose :b)])
    (loop [n 0] (when (and (< n 400) (not (get @pubs :b))) (Thread/sleep 5) (recur (inc n))))
    (let [pub (get @pubs :b)
          i (core/instantiate pub)
          ws {:parent w :instance i}]
      (checkpoint! sc ws :instantiated)
      (core/activate! i :x)
      (checkpoint! sc ws :activated)
      (core/release-world! i)
      (core/await-complete i 2000 :timeout)
      (checkpoint! sc ws :instance-complete)
      (core/abandon! pub)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-item! (verify/log i) :resource-fire "23b: the instance is activated")
      (gs/expect! (every? core/complete? [i w]) "23b: the instance and its owner complete")
      (finish! "23b" ws sc acc))))

;; 24: an unborn instance released before activation: nothing in it ever ran; it is
;; complete at once, a later activate! is refused ("world released"), and the owner completes.
(let [acc (atom []) sc (atom []) w (vworld acc) pubs (atom {})]
  (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
  (core/with-world w
    (task [:resumed (core/savepoint :choose :b)])
    (loop [n 0] (when (and (< n 400) (not (get @pubs :b))) (Thread/sleep 5) (recur (inc n))))
    (let [pub (get @pubs :b)
          i (core/instantiate pub)
          ws {:parent w :instance i}]
      (checkpoint! sc ws :instantiated)
      (core/release-world! i)
      (core/await-complete i 2000 :timeout)
      (checkpoint! sc ws :released-unborn)
      (let [r (try (core/activate! i :x) :accepted (catch Exception e (ex-message e)))]
        (prn :sample-24-activate r)
        (gs/expect! (= "world released" r) "24: activation after release is refused"))
      (checkpoint! sc ws :activate-after-release)
      (core/abandon! pub)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-no-item! (verify/log i) :resource-fire "24: nothing in the unborn instance ran")
      (gs/expect! (every? core/complete? [i w]) "24: the instance and its owner complete")
      (finish! 24 ws sc acc))))

;; 25 (W4): a cancelled run whose finally awaits a pending deferred: the await is refused
;; and the run ends with the refusal, [:complete r 2 [:opaque v]].
(let [acc (atom []) sc (atom []) w (vworld acc) started (promise)]
  (core/with-world w
    (let [d (core/deferred)
          t (task (try (deliver started true) (await (core/deferred))
                       (finally (await d))))
          ws {:w w}]
      (deref started 2000 nil)
      (checkpoint! sc ws :parked)
      (core/cancel-task! t)
      (let [r (try (core/value t 2000 :timeout) (catch Exception e (ex-data e)))]
        (prn :sample-25-result r)
        (gs/expect! (= :org.replikativ.spindel.core/cancelled (:type r)) "25: the run ends cancelled"))
      (checkpoint! sc ws :cancelled)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-item! (verify/log w) :cancel "25: the parked run is cancelled")
      (gs/expect-item! (verify/log w) :await "25: the finally's await is refused" false)
      (finish! 25 ws sc acc))))

;; 25b (W4, normal entry): a run whose body returned and whose finally awaits a pending
;; deferred: the await is refused and the run fails with it, [:complete r 2 [:opaque v]].
;; (On cancellation entry, 25, the refusal is raised the same way but the run is already
;; settled as cancelled: it retires through :finalize without a :complete item.)
(let [acc (atom []) sc (atom []) w (vworld acc) ws {:w w}]
  (core/with-world w
    (let [d (core/deferred)
          t (task (try :body (finally (await d))))]
      (let [r (try (core/value t 2000 :timeout) (catch Exception e (ex-data e)))]
        (prn :sample-25b-result r)
        (gs/expect! (= [:org.replikativ.spindel.core/invalid :finalizer] ((juxt :type :reason) r)) "25b: the run fails with the finally's refusal"))
      (checkpoint! sc ws :failed)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-item! (verify/log w) #(and (= :complete (first %)) (= 2 (nth % 2 nil))) "25b: [:complete r 2 ...]")
      (finish! "25b" ws sc acc))))

;; 26a (await-op): cancelled before its start ran (an executor holds the start); the op
;; never starts.
(let [acc (atom []) sc (atom [])
      held (java.util.concurrent.LinkedBlockingQueue.)
      ex (reify java.util.concurrent.Executor (execute [_ r] (.add held r)))
      run-held! #(loop [] (when-let [r (.poll held)] (.run ^Runnable r) (recur)))
      starts (atom 0)
      w (vworld acc {:executor ex})
      ws {:w w}]
  (core/with-world w
    (let [t (task (core/await-op (fn [res _] (swap! starts inc) (res :ran))))]
      (core/cancel-task! t)
      (run-held!)
      (checkpoint! sc ws :cancelled-before-start)
      (core/release-world! w)
      (dotimes [_ 20] (run-held!) (Thread/sleep 5))
      (checkpoint! sc ws :released)
      (prn :sample-26a-starts @starts)
      (gs/expect! (zero? @starts) "26a: the op never starts")
      (gs/expect-item! (verify/log w) :cancel "26a: the run is cancelled before the start")
      (finish! "26a" ws sc acc))))

;; 26b: cancelled after its start: the op's on-cancel hook runs; the run settles promptly;
;; the world completes only after the op settled.
(let [acc (atom []) sc (atom []) w (vworld acc) stop (promise) started (promise) ws {:w w}]
  (core/with-world w
    (let [t (task (core/await-op (fn [res _]
                                   (core/on-cancel! (fn [] (deliver stop true)))
                                   (deliver started true)
                                   (future (deref stop 5000 nil) (Thread/sleep 50) (res :late)))))]
      (deref started 2000 nil)
      (checkpoint! sc ws :started)
      (core/cancel-task! t)
      (try (core/value t 2000 :timeout) (catch Exception _ nil))
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (realized? stop) "26b: the op's on-cancel hook ran")
      (gs/expect-item! (verify/log w) :cancel "26b: the run is cancelled after the start")
      (gs/expect! (core/complete? w) "26b: the world completes after the op settled")
      (finish! "26b" ws sc acc))))

;; 26c: an op that resolved during its start (the run is done) but whose start still waits
;; for its stop hook: release cancels it and the world completes after the hook.
(let [acc (atom []) sc (atom []) w (vworld acc) stop (promise) ws {:w w}]
  (core/with-world w
    (let [t (task (core/await-op (fn [res _]
                                   (core/on-cancel! (fn [] (deliver stop true)))
                                   (res :early)
                                   (deref stop 5000 nil))))]
      (let [r (core/value t 2000 :timeout)]
        (prn :sample-26c-result r)
        (gs/expect! (= :early r) "26c: the op resolved during its start"))
      (checkpoint! sc ws :run-done-op-running)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (realized? stop) "26c: release ran the stop hook")
      (gs/expect! (core/complete? w) "26c: the world completes after the hook")
      (finish! "26c" ws sc acc))))

;; 27 (W1): release with an unretired run (an offload that ignores interruption); the
;; world completes at that run's T13 retirement after the offload returns.
(let [acc (atom []) sc (atom []) w (vworld acc) stop (promise) started (promise) ws {:w w}]
  (core/with-world w
    (let [t (task (core/offload (stubborn stop started)))]
      (deref started 2000 nil)
      (checkpoint! sc ws :running)
      (core/release-world! w)
      (try (core/value t 2000 :timeout) (catch Exception _ nil))
      (checkpoint! sc ws :released-runs-left)
      (gs/expect! (not (core/complete? w)) "27: the unretired run keeps the released world incomplete")
      (deliver stop true)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :complete)
      (gs/expect! (core/complete? w) "27: the world completes at the run's retirement")
      (finish! 27 ws sc acc))))

;; 28 (ansatz C1 stage B, question 5): T21 cancels an observed computation's run, whose
;; cleanup slice tries to observe and pin another computation c2 and writes a signal c2
;; tracks. The observe and pin are refused (no new root after release; Z#40 allows the
;; write), c2 never runs, and the world completes after the slice.
(let [acc (atom []) sc (atom []) w (vworld acc) seen (atom []) ws {:w w}]
  (core/with-world w
    (let [s (core/signal 0)
          c2 (spin (* 10 (iv/get-new (track s))))
          attempt (fn [label f] (try (f) [label :accepted] (catch Exception e [label (ex-message e)])))
          c (spin (try (await (core/deferred))
                       (finally
                         (swap! seen conj (attempt :observe #(core/observe! c2 (fn [_ _]))))
                         (swap! seen conj (attempt :pin #(core/pin! c2)))
                         (swap! seen conj (attempt :write #(core/write! s 5))))))
          _ (core/observe! c (fn [_ _]))]
      (core/value (core/signal 0) 200 nil)
      (checkpoint! sc ws :parked)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (prn :sample-28-seen @seen)
      (gs/expect! (= [[:observe "world released"] [:pin "world released"] [:write :accepted]] @seen) "28: observe and pin refused, the write admitted")
      (gs/expect-item! (verify/log w) :finalize "28: T21 cancels the observed computation's run")
      (gs/expect! (core/complete? w) "28: the world completes after the slice")
      (finish! 28 ws sc acc))))

(shutdown-agents)
(System/exit 0)
