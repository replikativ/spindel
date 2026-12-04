(ns spindel.oracle.fork-write
  "Bounded host ingress conformance for one source, fork and first child read."
  (:require [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.host :as host]
            [spindel.layer2.mvcc :as mvcc])
  (:import [java.util.concurrent Callable FutureTask TimeUnit]))

(def ^:private timeout-ms 5000)
(def ^:private initial-value 10)
(def ^:private written-value 20)

(defn- model-observation [schedule]
  (let [read-row (fn [state world]
                   (mvcc/mv-res (:h state) (:home state) world ((:fam state) world) 1))
        [state observed]
        (reduce (fn [[state observed] operation]
                  (case operation
                    :write [(mvcc/mv-write state 0 1 written-value) observed]
                    :fork [(mvcc/mv-fork state 0 1 100 false) observed]
                    :read [state {:first-child-read (read-row state 1)
                                  :parent-before-read (read-row state 0)}]))
                [(mvcc/mv-create mvcc/mv-init 0 1 initial-value) nil]
                schedule)]
    (assoc observed :final-parent-read (read-row state 0))))

(defn- async-call [f]
  (let [job (FutureTask. ^Callable f)]
    (doto (Thread. job) (.setDaemon true) (.start))
    job))

(defn- join! [^FutureTask job]
  (.get job timeout-ms TimeUnit/MILLISECONDS))

(defn- await! [p phase]
  (when (= ::timeout (deref p timeout-ms ::timeout))
    (throw (ex-info "Timed out arranging contended host ingress" {:phase phase}))))

(defn- queued-prefix! [parent source prefix]
  ;; Keep the gate held until the selected prefix has entered ingress. The
  ;; queue tap observes the blocking fork call's enqueue without replacing it.
  (let [entered (promise)
        resume (promise)
        enqueued (promise)
        fork-caller (atom nil)
        fork-job (volatile! nil)
        add! host/mpsc-add!
        blocker (async-call #(core/host-call! parent
                                              (fn []
                                                (deliver entered true)
                                                (await! resume :resume-gate))))]
    (try
      (await! entered :enter-gate)
      (with-redefs [host/mpsc-add! (fn [queue item]
                                     (add! queue item)
                                     (when (identical? @fork-caller (Thread/currentThread))
                                       (deliver enqueued true))
                                     nil)]
        (doseq [operation prefix]
          (case operation
            :write (core/write! source written-value)
            :fork (do
                    (vreset! fork-job (async-call #(do (reset! fork-caller (Thread/currentThread))
                                                       (core/fork! parent))))
                    (await! enqueued :enqueue-fork)))))
      (finally (deliver resume true)))
    (join! blocker)
    (join! @fork-job)))

(defn- runtime-observation [schedule queued?]
  (let [parent (core/world)]
    (try
      (let [source (core/signal parent initial-value)
            [prefix [_ & suffix]] (split-with #(not= :read %) schedule)
            child (if queued?
                    (queued-prefix! parent source prefix)
                    (reduce (fn [child operation]
                              (case operation
                                :write (do (core/write! source written-value) child)
                                :fork (core/fork! parent)))
                            nil prefix))]
        ;; A host write can return at enqueue. Observe the parent to make
        ;; the before-read cases wait for its commit, with no read of the child.
        (let [parent-before (core/value source timeout-ms ::timeout)
              first-read (core/value (core/in-world child source) timeout-ms ::timeout)]
          (when (seq suffix)
            (core/write! source written-value))
          {:first-child-read first-read
           :parent-before-read parent-before
           :final-parent-read (core/value source timeout-ms ::timeout)}))
      (finally
        (core/release-world! parent)
        (core/await-complete parent timeout-ms ::timeout)))))

(defn check
  "Explore all three orders preserving fork < read. Run each through the
   ordinary inline path and with its pre-read prefix queued behind a held gate."
  []
  (let [fork-then-read [:fork :read]
        schedules (for [i (range 3)]
                    (into (conj (subvec fork-then-read 0 i) :write)
                          (subvec fork-then-read i)))
        cases (for [schedule schedules queued? [false true]] [schedule queued?])]
    (or (some (fn [[schedule queued?]]
                (let [expected (model-observation schedule)
                      actual (runtime-observation schedule queued?)]
                  (when (not= expected actual)
                    {:status :divergence :case :fork-write :schedule schedule
                     :queued? queued? :expected expected :actual actual})))
              cases)
        {:status :pass :case :fork-write :schedules (count cases)})))
