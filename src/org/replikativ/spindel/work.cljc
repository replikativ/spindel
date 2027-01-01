(ns org.replikativ.spindel.work
  "Bounded, local admission to owned tasks. The controller belongs to one
   world. Its queue and counters live outside the engine's ingress queue."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as engine :refer [await external task task-with]])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [task task-with]])))

(deftype ^:no-doc Processor [world state task size-of])
#?(:clj (alter-meta! #'->Processor assoc :no-doc true))

(def ^:private empty-queue #?(:clj clojure.lang.PersistentQueue/EMPTY
                              :cljs cljs.core/PersistentQueue.EMPTY))
(def ^:private max-exact 9007199254740991)

(defn- natural? [n]
  (and (integer? n) (<= 0 n max-exact)))

(defn- now-ms []
  #?(:clj (quot (System/nanoTime) 1000000) :cljs (.now js/performance)))

(defn- require-owner! [^Processor p]
  (when-let [selected (engine/selected-world)]
    (when-not (identical? selected (.-world p))
      (throw (engine/invalid-ex :lineage "work processor belongs to another world")))))

(defn- world-closed? [w]
  (or (engine/released? w) (engine/sealed? w)))

(defn- admission [{:keys [phase waiting running max-outstanding max-bytes bytes policy]} weight]
  ;; Replacing a pending job credits its slot and bytes. A running job
  ;; keeps its charge until join, even after cancellation was requested.
  (let [pending (when (= policy :latest) (peek waiting))
        charged (- bytes (get pending :weight 0))]
    (cond
      (not= :open phase) :closed
      (and max-bytes (> weight max-bytes)) :too-large
      (and max-bytes (> weight (- max-bytes charged))) :full
      (and (nil? pending) (>= (+ (count waiting) (count running)) max-outstanding)) :full
      :else :accepted)))

(defn- dispatchable? [{:keys [phase waiting running concurrency current]}]
  (and (#{:open :draining} phase)
       (if (seq waiting)
         (or (some? current) (< (count running) concurrency))
         (and (= :draining phase) (empty? running)))))

(defn- disarm-ready [s]
  (let [s (if (and (:wake s) (dispatchable? s)) (dissoc s :wake) s)]
    (reduce-kv (fn [next token [weight _]]
                 (if (= :full (admission s weight)) next (update next :writers dissoc token)))
               s (:writers s))))

(defn- change!
  "Apply a pure state transition, claiming any newly ready waiters in the
   same CAS. Notify outside the CAS, once per claimed registration."
  [state f]
  (let [[old new] (swap-vals! state (fn [s] (let [next (f s)]
                                              (if (identical? next s) s (disarm-ready next)))))]
    (when-let [wake (:wake old)]
      (when-not (:wake new) (wake nil)))
    (when-not (identical? (:writers old) (:writers new))
      (doseq [[token [weight resolve]] (:writers old)
              :when (not (contains? (:writers new) token))]
        (let [status (admission new weight)]
          (resolve (if (= :accepted status) :ready status)))))
    old))

(defn- wait-dispatch! [state wake]
  (let [[old _] (swap-vals! state #(if (dispatchable? %) % (assoc % :wake wake)))]
    (if (dispatchable? old)
      (do (wake nil) nil)
      (fn []
        (let [[old _] (swap-vals! state #(if (identical? wake (:wake %)) (dissoc % :wake) %))]
          ;; If a state transition claimed it, its completion will acknowledge.
          (when (identical? wake (:wake old)) :joined))))))

(defn- discard-waiting [s]
  (-> s
      (update :bytes - (reduce (fn [total {:keys [weight]}] (+ total weight)) 0 (:waiting s)))
      (update :discarded + (count (:waiting s)))
      (assoc :waiting empty-queue)))

(defn- stop-admission [s]
  (if (#{:open :draining} (:phase s))
    (assoc (discard-waiting s) :phase :cancelling)
    s))

(defn- claim! [state]
  (let [old (change! state (fn [{:keys [waiting current] :as s}]
                             (cond
                               (not (dispatchable? s)) s
                               current (dissoc s :current)
                               (seq waiting) (let [{:keys [id weight]} (peek waiting)]
                                               (-> s (update :waiting pop)
                                                   (assoc-in [:running id] weight)))
                               :else (assoc s :phase :closed))))]
    (when (dispatchable? old)
      (if-let [current (:current old)]
        {:cancel current}
        (or (peek (:waiting old)) :done)))))

(defn- finished! [state id outcome]
  (change! state (fn [s]
                   (if-some [weight (get (:running s) id)]
                     (-> s (dissoc :current) (update :running dissoc id) (update :bytes - weight) (update outcome inc))
                     s))))

(defn- start-job! [state f {:keys [id value]}]
  (let [outcome (volatile! :cancelled)
        job (try
              (task
               (try
                 (let [result (f value)]
                   (when (engine/handle? result)
                     (when-not (engine/owned-task? result)
                       (throw (engine/invalid-ex :work "work function must return a value or its own task")))
                     (await result))
                   (vreset! outcome :completed))
                 (catch #?(:clj Throwable :cljs :default) e
                   (vreset! outcome (if (engine/cancelled? e) :cancelled :failed)))))
              (catch #?(:clj Throwable :cljs :default) e
                (finished! state id :failed)
                (throw e)))]
    (if job
      (do
        ;; Only the dispatcher reads :current. It can request cancellation
        ;; once, then waits for finished! before claiming the replacement.
        (when (= :latest (:policy @state)) (swap! state assoc :current job))
        (engine/on-joined job #(finished! state id @outcome)))
      (finished! state id :cancelled))))

(defn start!
  "Start a fork-local processor in the current world and scope. `f` takes
   one job and returns a plain value or a child task created by that job.
   Required `:max-outstanding` bounds queued and running jobs together.
   `:concurrency` (default 1) limits running jobs. For a weighted byte cap,
   give `:max-bytes` and a pure `:size-of` function returning a nonnegative
   integer. The default :policy is :fifo. With :latest, use concurrency
   one and at least two slots. An accepted offer replaces any waiting job
   and requests cancellation of the running one. The replacement starts
   only after the previous job joins."
  [opts f]
  (let [{:keys [concurrency max-outstanding max-bytes size-of policy] :or {concurrency 1 policy :fifo}}
        (engine/options :work #{:concurrency :max-outstanding :max-bytes :size-of :policy} opts)
        w (or (engine/current-world) (throw (engine/invalid-ex :work "work requires a world")))]
    (doseq [[k v] [[:concurrency concurrency] [:max-outstanding max-outstanding]
                   [:max-bytes (if (nil? max-bytes) 1 max-bytes)]]]
      (when-not (and (natural? v) (pos? v))
        (throw (engine/invalid-ex :work "work limits must be positive exact integers" {:key k :value v}))))
    (when-not (or (= :fifo policy)
                  (and (= :latest policy) (= 1 concurrency) (<= 2 max-outstanding)))
      (throw (engine/invalid-ex :work "expected :fifo or :latest with concurrency 1 and at least two slots")))
    (when-not (and (ifn? f) (if max-bytes (ifn? size-of) (nil? size-of)))
      (throw (engine/invalid-ex :work "work requires a function and byte limits require :size-of")))
    (let [state (atom {:phase :open :policy policy :waiting empty-queue :running {} :writers {}
                       :concurrency concurrency :max-outstanding max-outstanding :max-bytes max-bytes
                       :bytes 0 :accepted 0 :full 0 :completed 0 :failed 0 :cancelled 0 :discarded 0})
          dispatcher (task-with {:fork-local? true}
                                (try
                                  (loop []
                                    (let [job (claim! state)]
                                      (when-not (= :done job)
                                        (cond
                                          (:cancel job) (engine/cancel-task! (:cancel job))
                                          job (start-job! state f job)
                                          :else (external #(wait-dispatch! state %)))
                                        (recur))))
                                  (finally (change! state stop-admission))))]
      (engine/on-joined dispatcher #(change! state (fn [s] (assoc (discard-waiting s) :phase :closed))))
      (->Processor w state dispatcher size-of))))

(defn offer!
  "Try to admit a job without parking. Returns :accepted, :full, :closed,
   or :too-large. The caller still owns a refused job."
  [^Processor p value]
  (require-owner! p)
  (let [state (.-state p)]
    (if (or (world-closed? (.-world p)) (not= :open (:phase @state)))
      :closed
      (let [weight (if-let [size-of (.-size-of p)] (size-of value) 0)
            _ (when-not (natural? weight)
                (throw (engine/invalid-ex :work ":size-of must return a nonnegative exact integer")))
            at (now-ms)
            old (change! state (fn [s]
                                 (case (admission s weight)
                                   :accepted (let [id (:accepted s)]
                                               (-> (if (= :latest (:policy s)) (discard-waiting s) s)
                                                   (update :accepted inc) (update :bytes + weight)
                                                   (update :waiting conj {:id id :value value :weight weight :at at})))
                                   :full (update s :full inc)
                                   s)))]
        (admission old weight)))))

(defn writable-op
  "An await-op that returns :ready once a job of `weight` bytes can be
   offered, :closed when admission stops, or :too-large. Readiness is a
   notification. Producers still compete at offer!. Each producer should
   hold at most one pending capacity wait. The default weight is zero."
  ([p] (writable-op p 0))
  ([^Processor p weight]
   (when-not (natural? weight)
     (throw (engine/invalid-ex :work "capacity wait requires a nonnegative exact integer weight")))
   (fn [resolve _reject]
     (require-owner! p)
     (let [state (.-state p)
           w (.-world p)
           token #?(:clj (Object.) :cljs (js-obj))
           resolve (fn [status] (resolve (if (world-closed? w) :closed status)))]
       (if (world-closed? w)
         (resolve :closed)
         (let [[old _] (swap-vals! state #(if (= :full (admission % weight))
                                            (assoc-in % [:writers token] [weight resolve]) %))]
           (case (admission old weight)
             :full (engine/on-cancel!
                    (fn []
                      ;; Race change! for the registration. Only the winner
                      ;; acknowledges the started op, even on cancellation.
                      (let [[prior _] (swap-vals! state update :writers dissoc token)]
                        (when (contains? (:writers prior) token)
                          (resolve :closed)))))
             :accepted (resolve :ready)
             (resolve (admission old weight)))))))))

(defn snapshot
  "Current counts and limits, with :oldest-queued-ms nil for an empty queue."
  [^Processor p]
  (require-owner! p)
  (let [{:keys [waiting running] :as s} @(.-state p)]
    (assoc (select-keys s [:phase :policy :max-outstanding :max-bytes :concurrency :bytes
                           :accepted :full :completed :failed :cancelled :discarded])
           :queued (count waiting) :running (count running)
           :oldest-queued-ms (when-let [job (peek waiting)] (max 0 (- (now-ms) (:at job)))))))

(defn close!
  "Stop admission and drain accepted jobs. Returns nil."
  [^Processor p]
  (require-owner! p)
  (change! (.-state p) #(if (= :open (:phase %)) (assoc % :phase :draining) %))
  nil)

(defn cancel!
  "Stop admission, discard waiting jobs and cancel the controller and its
   child tasks. Running jobs keep their slots until they physically join."
  [^Processor p]
  (require-owner! p)
  (let [old (change! (.-state p) stop-admission)]
    (when (and (#{:open :draining} (:phase old)) (not (engine/released? (.-world p))))
      (try (engine/cancel-task! (.-task p))
           (catch #?(:clj Throwable :cljs :default) e
             (when-not (= :org.replikativ.spindel.core/released (:type (ex-data e))) (throw e))))))
  nil)

(defn completion
  "The controller task. Await its result for graceful drain. Use on-joined
   or await-joined when physical shutdown matters, including cancellation.
   The processor owns this handle."
  [^Processor p]
  (require-owner! p)
  (.-task p))
