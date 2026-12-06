;; Recorded comparison outcomes (§11.4) for the oracle. Value IDs are identities; where the engine
;; decides by comparing user values, its item ends with the outcome of that comparison (:equal or
;; :changed), which replay takes as evidence instead of comparing.
;;
;;   completion-unequal.edn       [1 2] then an unequal [1 3]: both completions :changed.
;;   completion-lazy.edn          a fresh (map inc [1 2 3]) per run: the rerun is :equal.
;;   completion-nested-lazy.edn   a fresh [(map inc [1 2 3])] per run: the rerun is :equal.
;;   completion-sorted.edn        {"a" 1} then {"A" 1}, sorted maps under a case-insensitive
;;                                comparator, which compare =: the rerun is :equal.
;;   completion-nan.edn           two separately boxed NaNs: never =, the rerun is :changed.
;;   completion-lazy-i15.edn      completion-lazy with the I15 delivery witnesses.
;;   completion-nested-i15.edn    completion-nested-lazy with the I15 delivery witnesses.
;;   creation-captures.edn        a computation re-creating a child computation and a task with a
;;                                fresh but equal String capture (:equal adoption, :equal
;;                                re-spawn), and with a different one (:changed adoption).
;;   completion-closed.edn        a fresh (impl/closed-ex) per run, with the I15 delivery witnesses:
;;                                distinct objects on the control channel (ctl 2, value 2), both
;;                                completions :changed (the model takes the recorded decision).
;;   completion-cancelled.edn     the same with (impl/cancelled-ex :test) (ctl 1, value 1).
;;   completion-throwing-lazy.edn   a fresh lazy seq whose realization throws: the rerun's cutoff
;;                                throws, a failed cutoff publishes as :changed.
;;   completion-throwing-equals.edn an object whose equals throws: the same.
;;   completion-replaced-cache.edn  fault injection: an :equal rerun whose cache the engine
;;                                replaced by the equal raw result before its log entry (replay
;;                                diverges at that completion, I15 reports it).
;;   observe-task-done.edn        T8 on a completed task: delivered at registration.
;;   observe-deferred-open.edn    T8 on an open deferred: not delivered at registration; its
;;                                delivery is the first.
;;   observe-deferred-delivered.edn  T8 on a delivered deferred: delivered at registration.
;;   observe-task-completes.edn      T8 on a running task: delivered at T12.
;;   observe-task-cancels.edn        T8 on a running task: delivered at T14.
;;   observe-deferred-closes.edn     T8 on an undelivered deferred: delivered at T16.
;;
;; Regenerate from the repository root with the :test classpath:
;;   (load-file "formal/test/spindel/oracle/gen/samples-completion.clj")
(ns samples-completion
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")

(defn- spit-log [path w]
  (let [l (verify/log w)]
    (spit (str dir path) (with-out-str (clojure.pprint/pprint l)))
    [path (count l)]))

(defn- record [path mk-old mk-new & [hook]]
  (let [w (core/world {:verify? true :hook (or hook (verify/projecting-hook))})]
    (core/with-world w
      (let [s (core/signal 0)
            c (spin (if (zero? (iv/get-new (track s))) (mk-old) (mk-new)))]
        (core/observe! c (fn [_ _]))
        (core/write! s 1)
        (spit-log path w)))))

(defn- folded [] (sorted-map-by #(compare (.toLowerCase ^String %1) (.toLowerCase ^String %2))))

(record "completion-unequal.edn" (constantly [1 2]) (constantly [1 3]))
(record "completion-lazy.edn" #(map inc [1 2 3]) #(map inc [1 2 3]))
(record "completion-nested-lazy.edn" #(vector (map inc [1 2 3])) #(vector (map inc [1 2 3])))
(record "completion-sorted.edn" #(assoc (folded) "a" 1) #(assoc (folded) "A" 1))
(let [a (Double. Double/NaN) b (Double. Double/NaN)]
  (record "completion-nan.edn" (constantly a) (constantly b)))
(record "completion-lazy-i15.edn" #(map inc [1 2 3]) #(map inc [1 2 3]) (verify/delivery-coherence-hook nil))
(record "completion-nested-i15.edn" #(vector (map inc [1 2 3])) #(vector (map inc [1 2 3]))
        (verify/delivery-coherence-hook nil))

(let [w (core/world {:verify? true :hook (verify/projecting-hook)})]
  (core/with-world w
    (let [s (core/signal 0)
          c (spin (let [x (iv/get-new (track s))
                        ;; a fresh String per run: equal captures (§1.6), distinct identities
                        k (str "capture-" (min x 1))]
                    [(await (spin k)) (await (task k))]))]
      (core/observe! c (fn [_ _]))
      (core/write! s 1)   ; a different capture: :changed
      (core/write! s 2)   ; an equal, fresh capture: :equal, and the task re-spawned
      (spit-log "creation-captures.edn" w))))

(record "completion-closed.edn" #(impl/closed-ex) #(impl/closed-ex) (verify/delivery-coherence-hook nil))
(record "completion-cancelled.edn" #(impl/cancelled-ex :test) #(impl/cancelled-ex :test)
        (verify/delivery-coherence-hook nil))
(record "completion-throwing-lazy.edn" #(map (fn [_] (throw (ex-info "realize" {}))) [1])
        #(map (fn [_] (throw (ex-info "realize" {}))) [1]))
(record "completion-throwing-equals.edn" #(proxy [Object] [] (equals [_] (throw (ex-info "equals" {}))))
        #(proxy [Object] [] (equals [_] (throw (ex-info "equals" {})))))

;; fault injection: before the :equal rerun's log entry, the computation's cache is replaced by
;; the raw result, a distinct String equal to the cached one
(let [w (core/world {:verify? true :hook (verify/delivery-coherence-hook nil)})
      raw (atom nil)
      log! impl/log-commit!
      override (fn [w item]
                 (when (and (= :complete (first item)) (= :equal (peek item)))
                   (let [^objects run (#'impl/processing-run*)
                         ^objects comp (aget run rw/R-OF)]
                     (aset comp rw/C-RESULT @raw)))
                 (log! w item))]
  (core/with-world w
    (let [s (core/signal 0)
          c (spin (track s) (let [x (String. "same")] (reset! raw x) x))]
      (core/observe! c (fn [_ _]))
      (core/value c 2000 :timeout)
      (with-redefs [impl/log-commit! override] (core/write! s 1))
      (core/value c 2000 :timeout)
      (spit-log "completion-replaced-cache.edn" w))))

(defn- observe-log [path setup]
  (let [w (core/world {:verify? true :hook (verify/projecting-hook)})]
    (core/with-world w
      (setup)
      (spit-log path w))))

(observe-log "observe-task-done.edn"
             #(let [k (task :done)]
                (core/value k 2000 :timeout)
                (core/observe! k (fn [_ _]))))
(observe-log "observe-deferred-open.edn"
             #(let [d (core/deferred)]
                (core/observe! d (fn [_ _]))
                (core/deliver! d 7)))
(observe-log "observe-deferred-delivered.edn"
             #(let [d (core/deferred)]
                (core/deliver! d 7)
                (core/observe! d (fn [_ _]))))

;; T8 live registrations whose first delivery is terminal. Store one commit per
;; line so the traces remain short without dropping any projection fields.
(defn- terminal-observe-log [path exercise]
  (let [w (core/world {:verify? true :hook (verify/projecting-hook)})]
    (core/with-world w
      (exercise)
      (spit (str dir path) (str "[\n" (apply str (map #(str (pr-str %) "\n") (verify/log w))) "]\n")))))

(defn- observe-running-task [cancel?]
  (let [gate (core/deferred)
        t (task (await gate))
        receipt (promise)]
    (core/observe! t #(deliver receipt [%1 %2]))
    (assert (not (realized? receipt)))
    (if cancel? (core/cancel-task! t) (core/deliver! gate :done))
    (let [[v err?] (deref receipt 2000 [::timeout false])]
      (assert (if cancel? (and err? (core/cancelled? v)) (= [:done false] [v err?]))))))

(terminal-observe-log "observe-task-completes.edn" #(observe-running-task false))
(terminal-observe-log "observe-task-cancels.edn" #(observe-running-task true))
(terminal-observe-log
 "observe-deferred-closes.edn"
 (fn []
   (let [ready (promise)
         gate (core/deferred)
         _ (task (core/with-scope
                   (let [d (core/deferred)]
                     (deliver ready d)
                     (await gate))))
         d (deref ready 2000 ::timeout)
         receipt (promise)]
     (assert (not= ::timeout d))
     (core/observe! d #(deliver receipt [%1 %2]))
     (assert (not (realized? receipt)))
     (core/deliver! gate :done)
     (let [[v err?] (deref receipt 2000 [::timeout false])]
       (assert (and err? (= ::core/closed (:type (ex-data v)))))))))
