;; Z#77 fork-local tasks: oracle log samples 51-60 (`.internal/fork-local-design.md` §7, the scenario table), from
;; the engine branch feat/v2-fork-local (869bf29 and later: `task-with`, `[:retire-local]`, the trailing `true` of a
;; fork-local `[:spawn ..]` / `[:spawn-top ..]`).
;;
;; 51  root, fork-host: a local task is parked on a deferred and an unmarked task awaits it; the child is entered by a
;;     write. `[:retire-local]` is the child's first item; the waiter fills with err ::forked (`:fork-local? true`).
;; 52  root, fork-host: a local clock parked on a timer; after the first entry no timer of it is dormant, runs drop.
;; 53  root, fork-host: a local run mid-offload and an unmarked one mid-offload: `[:retire-local]`, then the unmarked
;;     dormant offload fires ::forked; the local one does not.
;; 54  root, fork-host: an untouched child is released: `[:retire-local]` precedes `[:release-world]`; no cleanup
;;     entry; complete (QD).
;; 55  root, fork: the `(fork)` effect of an unmarked run with a local sibling: the child's first turn retires the
;;     sibling, then the forker resumes `[:child nil]`. A `(fork)` in a local run is refused (no item).
;; 56  root, fork-host: an unmarked loop stays live and resumes in the child; a local loop is retired.
;; 57  root, instance: an instance of an unmarked publication with a local sibling is retired at its first entry,
;;     before the activation. `instantiate` of a local run's publication is refused (throws, no item).
;; 58  root, fork-host: detach of an unmarked task into a local scope is refused (`[:detach k s]` accepted false); a
;;     local task detached to root keeps its mark and is retired in the child.
;; 59  root, fork-host: a local scope owns a source (a mailbox with an unmarked taker) and a computation: in the child
;;     the source is closed and its taker woken (::closed); the computation's owner is ⊥ and it is still demanded.
;; 60  root, fork-host: `cancel-task!` of an inherited local task in a never-entered child (probe P1): `[:retire-local]`
;;     first, then the cancel is a no-op on the done task.
;;
;; Sidecar (every sample, `log-sample-N-observations.edn`): as samples-refusals.clj, plus per task `:local`
;; (K-LOCAL, the fork-local mark).
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test" "formal/test"]}' -M \
;;     -i formal/test/spindel/oracle/gen/samples-fork-local.clj
;; First generated from e758834 (feat/v2-fork-local); regenerated against engine-v2 c6cf776d (2026-12-02, the
;; projections carry roots 5 and 6 and close failures).
;; Generated logs are registered in oracle_test.clj (`fork-local-specs`).
(ns samples-fork-local
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task task-with spin await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l & [compact?]]
  (spit path (verify/recording-edn l compact?))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- f [^objects row i] (aget row (int i)))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- queued [w] (count (seq (f w rw/W-INGRESS))))
(defn- try-val [h] (try (core/value h 2000 :timeout) (catch Throwable e [:err (ex-message e)])))
(defn- refused [w] (mapv :item (remove :accepted (verify/log w))))

(defn- under-gate
  "`(g)` while holding `w`'s gate, without running a turn; queued work is
   handed off afterwards (H2)."
  [w g]
  (let [lk (f w rw/W-LOCK)]
    (hs/lock! lk)
    (try (g) (finally (hs/unlock! lk) (#'impl/handoff! w)))))

(defn- validity [v] (verify/validity-projection v))

(defn- obs
  "The world's observations. `seen` (an atom {world-id {id row}}) keeps every task and scope row
   met so far; `owners` (an atom {world-id owner-id}) the last owner read."
  [^objects w seen owners]
  (under-gate
   w
   (fn []
     (let [live (into {} (f w rw/W-REG))
           wid (f w rw/ID)
           _ (swap! seen update wid merge
                    (into {} (filter (fn [[_ row]] (#{rw/T-TASK rw/T-SCOPE} (f row rw/TYPE)))) live))
           ;; a finished world has relinquished its lineage (SF2): it views the rows it holds and
           ;; its own; a seen inherited row it no longer holds reads as removed (`removed-rows`)
           finished? (f w rw/W-FINISHED)
           own? (fn [row] (= wid (rw/epoch-world (rw/stamp row))))
           rows (into {} (keep (fn [[id row]] (when (or (not finished?) (contains? live id) (own? row))
                                                [id (#'impl/peek-row w row)])))
                      (get @seen wid))
           present? (fn [row] (contains? live (f row rw/ID)))
           _ (when-let [o (#'impl/owner-world w)] (swap! owners assoc wid (f o rw/ID)))]
       {:complete? (core/complete? w)
        :released? (boolean (f w rw/W-RELEASED))
        :runs (long (or (f w rw/W-RUNS) 0))
        :kids (when-let [k (f w rw/W-KIDS)] (hs/kids-count k))
        :token (when-let [^java.util.concurrent.atomic.AtomicReference c (f w rw/W-KID-TOKEN)]
                 (let [v (.get c)] (cond (nil? v) :none (= :done v) :done :else :installed)))
        :tasks (into (sorted-map)
                     (for [[id row] rows :when (= rw/T-TASK (f row rw/TYPE))]
                       [id {:done? (boolean (f row rw/K-DONE))
                            :retired? (nil? (f row rw/K-RUN))
                            :materialized? (some? (f row rw/K-SROW))
                            :srow-present? (boolean (when-let [s (f row rw/K-SROW)] (present? s)))
                            :complete? (boolean (f row rw/K-COMPLETE))
                            :local (boolean (f row rw/K-LOCAL))}]))
        :scopes (into (sorted-map)
                      (for [[id row] rows :when (= rw/T-SCOPE (f row rw/TYPE))]
                        [id {:open? (boolean (f row rw/S-OPEN))
                             :present? (present? row)
                             :complete? (boolean (f row rw/S-COMPLETE))}]))
        :pending-joins (count (filter (comp hs/flag? first) (mapcat val (f w rw/W-JOIN-SUBS))))
        :owned (into (sorted-map) (map (fn [[sid [_ n]]] [sid n])) (f w rw/W-OWNED-N))
        :normalize (into (sorted-set) (keys (f w rw/W-NORMALIZE)))
        :owned-by (get @owners wid)
        :holders (into (sorted-map)
                       (keep (fn [[sid ^objects e]]
                               (let [n (count (remove #'impl/holder-dead? (aget e 0)))]
                                 (when (pos? n) [sid n]))))
                       (some-> (f w rw/W-OWNED) hs/mentries))
        :comps (into (sorted-map)
                     (for [[id row0] live :when (= rw/T-COMP (f row0 rw/TYPE))
                           :let [row (#'impl/peek-row w row0)]]
                       [id {:epoch (f row rw/C-EPOCH) :done-epoch (f row rw/C-DONE-EPOCH)
                            :idle? (boolean (f row rw/C-IDLE)) :validity (validity (f row rw/C-VALIDITY))}]))}))))

(defn- sidecar [] {:sc (atom []) :seen (atom {}) :owners (atom {})})

(defn- removed-rows
  "Observation `o` of world `n` with the task and scope rows seen at the previous checkpoint and no
   longer held read as removed. Only a finished world drops a seen row from its view: it has
   relinquished its lineage (SF2, spec §8.1 F5), so an inherited row no longer resolves, and the
   ledger reads a row the world does not hold as removed (a task done, retired and complete; a scope
   gone and complete)."
  [sc n o]
  (let [p (get (:obs (peek sc)) n)
        gone (fn [m k f] (reduce (fn [m [id e]] (if (contains? m id) m (assoc m id (f e)))) m (get p k)))]
    (cond-> o
      p (update :tasks gone :tasks #(assoc % :done? true :retired? true :srow-present? false :complete? true))
      p (update :scopes gone :scopes (fn [_] {:open? false :present? false :complete? true})))))

(defn checkpoint! [{:keys [sc seen owners]} worlds step]
  (Thread/sleep 60)
  (swap! sc conj {:step step
                  :log-length (into (sorted-map) (map (fn [[n w]] [n (count (verify/log w))])) worlds)
                  :obs (into (sorted-map) (map (fn [[n w]] [n (removed-rows @sc n (obs w seen owners))])) worlds)}))

(defn finish! [n worlds {:keys [sc]} acc & [compact?]]
  (doseq [[nm w] worlds]
    (prn (dump! (str dir "log-sample-" n "-" (name nm) ".edn") (verify/log w) compact?))
    (prn :sample n nm :refused (refused w)))
  (spit (str dir "log-sample-" n "-observations.edn") (with-out-str (clojure.pprint/pprint @sc)))
  (prn :sample n :divergences @acc))

(defn- settle [] (Thread/sleep 80))
(defn- items [w] (mapv :item (verify/log w)))
(defn- retired-first! [n w] (gs/expect! (= [:retire-local] (first (items w))) (str n ": [:retire-local] is the derived world's first item")))
(defn- in [w g] (core/with-world w (g)))

;; 51
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [d (in w #(core/deferred))
        s (in w #(core/signal 0))
        lt (in w #(task-with {:fork-local? true} (await d)))
        _ (in w #(task (try (await lt) (catch Throwable e (ex-data e)))))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/write! (core/in-world c s) 1)
    (settle)
    (checkpoint! sc ws :entered)
    (core/release-world! c) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 51 c)
    (gs/expect-item! (verify/log w) #(and (= :spawn-top (first %)) (true? (peek %))) "51: a fork-local task is spawned")
    (gs/expect-item! (verify/log c) :complete "51: the waiter completes in the child")
    (gs/expect-agrees! acc "51")
    (finish! 51 ws sc acc)))

;; 52
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [s (in w #(core/signal 0))
        _ (in w #(task-with {:fork-local? true} (loop [] (core/sleep 30) (recur))))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/write! (core/in-world c s) 1)
    (settle)
    (checkpoint! sc ws :entered)
    (core/release-world! c) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 52 c)
    (gs/expect-item! (verify/log w) #(= [:arm (second %) :timer] (take 3 %)) "52: the local clock arms timers in the root")
    (gs/expect-no-item! (verify/log c) #(#{:arm :resource-fire} (first %)) "52: no timer of the local clock in the child")
    (gs/expect-agrees! acc "52")
    (finish! 52 ws sc acc)))

;; 53
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [s (in w #(core/signal 0))
        _ (in w #(task-with {:fork-local? true} (core/offload (fn [] (Thread/sleep 200) :local))))
        _ (in w #(task (try (core/offload (fn [] (Thread/sleep 200) :plain)) (catch Throwable e (ex-data e)))))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/write! (core/in-world c s) 1)
    (Thread/sleep 300)
    (checkpoint! sc ws :entered)
    (core/release-world! c) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 53 c)
    (gs/expect! (= [2] (map #(nth (:item %) 2) (gs/entries (verify/log c) :resource-fire true)))
                "53: only the unmarked offload fires in the child, with an error (::forked)")
    (gs/expect-agrees! acc "53")
    (finish! 53 ws sc acc)))

;; 54
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [d (in w #(core/deferred))
        _ (in w #(task-with {:fork-local? true} (try (await d) (finally :cleanup))))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/release-world! c)
    (core/await-complete c 2000 :timeout)
    (checkpoint! sc ws :child-released)
    (core/deliver! d 1)
    (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (gs/expect! (= [[:retire-local] [:release-world]] (items c)) "54: [:retire-local], then [:release-world], no cleanup entry")
    (gs/expect! (core/complete? c) "54: the released child completes")
    (gs/expect-agrees! acc "54")
    (finish! 54 ws sc acc)))

;; 55
(let [acc (atom []) sc (sidecar) w (vworld acc) kid (promise) refused (promise)]
  (let [d (in w #(core/deferred))
        _ (in w #(task-with {:fork-local? true}
                            (try (core/fork) (catch Throwable e (deliver refused (ex-data e))))
                            (await d)))
        _ (settle)
        _ (in w #(task (let [[side c] (core/fork)]
                         (if (= :parent side) (do (deliver kid c) (await d)) :child-side))))
        c (deref kid 2000 nil)
        _ (settle)
        ws {:root w :child c}]
    (prn :55-refused (deref refused 2000 :none))
    (gs/expect! (map? (deref refused 2000 :none)) "55: a (fork) in a local run is refused")
    (checkpoint! sc ws :forked)
    (core/release-world! c)
    (core/deliver! d 1)
    (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 55 c)
    (gs/expect! (= 1 (count (gs/entries (verify/log w) :fork true))) "55: one fork effect, the unmarked run's")
    (gs/expect-item! (verify/log c) :complete "55: the forker resumes and completes in the child")
    (gs/expect-agrees! acc "55")
    (finish! 55 ws sc acc)))

;; 56
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [s (in w #(core/signal 0))
        d (in w #(core/deferred))
        _ (in w #(task (await d) :plain-done))
        _ (in w #(task-with {:fork-local? true} (await d) :local-done))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/deliver! (core/in-world c d) 1)
    (settle)
    (checkpoint! sc ws :entered)
    (core/release-world! c) (core/deliver! d 2) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 56 c)
    (gs/expect! (= 1 (count (gs/entries (verify/log c) :complete true))) "56: only the unmarked loop resumes in the child")
    (gs/expect-agrees! acc "56")
    (finish! 56 ws sc acc)))

;; 57
(let [acc (atom []) sc (sidecar) w (vworld acc) pubs (atom [])]
  (core/install-handlers! w {:sp (fn [pub] (swap! pubs conj pub))})
  (let [d (in w #(core/deferred))
        _ (in w #(task-with {:fork-local? true} (try (await d) (finally :sibling-finally))))
        _ (settle)
        h (in w #(task (inc (core/savepoint :sp 1))))
        _ (settle)
        pub (first @pubs)
        inst (core/instantiate pub)
        ws {:root w :instance inst}]
    (checkpoint! sc ws :instantiated)
    (core/activate! inst 10)
    (let [v (core/value (core/in-world inst h) 1000 :timeout)]
      (prn :57-instance-value v)
      (gs/expect! (= 11 v) "57: the instance resumes with the activation's value"))
    (settle)
    (checkpoint! sc ws :activated)
    ;; a fork-local run's publication: instantiate is refused (a throw, no item)
    (let [lh (in w #(task-with {:fork-local? true} (inc (core/savepoint :sp 2))))
          _ (settle)
          lpub (second @pubs)]
      (let [r (try (core/instantiate lpub) :accepted (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (prn :57-local-instantiate r)
        (gs/expect! (map? r) "57: instantiate of a local run's publication is refused"))
      (core/resume! lpub 41)
      (let [v (core/value lh 1000 :timeout)]
        (prn :57-local-in-place v)
        (gs/expect! (= 42 v) "57: the local publication resumes in place")))
    (core/release-world! inst)
    (core/await-complete inst 2000 :timeout)
    (core/resume! pub 1)
    (core/deliver! d 1)
    (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 57 inst)
    (let [is (items inst)
          at (fn [t] (first (keep-indexed (fn [i x] (when (= t (first x)) i)) is)))]
      (gs/expect! (and (at :resource-fire) (< (at :retire-local) (at :resource-fire))) "57: the sibling is retired before the activation"))
    (gs/expect-agrees! acc "57")
    (finish! 57 ws sc acc)))

;; 58
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [d (in w #(core/deferred))
        s (in w #(core/signal 0))
        scope (promise) inner (promise) linner (promise)
        _ (in w #(task-with {:fork-local? true}
                            (let [x (impl/open-scope!)] (deliver scope x) (await d) (impl/close-scope-fx! x))))
        _ (in w #(task (deliver inner (task (await d))) (await d)))
        _ (in w #(task-with {:fork-local? true} (deliver linner (task (await d))) (await d)))
        k (deref inner 1000 nil)
        lk (deref linner 1000 nil)
        _ (settle)
        _ (impl/detach-to! k (deref scope 1000 nil))
        _ (impl/detach-to! lk (impl/root-scope w))
        _ (settle)
        _ (prn :58-marks (core/fork-local? k) (core/fork-local? lk))
        _ (gs/expect! (and (not (core/fork-local? k)) (core/fork-local? lk)) "58: the detached tasks keep their marks")
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/write! (core/in-world c s) 1)
    (settle)
    (checkpoint! sc ws :entered)
    (core/release-world! c) (core/deliver! d 1) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 58 c)
    (gs/expect-item! (verify/log w) :detach "58: detach of an unmarked task into a local scope is refused" false)
    (gs/expect-item! (verify/log w) :detach "58: a local task is detached to root")
    (gs/expect-agrees! acc "58")
    (finish! 58 ws sc acc)))

;; 59
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [d (in w #(core/deferred))
        s (in w #(core/signal 0))
        mb (promise) cp (promise)
        _ (in w #(task-with {:fork-local? true} (deliver mb (core/mailbox)) (deliver cp (spin 7)) (await d)))
        m (deref mb 1000 nil)
        cmp (deref cp 1000 nil)
        taker (in w #(task (try (core/take! m) (catch Throwable e (ex-data e)))))
        _ (core/observe! cmp (fn [_ _]))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/write! (core/in-world c s) 1)
    (settle)
    (let [v (core/value (core/in-world c taker) 1000 :timeout)]
      (prn :59-child-taker v)
      (gs/expect! (map? v) "59: the child's taker is woken with an error (the source closed)"))
    (checkpoint! sc ws :entered)
    (core/release-world! c)
    (core/post! m :x)
    (core/deliver! d 1)
    (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 59 c)
    (gs/expect-agrees! acc "59")
    (finish! 59 ws sc acc)))

;; 60
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (let [d (in w #(core/deferred))
        lh (in w #(task-with {:fork-local? true} (try (await d) (finally :loop-finally))))
        _ (in w #(task (try (await lh) (catch Throwable e (ex-data e)))))
        _ (settle)
        c (core/fork! w)
        ws {:root w :child c}]
    (checkpoint! sc ws :forked)
    (core/cancel-task! (core/in-world c lh))
    (settle)
    (checkpoint! sc ws :cancelled)
    (core/release-world! c) (core/deliver! d 1) (core/release-world! w)
    (settle)
    (checkpoint! sc ws :released)
    (retired-first! 60 c)
    (gs/expect-item! (verify/log c) :cancel "60: the cancel of the retired local task is a no-op (refused)" false)
    (gs/expect-agrees! acc "60")
    (finish! 60 ws sc acc)))
