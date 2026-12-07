(ns org.replikativ.spindel.tests.multi-world-stress-test
  "Multi-threaded multi-world stress (spec §5.0 H2, §8.1, C2): several
   threads fork, write, read, merge, transfer, release and observe across
   the worlds of two root families whose world and row IDs collide, and
   attempt cross-family operations. Each round checks:

   - no JVM-detected deadlock, every worker finishes;
   - no unexpected throw; a cross-family operation is refused with
     :lineage and changes nothing;
   - results: each thread is the only writer of the forks it made, so a
     read of such a fork returns the thread's last write (or the value the
     fork inherited), also after merges;
   - a callback runs only while its own world is processed; at the end of
     each round, for each pair of families, a callback of one writes a unique
     value into a mirror signal of the other: it arrives there, and the
     mirror's same-ID counterpart in the callback's own family is unchanged;
   - after the release every world completes, keeps no row (`:verify-rows?`
     registry) and every root's version index is empty.

   The families' signals start from distinct values, and their IDs collide
   (checked). One deadline bounds a round, teardown included: a deadlock or a
   stuck worker or teardown ends the round at once, before any census (which
   would wait for a held gate), with the stacks of the threads involved, and
   no further round runs.

   `run-rounds` is the recorded stress (`(run-rounds 2000 {})` from a REPL);
   the suite runs a bounded number of rounds."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.testing.verify :as verify])
  (:import [java.lang.management ManagementFactory]
           [java.util Random]))

(defn- daemon [f]
  (let [p (promise)
        t (Thread. ^Runnable (fn [] (deliver p (try (f) (catch Throwable e e)))))]
    (.setDaemon t true)
    (.start t)
    [t p]))

(defn- refusal [e]
  (when (instance? clojure.lang.ExceptionInfo e)
    (let [d (ex-data e)]
      (condp = (:type d) ::core/invalid (:reason d) ::core/released :released ::core/sealed :sealed nil))))

(defn- init [i] [:init i])
(defn- mirror-init [i] [:mirror i])

(defn- worker
  "One thread's random operations. `own` maps each world the thread made to
   {:family i :value v :owner o}: the thread is its only writer, and roots are
   never written, so :value is what a read must return. `fail!` records a
   failure."
  [seed {:keys [ops tally]} roots sigs mirrors all-own wrong fail!]
  (let [rnd (Random. seed)
        pick (fn [xs] (nth xs (.nextInt rnd (count xs))))
        nfam (count roots)
        read-of (fn [w i] (core/value (core/in-world w (sigs i)) 5000 ::timeout))
        guard (fn [what f] (try (f) (catch Throwable e (fail! [what (or (refusal e) e)]) ::failed)))
        tally! (fn [k] (when tally (swap! tally update k (fnil inc 0))))]
    (loop [k 0 own {} n 0]
      (if (= k ops)
        own
        (let [live (vec (keys own))
              w (when (seq live) (pick live))
              {:keys [family value]} (when w (own w))
              same (fn [i] (into [(roots i)] (filter #(= i (:family (own %)))) live))
              ;; the worlds an own world `w` owns, transitively (its release releases them)
              owned-by (fn owned-by [x] (let [kids (filter #(identical? x (:owner (own %))) live)]
                                          (into (set kids) (mapcat owned-by) kids)))
              op (.nextInt rnd 100)]
          (cond
            ;; fork a root or an own world, owned by a world of the family
            (or (nil? w) (< op 18))
            (let [i (if (and w (.nextBoolean rnd)) family (.nextInt rnd nfam))
                  parent (if (and w (= i family) (.nextBoolean rnd)) w (roots i))
                  owner (pick (same i))
                  inherited (if (identical? parent (roots i)) (init i) (:value (own parent)))
                  c (guard :fork #(core/fork! parent {:mergeable? true :owner owner}))]
              (if (= ::failed c)
                (recur (inc k) own n)
                (do (swap! all-own conj c)
                    (tally! :fork)
                    (recur (inc k) (assoc own c {:family i :value inherited :owner owner}) n))))

            ;; write, then read back (FIFO per world: the read follows the write)
            (< op 40)
            (let [v [seed n]]
              (guard :write #(core/write! (core/in-world w (sigs family)) v))
              (tally! :write)
              (let [r (read-of w family)]
                (when (not= v r) (fail! [:read-your-write v r])))
              (recur (inc k) (assoc-in own [w :value] v) (inc n)))

            ;; read: the last write, or the value inherited
            (< op 52)
            (let [r (read-of w family)]
              (when (not= value r) (fail! [:read value r]))
              (tally! :read)
              (recur (inc k) own n))

            ;; merge a mergeable child's write into an own world
            (< op 64)
            (let [v [seed n]
                  merged (guard :merge
                                #(let [c (core/fork! w {:mergeable? true})]
                                   (core/write! (core/in-world c (sigs family)) v)
                                   (core/seal! c)
                                   (core/merge! w c)))]
              (tally! [:merge merged])
              (cond
                (true? merged) (let [r (read-of w family)]
                                 (when (not= v r) (fail! [:merged v r]))
                                 (recur (inc k) (assoc-in own [w :value] v) (inc n)))
                (false? merged) (do (fail! [:merge-refused]) (recur (inc k) own (inc n)))
                :else (recur (inc k) own (inc n))))

            ;; transfer an own world to another world of its family
            (< op 76)
            (let [to (pick (same family))
                  moved (guard :transfer #(core/transfer! w to))]
              (tally! [:transfer moved])
              (recur (inc k) (if (true? moved) (assoc-in own [w :owner] to) own) n))

            ;; release an own world: the worlds it owns go with it
            (< op 82)
            (let [gone (conj (owned-by w) w)]
              (guard :release #(core/release-world! w))
              (tally! [:release (count gone)])
              (recur (inc k) (apply dissoc own gone) n))

            ;; observe an own world's signal; the callback writes another family's mirror
            ;; signal in an own world (a host operation from a callback: a nested entry)
            (< op 90)
            (let [targets (filterv #(not= family (:family (own %))) live)
                  target (when (seq targets) (pick targets))
                  j (when target (:family (own target)))]
              (guard :observe
                     #(core/observe! (core/in-world w (sigs family))
                                     (fn [v _]
                                       (when-not (identical? w (core/processing-world))
                                         (swap! wrong conj [:callback-world]))
                                       (tally! :callback)
                                       (when target
                                         (try (core/write! (core/in-world target (mirrors j)) v)
                                              (tally! :callback-write)
                                              (catch Throwable e
                                                (when-not (#{:released :sealed} (refusal e))
                                                  (fail! [:mirror (or (refusal e) e)]))))))))
              (recur (inc k) own n))

            ;; cross-family operations: refused with :lineage, nothing changes
            :else
            (let [j (mod (+ family 1 (.nextInt rnd (dec nfam))) nfam)
                  others (same j)
                  b (pick others)
                  outcome (fn [f] (try (f) :accepted (catch Throwable e (or (refusal e) e))))
                  results [(outcome #(core/merge! w b)) (outcome #(core/merge! b w))
                           (outcome #(core/transfer! w b)) (outcome #(core/transfer! b w))
                           (outcome #(core/in-world w (sigs j)))
                           (outcome #(core/fork! w {:owner b}))]]
              (when-not (every? #{:lineage} results) (fail! [:cross-family results]))
              (tally! :cross-family)
              ;; both operands unchanged
              (let [r (read-of w family)
                    expected-b (if (identical? b (roots j)) (init j) (:value (own b)))
                    rb (read-of b j)]
                (when (not= value r) (fail! [:after-cross-family value r]))
                (when (not= expected-b rb) (fail! [:after-cross-family-other expected-b rb])))
              (recur (inc k) own n))))))))

(defn- empty-index? [w] (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census w))))

(defn- collected-eventually?
  "A token ends at its fork's finish unless shared (a world was derived from
   the fork); a shared token ends when its holders are unreachable (§8.1)."
  [f]
  (loop [n 0] (cond (f) true (> n 100) false :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))

(defn- row-id [h] (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0) 0))

(defn- stacks [threads]
  (mapv (fn [^Thread t] {:thread (.getName t) :state (str (.getState t))
                         :stack (mapv str (take 25 (.getStackTrace t)))})
        threads))

(defn- within
  "Runs `f` on a daemon thread until `deadline` (nanoTime): its value, or
   {:abort what :stacks ..} when it is not done in time or throws."
  [what deadline f]
  (let [[t p] (daemon f)
        v (deref p (max 1 (quot (- deadline (System/nanoTime)) 1000000)) ::late)]
    (cond (= ::late v) {:abort what :stacks (stacks [t])}
          (instance? Throwable v) {:abort what :thrown (str v)}
          :else v)))

(defn- callback-crossing
  "For each pair of families i != j: a callback of a fork of i writes a unique
   value into j's mirror signal in a fork of j. It arrives there (waited for),
   and the same-ID mirror in i's fork, j's signal and i's other mirror keep
   their values. Returns the failures."
  [seed roots sigs mirrors deadline]
  (let [n (count roots)]
    (into []
          (for [i (range n) j (range n) :when (not= i j)
                :let [fi (core/fork! (roots i))
                      tj (core/fork! (roots j))
                      u [:crossing seed i j]
                      unobserve (core/observe! (core/in-world fi (sigs i))
                                               (fn [v _] (when (= u v) (core/write! (core/in-world tj (mirrors j)) v))))
                      _ (core/write! (core/in-world fi (sigs i)) u)
                      until (min deadline (+ (System/nanoTime) 10000000000))
                      arrived (loop []
                                (let [v (core/value (core/in-world tj (mirrors j)) 5000 ::timeout)]
                                  (cond (= u v) true
                                        (> (System/nanoTime) until) v
                                        :else (do (Thread/sleep 1) (recur)))))
                      foreign (core/value (core/in-world fi (mirrors i)) 5000 ::timeout)
                      other (core/value (core/in-world tj (sigs j)) 5000 ::timeout)]
                f (do (unobserve)
                      (core/release-world! fi)
                      (core/release-world! tj)
                      [(when-not (true? arrived) [:crossing-lost i j arrived])
                       (when (not= (mirror-init i) foreign) [:crossing-foreign-mirror i j foreign])
                       (when (not= (init j) other) [:crossing-other-signal i j other])])
                :when f]
            f))))

(defn- run-workers
  "Runs the workers until `deadline`; nil, or the failure that ends the round
   (a deadlock or a stuck worker), checked before any world is touched."
  [seed {:keys [threads] :as opts} roots sigs mirrors all-own wrong fail! deadline]
  (let [rnd (Random. seed)
        workers (vec (for [_ (range threads)]
                       (let [s (.nextLong rnd)]
                         (daemon #(do (worker s opts roots sigs mirrors all-own wrong fail!) :done)))))
        results (mapv (fn [[_ p]] (deref p (max 1 (quot (- deadline (System/nanoTime)) 1000000)) ::stuck)) workers)
        dl (.findDeadlockedThreads (ManagementFactory/getThreadMXBean))
        stuck (count (filter #{::stuck} results))]
    (if (or dl (pos? stuck))
      {:abort :workers :deadlock (some-> dl seq vec) :stuck stuck
       :stacks (stacks (map first workers))}
      (doseq [r results :when (instance? Throwable r)] (fail! [:thrown (str r)])))))

(defn- teardown
  "The crossing check, then the release of every world, forks first: what
   failed. Holds no world afterwards."
  [seed roots sigs mirrors all-own deadline]
  (let [crossing (callback-crossing seed roots sigs mirrors deadline)
        worlds (into (vec roots) @all-own)
        _ (run! core/release-world! (rseq worlds))
        incomplete (count (remove #(true? (core/await-complete % 10000 false)) worlds))
        rows (into {} (keep (fn [w] (let [n (verify/rows-left w)] (when (and n (pos? n)) [(core/world-id w) n])))) worlds)]
    (reset! all-own nil)
    (when (or (seq crossing) (pos? incomplete) (seq rows))
      {:crossing crossing :incomplete incomplete :rows-left rows})))

(defn round
  "One round with fresh roots; nil when every check passed, else a map of
   what failed (with :abort when the round could not finish in time)."
  [seed {:keys [families round-ms] :or {families 2 round-ms 120000} :as opts}]
  (let [opts (merge {:ops 60 :threads 4} opts)
        deadline (+ (System/nanoTime) (* round-ms 1000000))
        roots (vec (repeatedly families #(core/world {:verify-rows? true})))
        sigs (vec (map-indexed (fn [i r] (core/with-world r (core/signal (init i)))) roots))
        mirrors (vec (map-indexed (fn [i r] (core/with-world r (core/signal (mirror-init i)))) roots))
        all-own (atom [])
        wrong (atom [])
        failures (atom [])
        fail! (fn [x] (swap! failures conj x))
        aligned (when-not (and (apply = (map row-id sigs)) (apply = (map row-id mirrors)))
                  [:ids-not-aligned (mapv row-id sigs) (mapv row-id mirrors)])
        stalled (run-workers seed opts roots sigs mirrors all-own wrong fail! deadline)
        torn (when-not stalled (within :teardown deadline #(teardown seed roots sigs mirrors all-own deadline)))
        ;; the roots' version indexes empty once every fork's token ended
        indexes (when-not (or stalled (:abort torn))
                  (within :index deadline
                          (fn [] (mapv #(if (or (empty-index? %) (collected-eventually? (fn [] (empty-index? %))))
                                          :empty
                                          (:token-index (diag/census %)))
                                       roots))))]
    (cond
      stalled (assoc stalled :seed seed :failures (vec (take 5 @failures)))
      (:abort torn) (assoc torn :seed seed)
      (:abort indexes) (assoc indexes :seed seed)
      (or aligned (seq @failures) (seq @wrong) torn (not-every? #{:empty} indexes))
      (merge torn {:seed seed :aligned aligned :failures (vec (take 5 @failures)) :wrong (vec (take 5 @wrong))
                   :indexes indexes}))))

(defn run-rounds
  "`n` rounds from `seed`: {:rounds n :failed [..] :tally {operation count}}."
  ([n opts] (run-rounds n 20261206 opts))
  ([n seed opts]
   (let [tally (atom {})
         ;; a round that could not finish leaves threads or gates behind: no further round
         failed (reduce (fn [failed i]
                          (if-let [f (round (+ seed i) (assoc opts :tally tally))]
                            (cond-> (conj failed f) (:abort f) reduced)
                            failed))
                        [] (range n))]
     {:rounds n :failed failed :tally (into (sorted-map-by #(compare (str %1) (str %2))) @tally)})))

(deftest concurrent-multi-world-operations-across-two-families
  (let [{:keys [failed tally]} (run-rounds 12 {:threads 4 :ops 60})]
    (is (empty? failed) (str "failed rounds: " (take 2 failed)))
    (is (every? #(pos? (get tally % 0)) [:fork :write :read [:merge true] [:transfer true] :callback
                                         :callback-write :cross-family])
        (str "every operation ran: " tally))))
