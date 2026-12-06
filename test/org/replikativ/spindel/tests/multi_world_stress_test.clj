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
   - a callback runs only while its own world is processed;
   - after the release every world completes, keeps no row (`:verify-rows?`
     registry) and every root's version index is empty.

   `run-rounds` is the recorded stress (`(run-rounds 2000 {})` from a REPL);
   the suite runs a bounded number of rounds."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.diagnostics :as diag])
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
      (or (:spindel/invalid d) (when (:spindel/released d) :released) (when (:spindel/sealed d) :sealed)))))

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
                  inherited (if (identical? parent (roots i)) 0 (:value (own parent)))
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
              (let [r (read-of w family)]
                (when (not= value r) (fail! [:after-cross-family value r])))
              (recur (inc k) own n))))))))

(defn- empty-index? [w] (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census w))))

(defn- collected-eventually?
  "A token ends at its fork's finish unless shared (a world was derived from
   the fork); a shared token ends when its holders are unreachable (§8.1)."
  [f]
  (loop [n 0] (cond (f) true (> n 100) false :else (do (System/gc) (Thread/sleep 10) (recur (inc n))))))

(defn- run-workers
  "Runs the workers, then releases every world, forks first. Returns what
   failed, holding no world: the forks' tokens can then be collected."
  [seed {:keys [threads] :as opts} roots sigs mirrors]
  (let [all-own (atom [])
        wrong (atom [])
        failures (atom [])
        fail! (fn [x] (swap! failures conj x))
        rnd (Random. seed)
        workers (vec (for [_ (range threads)]
                       (let [s (.nextLong rnd)]
                         (daemon #(do (worker s opts roots sigs mirrors all-own wrong fail!) :done)))))
        results (mapv (fn [[_ p]] (deref p 60000 ::stuck)) workers)
        dl (.findDeadlockedThreads (ManagementFactory/getThreadMXBean))
        stuck (count (filter #{::stuck} results))
        thrown (filterv #(instance? Throwable %) results)]
    (if (or dl (pos? stuck))
      {:deadlock (some-> dl seq vec) :stuck stuck}
      (let [worlds (into (vec roots) @all-own)
            left (mapv (fn [w] [w (core/release-world! w)]) (rseq worlds))
            incomplete (count (remove #(true? (core/await-complete % 10000 false)) worlds))
            rows (into {} (keep (fn [[w f]] (let [n (f)] (when (and n (pos? n)) [(core/world-id w) n])))) left)]
        (reset! all-own nil)
        (when (or (seq @failures) (seq @wrong) (seq thrown) (pos? incomplete) (seq rows))
          {:failures (vec (take 5 @failures)) :wrong (vec (take 5 @wrong))
           :thrown (mapv str thrown) :incomplete incomplete :rows-left rows})))))

(defn round
  "One round with fresh roots; nil when every check passed, else a map of
   what failed."
  [seed {:keys [families] :or {families 2} :as opts}]
  (let [opts (merge {:ops 60 :threads 4} opts)
        roots (vec (repeatedly families #(core/world {:verify-rows? true})))
        sigs (mapv #(core/with-world % (core/signal 0)) roots)
        mirrors (mapv #(core/with-world % (core/signal 0)) roots)
        failed (run-workers seed opts roots sigs mirrors)]
    (if (:deadlock failed)
      (assoc failed :seed seed)
      ;; the roots' version indexes empty once every fork's token ended
      (let [indexes (mapv #(if (or (empty-index? %) (collected-eventually? (fn [] (empty-index? %))))
                             :empty
                             (:token-index (diag/census %)))
                          roots)]
        (when (or failed (not-every? #{:empty} indexes))
          (assoc failed :seed seed :indexes indexes))))))

(defn run-rounds
  "`n` rounds from `seed`: {:rounds n :failed [..] :tally {operation count}}."
  ([n opts] (run-rounds n 20261206 opts))
  ([n seed opts]
   (let [tally (atom {})
         failed (into [] (keep #(round (+ seed %) (assoc opts :tally tally))) (range n))]
     {:rounds n :failed failed :tally (into (sorted-map-by #(compare (str %1) (str %2))) @tally)})))

(deftest concurrent-multi-world-operations-across-two-families
  (let [{:keys [failed]} (run-rounds 12 {:threads 4 :ops 60})]
    (is (empty? failed) (str "failed rounds: " (take 2 failed)))))
