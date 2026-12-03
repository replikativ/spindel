(ns org.replikativ.spindel.tests.group-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-all await-any]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- census [w]
  (let [fr (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG)))))]
    {:comps (get fr rw/T-COMP 0) :tasks (get fr rw/T-TASK 0) :runs (get fr rw/T-RUN 0)
     :edges (get fr rw/T-EDGE 0) :acts (get fr rw/T-ACT 0)}))

(defn- outcome [h]
  (try (let [v (core/value h 100 ::pending)] (if (= ::pending v) [:pending] [:ok v]))
       (catch Exception e [:err e])))

(deftest task-await-all
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 2)
             c (spin (* 10 (iv/get-new (track x))))
             d (core/deferred)
             t (task (await-all [c d c]))]
         (is (= :pending (first (outcome t))))
         (core/deliver! d :d)
         (is (= [20 :d 20] (core/value t)))
         (is (= 0 (:edges (census w)))))))))

(deftest task-await-all-allocates-once-per-distinct-ready-debtor
  (checked
   (doseq [pending? [false true]]
     (let [at-await (atom nil)
           check (verify/checking-hook *divergences*)
           w (core/world
              {:verify? true
               :hook (fn [w [op _ _ mode _ aid :as item]]
                       (check w item)
                       (when (and (= :await op) (= :all mode))
                         (reset! at-await [aid (verify/projection w)])))})]
       (try
         (binding [core/*world* w]
           (let [ready (core/deferred)
                 other (core/deferred)
                 _ (core/deliver! ready :ready)
                 _ (when-not pending? (core/deliver! other :other))
                 t (task (await-all [ready other ready other]))
                 [aid {:keys [next-id acts edges]}] @at-await]
             (is (= (+ aid 3) next-id) "one activation and two distinct members")
             (if pending?
               (do
                 (is (= [[(+ aid 2) 1] [(+ aid 2) 3]] (get-in acts [aid :members])))
                 (is (= #{(+ aid 2)} (set (keys edges))))
                 (core/deliver! other :other))
               (is (empty? acts)))
             (is (= [:ready :other :ready :other] (core/value t 1000 ::timeout)))
             (is (zero? (:edges (census w))))))
         (finally (core/release-world! w)))))))

(deftest task-await-any-cancels-losers
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d1 (core/deferred)
             d2 (core/deferred)
             loser (atom nil)
             t (task (await-any [(task (await d1)) (reset! loser (task (await d2)))]))]
         (core/deliver! d1 :one)
         (is (= :one (core/value t)))
         (is (= :err (first (outcome @loser))) "the losing child was cancelled")
         (is (= 0 (:edges (census w))))
         (is (= 0 (:runs (census w)))))))))

(deftest computation-await-all-restarts
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 1)
             y (core/signal 2)
             a (spin (iv/get-new (track x)))
             b (spin (iv/get-new (track y)))
             c (spin (let [[p q] (await-all [a b])] (+ p q)))
             seen (atom [])
             u (core/observe! c (fn [v _] (swap! seen conj v)))]
         (core/write! y 5)
         (core/write! x 10)
         (is (= [3 6 15] @seen))
         (u)
         (is (= 0 (:edges (census w)))))))))

(deftest blocked-debtor-does-not-deadlock
  ;; §4.5.6 (X#8): D waits on task K, which waits on deferred P; C delivers P
  ;; once X is 1 and then awaits D.
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 0)
             p (core/deferred)
             k (task (await p))
             dd (spin (let [v (iv/get-new (track x))] (if (zero? v) 0 (await k))))
             c (spin (let [v (iv/get-new (track x))]
                       (when (= v 1) (core/deliver! p :go))
                       (await dd)))
             seen (atom [])
             u (core/observe! c (fn [v _] (swap! seen conj v)))]
         (is (= [0] @seen))
         (core/write! x 1)
         (is (= [0 :go] @seen))
         (u))))))

(deftest dependency-cycle-is-refused
  ;; I12: an await that would close a computation cycle fails with ::cycle.
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 0)
             cell (atom nil)
             a (spin (if (pos? (iv/get-new (track x)))
                       (try (await @cell) (catch Exception e (if (:spindel/cycle (ex-data e)) :cycle (throw e))))
                       :base))
             b (spin [:b (await a)])
             _ (reset! cell b)
             seen (atom [])
             u (core/observe! b (fn [v _] (swap! seen conj v)))]
         (core/write! x 1)
         (is (= [[:b :base] [:b :cycle]] @seen))
         (u))))))

(deftest computation-group-await-over-a-final-debtor
  ;; the fast path removes the final debtor's dep edge while scanning C.ins
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d (core/deferred) e (core/deferred)]
         (core/deliver! d :delivered)
         (is (= :delivered (core/value (spin (await-any [d e])) 1000 ::timeout)))
         (is (= [:delivered :delivered] (core/value (spin (await-all [d d])) 1000 ::timeout))))))))

(deftest wide-ready-joins-scale-with-member-count
  ;; Measure the inline caller's CPU time so another campaign/job pausing
  ;; the process cannot exhaust the ratio. Create all sources outside it.
  (let [w (core/world)
        clock (java.lang.management.ManagementFactory/getThreadMXBean)]
    (try
      (binding [core/*world* w]
        (let [large (mapv core/signal (range 10000))
              small (subvec large 0 1000)
              trial (fn [members]
                      (let [t (.getCurrentThreadCpuTime clock)
                            result (core/value (spin (await-all members)) 5000 ::timeout)
                            elapsed (- (.getCurrentThreadCpuTime clock) t)]
                        (is (= (count members) (count result)))
                        elapsed))]
          (dotimes [_ 4] (trial small))
          (let [pairs (repeatedly 5 #(vector (trial small) (trial large)))
                median #(nth (sort %) 2)]
            (is (< (median (map second pairs)) (* 40 (median (map first pairs))))))))
      (finally (core/release-world! w)))))
