(ns org.replikativ.spindel.tests.census-test
  "Census gate (§0): retained rows stay bounded under churn, including the
   pattern that leaked in the old engine (a long-lived body awaiting a fresh
   child per iteration, the dvergr :await-conts growth)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await take!]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn- census [w]
  (verify/gc-settle! w)
  (:rows-by-kind (diag/census w)))

(defn- total [c] (reduce + (vals c)))

(deftest long-lived-task-awaiting-fresh-children
  (let [w (core/world {:verify-rows? true})]
    (binding [core/*world* w]
      (let [mb (core/mailbox)
            n 300
            done (core/deferred)
            loop-task (task (loop [i 0 acc 0]
                              (let [m (take! mb)]
                                (if (= m :stop)
                                  (do (core/deliver! done acc) acc)
                                  (recur (inc i) (+ acc (await (spin (* 2 m)))))))))
            before (atom nil)]
        (dotimes [i 10] (core/post! mb i))
        (reset! before (total (census w)))
        (dotimes [i n] (core/post! mb i))
        ;; a handle drop (T19) can reach the world after one settle under
        ;; load: retaken until within the bound, at most 10 s
        (let [deadline (+ (System/currentTimeMillis) 10000)
              after (loop [a (total (census w))]
                      (if (or (<= a (+ @before 2)) (> (System/currentTimeMillis) deadline))
                        a
                        (recur (total (census w)))))]
          (is (<= after (+ @before 2)) (str "rows grew from " @before " to " after)))
        (core/post! mb :stop)
        (is (= (* 2 (+ (reduce + (range 10)) (reduce + (range n)))) (core/value done 5000 ::timeout)))))))

(deftest observed-computation-with-child-per-run
  (let [w (core/world {:verify-rows? true})]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            parent (spin (let [v (iv/get-new (track x))]
                           (await (spin (inc v)))))
            u (core/observe! parent (fn [_ _]))]
        (dotimes [i 10] (core/write! x i))
        (let [before (total (census w))]
          (dotimes [i 1000] (core/write! x i))
          (is (<= (total (census w)) before)))
        (u)
        (let [c (census w)]
          (is (zero? (get c :edge 0)))
          (is (zero? (get c :run 0))))))))

(deftest unobserved-graph-is-reclaimed
  (let [w (core/world {:verify-rows? true})]
    (binding [core/*world* w]
      (let [x (core/signal 0)]
        (dotimes [_ 50]
          (let [a (spin (iv/get-new (track x)))
                b (spin (* 2 (await a)))
                u (core/observe! b (fn [_ _]))]
            (core/write! x 1)
            (u)))
        (let [c (census w)]
          (is (<= (get c :computation 0) 2) (str "census " c))
          (is (zero? (get c :edge 0)) (str "census " c)))))))

(deftest release-world-reclaims-everything
  (let [w (core/world {:verify? true})
        released (atom [])]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            c (spin (* 2 (iv/get-new (track x))))
            u (core/observe! c (fn [v err?] (when err? (swap! released conj v))))
            d (core/deferred)
            t (task (try (await d) (finally nil)))
            left (core/release-world! w)]
        (is (= 1 (count @released)) "the observer was told")
        (is (:spindel/released (ex-data (first @released))))
        (is (thrown? Exception (core/write! x 1)) "host operations fail after release")
        (System/gc)
        (is (<= (left) 4) (str "rows left: " (left) " (root scope and handle-held rows)"))))))

(deftest task-loop-with-deferreds-and-timers
  ;; §0 census: a dvergr-style loop creating a fresh computation, a deferred
  ;; and a timer per iteration stays at a constant row count.
  (let [w (core/world {:verify-rows? true})]
    (binding [core/*world* w]
      (let [mb (core/mailbox)
            loop-task (task (loop [acc 0]
                              (let [m (take! mb)]
                                (if (= m :stop)
                                  acc
                                  (let [d (core/deferred)
                                        k (task (core/sleep 0) (core/deliver! d m))
                                        c (spin (* 2 m))]
                                    (recur (+ acc (await c) (await d))))))))]
        (dotimes [i 20] (core/post! mb i))
        (Thread/sleep 100)
        (let [before (total (census w))]
          (dotimes [i 300] (core/post! mb i))
          ;; settles once the in-flight iterations finish; a leak never does
          (let [after (loop [n 0]
                        (let [t (total (census w))]
                          (if (or (<= t (+ before 3)) (> n 100)) t (do (Thread/sleep 50) (recur (inc n))))))]
            (is (<= after (+ before 3)) (str "rows grew from " before " to " after))))
        (core/post! mb :stop)
        (is (number? (core/value loop-task 5000 ::timeout)))))))

(deftest opaque-collections-preserve-equality-without-retaining-handles
  (let [w (core/world {:verify? true})
        refs (core/host-call! w
                              (fn []
                                (let [h (core/deferred w)
                                      intern #(core/intern-opaque! w %)
                                      a (intern {:nested [#{h} (list h)]})]
                                  (is (= a (intern {:nested (list #{h} [h])})))
                                  (is (not= (intern [h]) (intern #{h})))
                                  (is (not= (intern {h :value}) (intern {:value h})))
                                  (is (= (intern [:metadata])
                                         (intern (with-meta [:metadata] {:handle h}))))
                                  (is (= 0 (intern nil)))
                                  (is (= 1 (intern :org.replikativ.spindel.core/cancelled)))
                                  (is (= 2 (intern :org.replikativ.spindel.core/closed)))
                                  [(java.lang.ref.WeakReference. h)])))]
    (verify/gc-settle! w)
    (is (every? #(nil? (.get ^java.lang.ref.WeakReference %)) refs))
    (is (= {:scope 1} (census w)))))

(deftype ^:private Loud []
  Object
  (hashCode [_] (throw (ex-info "hashCode called" {})))
  (equals [_ _] (throw (ex-info "equals called" {}))))

(defrecord ^:private Holder [xs])

(deftest verification-logs-payloads-without-touching-them
  ;; §11.4: production, rows-only and verify worlds accept the same writes
  ;; and deliver the same watch calls. The log interns arbitrary payloads by
  ;; identity (no hashCode, equals or forcing) and encodes structure only
  ;; for scalars and persistent collections.
  (let [payloads {:throwing-lazy #(lazy-seq (throw (ex-info "forced" {})))
                  :infinite-lazy #(iterate inc 0)
                  :loud-type #(->Loud)
                  :record-with-lazy #(->Holder (lazy-seq (throw (ex-info "forced" {}))))
                  :vector-of-lazy #(vector 1 (lazy-seq (throw (ex-info "forced" {}))))
                  ;; subclasses of trusted types and user exception types
                  :loud-number #(proxy [Number] []
                                  (intValue [] 0) (longValue [] 0) (floatValue [] 0.0) (doubleValue [] 0.0)
                                  (hashCode [] (throw (ex-info "hashCode called" {}))))
                  :loud-vector-subclass #(proxy [clojure.lang.APersistentVector] []
                                           (count [] (throw (ex-info "count called" {}))))
                  :loud-ex-data #(reify clojure.lang.IExceptionInfo
                                   (getData [_] (throw (ex-info "getData called" {}))))}
        run (fn [opts mk]
              (let [w (core/world opts) watched (atom 0)]
                (binding [core/*world* w]
                  (let [s (core/signal 0) p (mk)]
                    (add-watch s :w (fn [_ _ _ _] (swap! watched inc)))
                    [(try (core/write! s p) :accepted (catch Exception e [:threw (ex-message e)]))
                     @watched
                     (identical? p (core/value s 1000 ::timeout))]))))]
    (doseq [[label mk] payloads]
      (testing (name label)
        (is (= [[:accepted 1 true] [:accepted 1 true] [:accepted 1 true]]
               (mapv #(run % mk) [{} {:verify-rows? true} {:verify? true}])))))))

(deftest structural-interning-agrees-with-equality
  ;; §11.4: a trusted value's Nat decides =, so the model can check result
  ;; equality itself
  (let [w (core/world {:verify? true})
        n #(core/host-call! w (fn [] (core/intern-opaque! w %)))]
    (is (= (n 1) (n (int 1)) (n 1N) (n (biginteger 1))))
    (is (= (n 0.0) (n -0.0) (n (float 0.0))))
    (is (= (n 1.0M) (n 1.00M)))
    (is (not= (n 1) (n 1.0)))
    (is (not= (n (Double. Double/NaN)) (n (Double. Double/NaN))) "NaN is never = another NaN")
    (let [nan (Double. Double/NaN)] (is (= (n nan) (n nan)) "an identical NaN is ="))
    (is (= (n [1 2]) (n '(1 2))))
    (is (= (n {:a [1]}) (n (sorted-map :a [1]))))
    (is (= (n false) (n false)))
    (is (= 1 (n (core/cancelled-ex :x))))
    (is (= 2 (n (core/closed-ex))))
    (is (not= 1 (n (ex-info "user" {:spindel/cancelled true}))) "only the engine's own signal")))

(deftest a-completion-logs-its-raw-result-and-explicit-evidence
  ;; §11.4: the item carries the raw produced result. A lazy result interns by
  ;; identity, so a re-computed equal (=) result kept by the cutoff is logged
  ;; with :host-equal; trusted values carry no evidence (the model compares)
  (let [w (core/world {:verify? true}) seen (atom [])]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            c (spin (track s) (map inc [1 2 3]))
            k (spin (track s) [1 2 3])]
        (core/observe! c (fn [v _] (swap! seen conj (vec v))))
        (core/observe! k (fn [_ _]))
        (core/write! s 1)
        (is (= [[2 3 4]] @seen) "unchanged: one delivery")
        (let [log (core/host-call! w #(vec (aget ^objects w org.replikativ.spindel.impl.rows/W-LOG)))
              items (keep (fn [{:keys [item accepted]}] (when (and accepted (= :complete (first item))) item)) log)
              lazy-items (filter #(= 2 (count (filter (fn [x] (= (nth x 1) (nth % 1))) items))) items)]
          (is (= 4 (count items)))
          (is (= 1 (count (filter #(= :host-equal (get % 4)) items))) "only the lazy rerun carries evidence")
          (is (not-any? #(and (= :host-equal (get % 4)) (= (nth % 3) 0)) lazy-items)))))))

(deftest combinator-captures-are-reclaimed
  (doseq [kind [:parallel :race :timeout]]
    (testing (name kind)
      (let [w (core/world {:verify-rows? true})]
        (binding [core/*world* w]
          (dotimes [i 30]
            (case kind
              :parallel (core/value (comb/parallel (spin i) (spin :b)) 1000 ::timeout)
              :race (core/value (comb/race (spin i) (spin :b)) 1000 ::timeout)
              :timeout (core/value (comb/timeout (comb/never) 0 :fallback) 1000 ::timeout))))
        (is (= {:scope 1} (census w)))))))

(deftest refused-payloads-are-interned-and-reclaimed
  (let [w (core/world {:verify? true})
        d (core/deferred w)
        ref (core/host-call! w
                             (fn []
                               (let [h (core/deferred w)]
                                 (core/deliver! d :first)
                                 (core/deliver! d {:nested [h]})
                                 (java.lang.ref.WeakReference. h))))]
    (let [entry (last (filter #(false? (:accepted %)) (verify/log w)))]
      (is (= :deliver (first (:item entry))))
      (is (true? (integer? (last (:item entry))))))
    (verify/gc-settle! w)
    (is (nil? (.get ^java.lang.ref.WeakReference ref)))
    (is (= :first (core/value d)))))
