;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-stale-await.clj
(ns samples-stale-await
  (:refer-clojure :exclude [await])
  (:require [clojure.string :as str]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-any]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]))

(defn chain-reads [n]
  (vec (mapcat (fn [k] (cond-> [[:x k]] (< k n) (conj [:d (inc k)]))) (range n 0 -1))))

(defn chain [n file]
  (let [issues (atom [])
        w (core/world {:verify? true :slice-ms nil :budget 100000
                       :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try
      (core/with-world w
        (let [never (core/deferred)
              xs (atom {})
              ds (into {} (for [k (range 1 (inc n))]
                            [k (spin (let [x (task (await never))] (swap! xs assoc k x) k))]))
              stops (mapv (fn [[_ d]] (core/observe! d (fn [_ _]))) ds)
              _ (doseq [[_ d] ds] (core/value d 2000 ::timeout))
              xm @xs
              ready (core/signal 5) u (core/signal 0)
              plan (mapv (fn [[t k]] [t (if (= t :x) (xm k) (ds k))]) (chain-reads n))
              c (spin (let [vs (loop [i 0 acc []]
                                 (if (= i (count plan))
                                   acc
                                   (let [[t h] (nth plan i)]
                                     (if (= t :x)
                                       (recur (inc i) (conj acc (try (await-any [h ready])
                                                                     (catch Throwable t [:err (ex-message t)]))))
                                       (do (await-any [ready h]) (recur (inc i) acc))))))
                            nn (iv/get-new (track u))]
                        (when (zero? nn) (await-any [ready (ds 1)]))
                        [vs nn]))
              cs (core/observe! c (fn [_ _]))
              cid (core/host-call! w #(aget ^objects (impl/row-of c) 1))]
          (assert (= [(vec (repeat n 5)) 0] (core/value c 2000 ::timeout)))
          (doseq [s stops] (s))
          (let [start (count (verify/log w))]
            (core/write! u 7)
            (let [final (try (core/value c 5000 ::timeout) (catch Throwable t [:threw (ex-message t)]))
                  items (map :item (drop start (verify/log w)))
                  disp (filter #(and (#{:dispatch :start} (first %)) (= cid (second %))) items)
                  p (core/host-call! w #(verify/projection w))
                  row (get-in p [:comps cid])]
              (assert (= [(vec (repeat n [:err "cancelled"])) 7] final))
              (assert (= 4 (count disp)))
              (assert (= (:epoch row) (:done-epoch row)))
              (assert (empty? (keep (fn [[id e]] (when (and (= :dep (:kind e)) (= cid (:creditor e)) (= :fired (:phase e))) id)) (:edges p))))
              (let [d (spin (try [(loop [i 0 acc []]
                                    (if (= i (count plan)) acc
                                        (let [[t h] (nth plan i)]
                                          (if (= t :x)
                                            (recur (inc i) (conj acc (try (await-any [h ready]) (catch Throwable t [:err (ex-message t)]))))
                                            (recur (inc i) acc)))))
                                  (iv/get-new (track u))]
                                 (catch Throwable t [:fresh-err (ex-message t)])))
                    st (core/observe! d (fn [_ _]))]
                (core/value d 2000 ::timeout)
                (assert (= final (core/value d 2000 ::timeout)))
                (st))))
          (cs)))
      (finally
        (core/release-world! w)
        (assert (true? (core/await-complete w 2000 ::timeout)))
        (assert (empty? @issues))
        (when file (spit file (verify/recording-edn (verify/log w) true)))))))

(defn record! [file run]
  (let [issues (atom [])
        w (core/world {:verify? true :slice-ms nil :budget 4096
                       :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try (core/with-world w (run w))
         (finally (core/release-world! w)))
    (assert (true? (core/await-complete w 2000 ::timeout)))
    (assert (empty? @issues))
    (spit file (verify/recording-edn (verify/log w) true))))

(record! "formal/test/spindel/oracle/stale-await-adoption.edn"
         (fn [w]
           (let [never (core/deferred) gy (core/deferred) dfr1 (core/deferred) rd (core/deferred)
                 _ (core/deliver! dfr1 :d1)
                 _ (core/deliver! rd :rd)
                 xh (atom nil) zh (atom nil)
                 d (spin (let [x (task (await never))] (reset! xh x) :d))
                 ds (core/observe! d (fn [_ _]))
                 _ (core/value d 2000 ::timeout)
                 x @xh
                 y (task (await gy))
                 s (core/signal 1)
                 c (spin (let [v (try (await-any [x dfr1]) (catch Throwable _ :xerr))]
                           (if (= v :xerr)
                             :early
                             (let [b (await-any [y s])]
                               (await-any [rd d])
                               (reset! zh (task (await never)))
                               (await never)
                               [v b]))))
                 cs (core/observe! c (fn [_ _]))
                 cid (core/host-call! w #(aget ^objects (impl/row-of c) 1))]
             (assert (some? @zh))
             (ds)
             (core/deliver! gy :y)
             (assert (= :early (core/value c 2000 ::timeout)))
             (assert (= :cancelled (try (core/value @zh 2000 ::timeout) (catch Throwable t (when (core/cancelled? t) :cancelled)))))
             (assert (= [:start :dispatch :dispatch]
                        (keep (fn [{[op c] :item}] (when (and (#{:start :dispatch} op) (= cid c)) op)) (verify/log w))))
             (cs))))

(chain 3 "formal/test/spindel/oracle/stale-await-chain.edn")

(record! "formal/test/spindel/oracle/retired-first-run.edn"
         (fn [w]
           (let [d (core/deferred) c (spin (await d))
                 stop (core/observe! c (fn [_ _]))]
             (stop)
             (let [again (core/observe! c (fn [_ _]))]
               (core/deliver! d 7)
               (assert (= 7 (core/value c 2000 ::timeout)))
               (gs/expect-item! (verify/log w) :unobserve "retired-first-run: the first observation ends")
               (gs/expect-item! (verify/log w) :dispatch "retired-first-run: observing again starts a new run")
               (again)))))
