(ns samples-stale-await
  (:refer-clojure :exclude [await])
  (:require [clojure.string :as str]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin task track await await-any]]
            [org.replikativ.spindel.v2.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn chain-reads [n]
  (vec (mapcat (fn [k] (cond-> [[:x k]] (< k n) (conj [:d (inc k)]))) (range n 0 -1))))

(defn chain [n file]
  (let [issues (atom [])
        w (v2/world {:verify? true :slice-ms nil :budget 100000
                     :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try
      (binding [v2/*world* w]
        (let [never (v2/deferred)
              xs (atom {})
              ds (into {} (for [k (range 1 (inc n))]
                            [k (spin (let [x (task (await never))] (swap! xs assoc k x) k))]))
              stops (mapv (fn [[_ d]] (v2/observe! d (fn [_ _]))) ds)
              _ (doseq [[_ d] ds] (v2/value d 2000 ::timeout))
              xm @xs
              ready (v2/signal 5) u (v2/signal 0)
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
              cs (v2/observe! c (fn [_ _]))
              cid (v2/call-in! w #(aget ^objects (v2/row-of c) 1))]
          (assert (= [(vec (repeat n 5)) 0] (v2/value c 2000 ::timeout)))
          (doseq [s stops] (s))
          (let [start (count (verify/log w))]
            (v2/write! u 7)
            (let [final (try (v2/value c 5000 ::timeout) (catch Throwable t [:threw (ex-message t)]))
                  items (map :item (drop start (verify/log w)))
                  disp (filter #(and (#{:dispatch :start} (first %)) (= cid (second %))) items)
                  p (v2/call-in! w #(verify/projection w))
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
                    st (v2/observe! d (fn [_ _]))]
                (v2/value d 2000 ::timeout)
                (assert (= final (v2/value d 2000 ::timeout)))
                (st))))
          (cs)))
      (finally
        (v2/release-world! w)
        (assert (true? (v2/await-complete w 2000 ::timeout)))
        (assert (empty? @issues))
        (when file (spit file (str "[" (str/join "\n " (map pr-str (verify/log w))) "]\n")))))))

(defn record! [file run]
  (let [issues (atom [])
        w (v2/world {:verify? true :slice-ms nil :budget 4096
                     :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try (binding [v2/*world* w] (run w))
         (finally (v2/release-world! w)))
    (assert (true? (v2/await-complete w 2000 ::timeout)))
    (assert (empty? @issues))
    (spit file (str "[" (str/join "\n " (map pr-str (verify/log w))) "]\n"))))

(record! "formal/test/spindel/v2/oracle/stale-await-adoption.edn"
  (fn [w]
    (let [never (v2/deferred) gy (v2/deferred) dfr1 (v2/deferred) rd (v2/deferred)
          _ (v2/deliver! dfr1 :d1)
          _ (v2/deliver! rd :rd)
          xh (atom nil) zh (atom nil)
          d (spin (let [x (task (await never))] (reset! xh x) :d))
          ds (v2/observe! d (fn [_ _]))
          _ (v2/value d 2000 ::timeout)
          x @xh
          y (task (await gy))
          s (v2/signal 1)
          c (spin (let [v (try (await-any [x dfr1]) (catch Throwable _ :xerr))]
                    (if (= v :xerr)
                      :early
                      (let [b (await-any [y s])]
                        (await-any [rd d])
                        (reset! zh (task (await never)))
                        (await never)
                        [v b]))))
          cs (v2/observe! c (fn [_ _]))
          cid (v2/call-in! w #(aget ^objects (v2/row-of c) 1))]
      (assert (some? @zh))
      (ds)
      (v2/deliver! gy :y)
      (assert (= :early (v2/value c 2000 ::timeout)))
      (assert (= :cancelled (try (v2/value @zh 2000 ::timeout) (catch Throwable t (when (v2/cancelled? t) :cancelled)))))
      (assert (= [:start :dispatch :dispatch]
                 (keep (fn [{[op c] :item}] (when (and (#{:start :dispatch} op) (= cid c)) op)) (verify/log w))))
      (cs))))

(chain 3 "formal/test/spindel/v2/oracle/stale-await-chain.edn")

(record! "formal/test/spindel/v2/oracle/retired-first-run.edn"
  (fn [_]
    (let [d (v2/deferred) c (spin (await d))
          stop (v2/observe! c (fn [_ _]))]
      (stop)
      (let [again (v2/observe! c (fn [_ _]))]
        (v2/deliver! d 7)
        (assert (= 7 (v2/value c 2000 ::timeout)))
        (again)))))
