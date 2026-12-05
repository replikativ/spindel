(ns org.replikativ.spindel.tests.keyed-creation-cljc-test
  "E1 keyed creation on both platforms (phase-d design §1.13: K1-K3, K5, K6,
   K10, K18): keys compare by value, so freshly allocated equal keys find
   their predecessor on CLJS too. Every read waits for the settled value:
   JVM by blocking, CLJS by the value callback (no assumption that a
   budgeted drain finishes synchronously)."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is async]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-all]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            #?(:clj [org.replikativ.spindel.testing.verify :as verify])))

(core/defeffect frame-here [_ ctx] [:value [(:frame ctx) (:key ctx)]])

(defn- then
  "Calls `(k v)` with `h`'s settled value (`[:err e]` for an error)."
  [h k]
  #?(:clj (k (try (core/value h 2000 ::timeout) (catch Exception e [:err e])))
     :cljs (core/value-async h (fn [v err?] (k (if err? [:err v] v))))))

(defn- in-world
  "Runs `(f done)` with a fresh world bound; the test ends at `(done)`. JVM:
   a checked world (Rule R compared after every commit), waited for here."
  [f]
  #?(:clj (let [acc (atom [])
                w (core/world {:verify? true :hook (verify/checking-hook acc)})
                p (promise)]
            (try (core/with-world w (f #(deliver p true)))
                 (is (true? (deref p 5000 false)) "the test completes")
                 (finally (core/release-world! w)))
            (is (empty? @acc) (str "Rule R divergences: " (vec (take 3 @acc)))))
     :cljs (async done
                  (let [w (core/world)
                        over (atom false)
                        end (fn [] (when (compare-and-set! over false true)
                                     (core/release-world! w) (js/setTimeout done 0)))
                        t (js/setTimeout #(when-not @over (is false "the test completes") (end)) 5000)]
                    (core/with-world w
                      (f (fn [] (js/clearTimeout t) (end))))))))

(defn- rid [x] (aget ^objects (engine/row-of x) rw/ID))

(defn- eventually
  "Calls `(k (pred))` once `pred` holds, or with false after 5 s."
  [pred k]
  #?(:clj (let [deadline (+ (System/nanoTime) 5000000000)]
            (loop [] (cond (pred) (k true)
                           (> (System/nanoTime) deadline) (k false)
                           :else (do (Thread/sleep 5) (recur)))))
     :cljs (let [deadline (+ (js/Date.now) 5000)]
             ((fn poll [] (cond (pred) (k true)
                                (> (js/Date.now) deadline) (k false)
                                :else (js/setTimeout poll 5)))))))

(defn- keyed-parent
  "Tracks `items` and creates one child computation per item under the key
   `(key-of item)`; records each run's [item id] pairs in `ids` and each
   child run in `runs`."
  [items key-of runs ids]
  (spin (let [xs (iv/get-new (track items))
              hs (loop [xs xs acc []]
                   (if-let [x (first xs)]
                     (recur (rest xs)
                            (conj acc (core/with-key (key-of x) (spin (swap! runs update x (fnil inc 0)) (* 10 x)))))
                     acc))]
          (swap! ids conj (into {} (map (fn [x hd] [x (rid hd)]) xs hs)))
          (await-all hs))))

(deftest k1-reorder
  (in-world
   (fn [done]
     (let [items (core/signal [1 2 3 4 5])
           runs (atom {}) ids (atom [])
           c (keyed-parent items identity runs ids)
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [10 20 30 40 50] v))
                 (core/write! items [5 4 3 2 1])
                 (then c (fn [v]
                           (is (= [50 40 30 20 10] v))
                           (is (= {1 1 2 1 3 1 4 1 5 1} @runs) "no child reruns")
                           (is (apply = @ids) "every key keeps its computation")
                           (u) (done)))))))))

(deftest k2-insert
  (in-world
   (fn [done]
     (let [items (core/signal [1 2 4 5])
           runs (atom {}) ids (atom [])
           c (keyed-parent items identity runs ids)
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [10 20 40 50] v))
                 (core/write! items [1 2 3 4 5])
                 (then c (fn [v]
                           (is (= [10 20 30 40 50] v))
                           (is (= {1 1 2 1 3 1 4 1 5 1} @runs) "only the new child runs")
                           (let [[a b] @ids] (is (= a (dissoc b 3))))
                           (u) (done)))))))))

(deftest k3-remove-cancels-the-keyed-task
  (in-world
   (fn [done]
     (let [items (core/signal [1 2 3])
           never (core/deferred)
           log (atom [])
           tasks (atom {})
           c (spin (let [xs (iv/get-new (track items))
                         hs (loop [xs xs acc []]
                              (if-let [x (first xs)]
                                (recur (rest xs)
                                       (conj acc (core/with-key x
                                                   (task (try (await never) (finally (swap! log conj x)))))))
                                acc))]
                     (swap! tasks merge (zipmap xs hs))
                     (count hs)))
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= 3 v))
                 (core/write! items [1 3])
                 (then c (fn [v]
                           (is (= 2 v))
                           ;; the removed key's task settles once its cancellation unwound
                           (then (get @tasks 2)
                                 (fn [r]
                                   (is (= :err (first r)))
                                   (is (= [2] @log) "the removed key's task is cancelled at the parent's completion")
                                   (u) (done)))))))))))

(deftest k5-duplicates
  (in-world
   (fn [done]
     (let [items (core/signal [[:a 1] [:a 2]])
           runs (atom []) ids (atom [])
           c (spin (let [xs (iv/get-new (track items))
                         hs (loop [xs xs acc []]
                              (if-let [[k v] (first xs)]
                                (recur (rest xs) (conj acc (core/with-key k (spin (swap! runs conj v) v))))
                                acc))]
                     (swap! ids conj (mapv rid hs))
                     (await-all hs)))
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [1 2] v))
                 (is (= 2 (count (set (first @ids)))))
                 (core/write! items [[:a 2] [:a 1]])
                 (then c (fn [v]
                           (is (= [2 1] v))
                           (is (= #{1 2} (set (drop 2 @runs))) "both rerun")
                           (is (apply = @ids))
                           (u) (done)))))))))

(deftest k6-nested-keys
  (in-world
   (fn [done]
     (then (spin (await (core/with-key :a (core/with-key :b (spin (frame-here))))))
           (fn [[frame _]]
             (let [[_ ks n] (peek frame)]
               (is (= [:a :b] ks))
               (is (= 0 n)))
             (done))))))

(deftest k10-resume-between-keyed-creations
  (in-world
   (fn [done]
     (let [mid (core/signal 0)
           runs (atom [])
           ids (atom [])
           c (spin (loop [i 0 acc []]
                     (if (= i 2)
                       (do (swap! ids conj (mapv rid acc)) (await-all acc))
                       (do (when (= i 1) (track mid))
                           (recur (inc i) (conj acc (core/with-key :k (spin (swap! runs conj i) i))))))))
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [0 1] v))
                 (core/write! mid 1)
                 (then c (fn [v]
                           (is (= [0 1] v))
                           (is (apply = @ids))
                           (is (= 2 (count (set (first @ids)))))
                           (is (= [0 1] @runs))
                           (u) (done)))))))))

(defn- k18-case
  "Fresh equal keys from `key-of` readopt across a rerun and in a fork."
  [w key-of k]
  (let [items (core/with-world w (core/signal [1 2 3]))
        runs (atom {}) ids (atom [])
        c (core/with-world w (keyed-parent items key-of runs ids))
        u (core/observe! c (fn [_ _]))]
    (then c (fn [v]
              (is (= [10 20 30] v))
              (core/write! items [3 1 2])
              (then c (fn [v]
                        (is (= [30 10 20] v))
                        (is (= {1 1 2 1 3 1} @runs) "readopted across a rerun")
                        (let [child (core/fork! w)
                              cc (core/in-world child c)
                              uc (core/observe! cc (fn [_ _]))]
                          (core/write! (core/in-world child items) [2 3 1])
                          (then cc (fn [v]
                                     (is (= [20 30 10] v))
                                     (is (= {1 1 2 1 3 1} @runs) "and in a fork")
                                     (is (apply = @ids))
                                     (uc)
                                     (core/release-world! child)
                                     (u)
                                     (k))))))))))

(deftest k18-fresh-equal-keys-match
  (in-world
   (fn [done]
     (let [w (core/current-world)
           cases [#(str "k" %)
                  #(parse-uuid (str "00000000-0000-0000-0000-00000000000" %))
                  #(vector % :item)
                  #(hash-map :id %)]
           step (fn step [cs]
                  (if (empty? cs)
                    (done)
                    (k18-case w (first cs) #(step (rest cs)))))]
       (step cases)))))

(deftest a-restart-readopts-keyed-prefix-creations
  ;; T11: the item tracks `sel` and reruns on its own; the list's await-all
  ;; stores no continuation, so the list restarts from its body and readopts
  ;; the items, created before the fired edge, by key. Each item counts its
  ;; runs before its track: a resume there does not count, a new row does.
  (in-world
   (fn [done]
     (let [sel (core/signal 1)
           runs (atom {}) ids (atom [])
           c (spin (let [hs (loop [xs [1 2 3] acc []]
                              (if-let [x (first xs)]
                                (recur (rest xs)
                                       (conj acc (core/with-key x (spin (swap! runs update x (fnil inc 0))
                                                                        [x (= x (iv/get-new (track sel)))]))))
                                acc))]
                     (swap! ids conj (mapv rid hs))
                     (await-all hs)))
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [[1 true] [2 false] [3 false]] v))
                 (core/write! sel 2)
                 (then c (fn [v]
                           (is (= [[1 false] [2 true] [3 false]] v))
                           (is (= 2 (count @ids)) "the item's change restarted the list")
                           (is (apply = @ids) "every key keeps its row")
                           (is (= {1 1 2 1 3 1} @runs) "no item body runs again from its start")
                           (u) (done)))))))))

(deftest a-rejected-prefix-predecessor-is-cancelled-at-the-completion
  ;; Z#83: the task captures a fresh vector, so the restart from the body
  ;; rejects its predecessor; the restarted run's completion cancels it
  (in-world
   (fn [done]
     (let [sel (core/signal 1)
           never (core/deferred)
           made (atom []) fins (atom 0)
           c (spin (let [cfg (vector 1)
                         t (core/with-key :t (task (try (count cfg) (await never) (finally (swap! fins inc)))))
                         i (core/with-key :i (spin (iv/get-new (track sel))))]
                     (swap! made conj (rid t))
                     (await-all [i])))
           u (core/observe! c (fn [_ _]))]
       (then c (fn [v]
                 (is (= [1] v))
                 (core/write! sel 2)
                 (then c (fn [v]
                           (is (= [2] v))
                           (is (= 2 (count (set @made))) "the restart rejected the predecessor")
                           (eventually #(= 1 @fins)
                                       (fn [ok]
                                         (is ok "the completion cancelled it")
                                         (u)
                                         (eventually #(= 2 @fins)
                                                     (fn [ok]
                                                       (is ok "unobserved: the last one is cancelled")
                                                       (done)))))))))))))
