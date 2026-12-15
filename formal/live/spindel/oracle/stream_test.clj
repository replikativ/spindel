(ns spindel.oracle.stream-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.stream :as model]
            [spindel.oracle :as oracle]))

(defn- offer! [w s v]
  ;; Test capacity at the commit point. Outside a world turn, even GC
  ;; ingress can make an offer return :busy without attempting the write.
  (sp/host-call! w #(sp/offer! s v)))

(defn- history []
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})]
    (try
      (sp/with-world w
        (let [s (sp/stream {:capacity 2})
              head (sp/position s)]
          (is (= :accepted (offer! w s nil)))
          (let [second-pos (sp/position s)]
            (is (= :accepted (offer! w s :second)))
            (is (= :full (offer! w s :full)))
            (let [a (sp/task (sp/append! s :third))
                  b (sp/task (sp/append! s :fourth))
                  c (sp/task (sp/append! s :closed))]
              (is (= :second (first (sp/value second-pos 5000 ::timeout))))
              (is (= :second (first (sp/value second-pos 5000 ::timeout))))
              (is (true? (sp/value a 5000 ::timeout)))
              (is (true? (sp/value b 5000 ::timeout)))
              (is (true? (sp/host-call! w #(sp/close! s))))
              (is (false? (sp/value c 5000 ::timeout)))
              (is (= [nil :second :third :fourth]
                     (sp/value (sp/task (loop [p head acc []]
                                          (if-let [[v next] (sp/await p)]
                                            (recur next (conj acc v)) acc))) 5000 ::timeout)))))))
      (finally
        (sp/release-world! w)
        (is (true? (sp/await-complete w 5000 ::timeout)))))
    (verify/log w)))

(deftest credit-refill-replays
  (let [log (history)
        replay #(oracle/replay % :strict? true :logged-only? true)
        res (replay log)
        i (first (keep-indexed #(when (= :stream-read (first (:item %2))) %1) log))]
    (is (empty? (:skipped res)) (pr-str (:skipped res)))
    (is (zero? (:resyncs res)))
    (is (empty? (:divergences res)) (pr-str (take 2 (:divergences res))))
    (let [first-write (first (keep-indexed #(when (= :append (first (:item %2))) %1) log))
          full (first (filter #(= :full (:reason %)) log))
          corrupt (conj (subvec log 0 first-write) full)]
      (is (some #(= first-write (:commit %)) (:divergences (replay corrupt)))))
    (is (empty? (:divergences (oracle/replay log :from i :strict? true :logged-only? true))))
    (is (= [true true false] (mapv second (mapcat :stream-deliveries log))))
    (doseq [[j entry] (map-indexed vector log)
            :when (seq (:stream-deliveries entry))
            corrupt [(update-in log [j :stream-deliveries 0 1] not)
                     (update-in log [j :stream-deliveries] pop)]]
      (is (some #(= j (:commit %)) (:divergences (replay corrupt)))))
    (doseq [corrupt [(update-in log [i :item 3] inc)
                     (update-in log [i :item 4] pop)
                     (assoc-in log [i :item 4 0 0] 9999)]]
      (is (some #(= i (:commit %)) (:divergences (replay corrupt)))))))

(defn check []
  (let [{:keys [fail error] :as result} (clojure.test/run-tests 'spindel.oracle.stream-test)]
    (assoc result :status (if (zero? (+ fail error)) :pass :divergence))))

(deftest forked-refill-uses-independent-credit
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})
        child (volatile! nil)]
    (try
      (sp/with-world w
        (let [s (sp/stream {:capacity 10})
              _ (dotimes [i 9] (is (= :accepted (offer! w s i))))
              last-pos (sp/position s)
              _ (is (= :accepted (offer! w s 9)))
              writers (mapv (fn [i] (sp/task (sp/append! s i))) (range 11))
              fork (vreset! child (sp/fork! w))]
          (sp/with-world fork
            (sp/cancel-task! (sp/in-world fork (first writers)))
            (is (= 9 (first (sp/value (sp/in-world fork last-pos) 5000 ::timeout))))
            (is (true? (sp/value (sp/in-world fork (last writers)) 5000 ::timeout))))
          (is (= :full (offer! w s :still-full)))
          (is (= 9 (first (sp/value last-pos 5000 ::timeout))))
          (is (true? (sp/value (first writers) 5000 ::timeout)))
          (sp/host-call! w #(sp/close! s))
          (is (false? (sp/value (last writers) 5000 ::timeout)))))
      (finally
        (doseq [world [@child w] :when world]
          (sp/release-world! world)
          (is (true? (sp/await-complete world 5000 ::timeout))))))
    (let [parent (verify/log w)
          i (first (keep-indexed #(when (= :fork-host (first (:item %2))) %1) parent))
          family {1 {:kind :root :log parent}
                  2 {:kind :fork-host :engine-id (second (:item (nth parent i)))
                     :from 1 :at i :log (verify/log @child)}}
          results (oracle/replay-family family :strict? true :logged-only? true)]
      (is (= #{1 2} (set (keys results))))
      (doseq [[id {:keys [res]}] results]
        (is (empty? (:skipped res)))
        (is (zero? (:resyncs res)))
        (is (empty? (:divergences res)) (pr-str [id (first (:divergences res))]))))))

(deftest group-reads-advance-only-delivered-positions
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})]
    (try
      (sp/with-world w
        (let [a (sp/stream {:capacity 1})
              b (sp/stream {:capacity 1})
              p (sp/position a)
              q (sp/position b)]
          (is (= :accepted (offer! w a :a)))
          (is (= :accepted (offer! w b :b)))
          (let [tail (sp/position a)
                b-tail (sp/position b)]
            (is (= [:a tail] (sp/value (sp/task (sp/await-any [p q])) 5000 ::timeout)))
            (is (= :full (offer! w b :loser)))
            (let [both (sp/task (sp/await-all [q tail]))]
              (is (= :accepted (offer! w b :next)))
              (is (= :accepted (offer! w a :a2)))
              (is (= [[:b b-tail] [:a2 (sp/position a)]] (sp/value both 5000 ::timeout)))))))
      (finally
        (sp/release-world! w)
        (is (true? (sp/await-complete w 5000 ::timeout)))))
    (let [log (verify/log w)
          replay #(oracle/replay % :strict? true :logged-only? true)
          res (replay log)
          i (first (keep-indexed #(when (= :any (get-in %2 [:item 3])) %1) log))
          wrong (update-in log [i :item 2] (comp vec reverse))]
      (is (empty? (:skipped res)))
      (is (zero? (:resyncs res)))
      (is (empty? (:divergences res)) (pr-str (first (:divergences res))))
      (is (some #(some (fn [d] (= :delivery (:field d))) (:diffs %))
                (:divergences (replay wrong)))))))

(deftest default-stream-refills-after-one-read
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})]
    (try
      (sp/with-world w
        (let [s (sp/stream)
              head (sp/position s)]
          (dotimes [i 32] (is (= :accepted (offer! w s i))))
          (is (= :full (offer! w s :overflow)))
          (let [writer (sp/task (sp/append! s 32))]
            (is (= 0 (first (sp/value head 5000 ::timeout))))
            (is (true? (sp/value writer 5000 ::timeout)))
            (is (= :full (offer! w s :still-full))))))
      (finally
        (sp/release-world! w)
        (is (true? (sp/await-complete w 5000 ::timeout)))))
    (let [res (oracle/replay (verify/log w) :strict? true :logged-only? true)]
      (is (empty? (:skipped res)))
      (is (zero? (:resyncs res)))
      (is (empty? (:divergences res)) (pr-str (first (:divergences res)))))))

(deftest coordinated-stream-credit
  (let [w (verify/check-rule-r! (sp/world {:slice-ms 0 :verify-rows? true}))]
    (try
      (sp/with-world w
        (let [s (sp/stream {:capacity 2 :backpressure :subscribers})
              a (sp/subscribe s)
              b (sp/subscribe s)
              readers [(model/->Subscriber 1 0) (model/->Subscriber 2 0)]
              attempt (fn [tail high members]
                        (is (= (if (model/subscriber-room 2 tail high members) :accepted :full)
                               (offer! w s tail))))]
          (attempt 0 0 readers)
          (attempt 1 0 readers)
          (let [[_ a1] (sp/value a 5000 ::timeout)
                _ (sp/value a1 5000 ::timeout)
                ahead (model/subscriber-update 1 2 false readers)]
            (attempt 2 2 ahead)
            (sp/value b 5000 ::timeout)
            (let [both (model/subscriber-update 2 1 false ahead)]
              (attempt 2 2 both)
              (sp/value a 5000 ::timeout)
              (attempt 3 2 (model/subscriber-update 1 1 false both))
              (is (true? (sp/unsubscribe! b)))
              (attempt 3 2 (model/subscriber-update 2 0 true both))
              (is (true? (sp/unsubscribe! a)))
              (attempt 4 2 [])
              (sp/subscribe s)
              (attempt 4 4 [(model/->Subscriber 3 4)])))))
      (finally (sp/release-world! w)
               (is (true? (sp/await-complete w 5000 ::timeout)))))))

(deftest coordinated-journal
  ;; Replay credit independently of World, which only models a single tail.
  (let [w (verify/check-rule-r! (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)}))]
    (try
      (sp/with-world w
        (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
              a (sp/subscribe s)
              b (sp/subscribe s)]
          (is (= :accepted (offer! w s :one)))
          (let [writer (sp/task (sp/append! s :two))
                [v tail] (sp/value a 5000 ::timeout)]
            (is (= :one v))
            (is (= ::parked (sp/value writer 25 ::parked)))
            (is (true? (sp/unsubscribe! b)))
            (is (true? (sp/value writer 5000 ::timeout)))
            (is (= :two (first (sp/value tail 5000 ::timeout))))
            (sp/close! s))))
      (finally (sp/release-world! w)
               (is (true? (sp/await-complete w 5000 ::timeout)))))
    (let [log (verify/log w)
          x (last (:item (first log)))
          steps (filter :proj log)]
      (is (some #(= :stream-refill (first (:item %))) steps))
      (reduce
       (fn [[high readers] {:keys [item proj]}]
         (let [[op target id i] item
               credit (get-in proj [:stream-credit x])
               n (get-in proj [:sources x :version])
               [h rs] (if (= x target)
                        (case op
                          :subscribe [n (conj readers (model/->Subscriber id n))]
                          :unsubscribe [high (model/subscriber-update id 0 true readers)]
                          :stream-read (let [[origin index sid] (get-in proj [:credit-positions id])]
                                         (is (= [x i] [origin (inc index)]))
                                         [(max high i) (model/subscriber-update sid i false readers)])
                          :close [high []]
                          [high readers])
                        [high readers])]
           (when credit
             (is (= (model/subscriber-prefix h rs) (:read credit)))
             (is (= h (:high credit)))
             (is (= (into {} (map (juxt :sid :prefix) rs))
                    (update-vals (:subscribers credit) :read)))
             (doseq [[sid member] (:subscribers credit)]
               (is (= [x n sid] (get-in proj [:credit-positions (:tail member)])))))
           [h rs]))
       [0 []] steps)
      (is (= ::oracle/unsupported-coordinated-stream
             (try (oracle/replay log :strict? true :logged-only? true)
                  (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))))

(deftest fork-inherits-one-queued-vector-step
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})
        child (volatile! nil)]
    (try
      (sp/with-world w
        (let [p (sp/from-coll [1 2])
              fork (sp/host-call! w
                                  (fn []
                                    (let [withdraw (sp/value-async p (fn [_ _] (is false "withdrawn reader")))]
                                      (withdraw)
                                      (is (false? (sp/ready? p)))
                                      (vreset! child (sp/fork! w)))))]
          (doseq [world [fork w]]
            (sp/with-world world
              (is (= [1 2] (sp/value (sp/into [] (sp/in-world world p)) 5000 ::timeout)))))))
      (finally
        (doseq [world [@child w] :when world]
          (sp/release-world! world)
          (is (true? (sp/await-complete world 5000 ::timeout))))))
    (let [parent (verify/log w)
          idx (fn [op] (first (keep-indexed #(when (= op (first (:item %2))) %1) parent)))
          i (idx :fork-host)
          j (idx :link-demand)
          [_ l k] (:item (nth parent j))
          family {1 {:kind :root :log parent}
                  2 {:kind :fork-host :engine-id (second (:item (nth parent i)))
                     :from 1 :at i :log (verify/log @child)}}
          results (oracle/replay-family family :strict? true :logged-only? true)]
      (is (= l k))
      (is (< j i (idx :link-realize)))
      (doseq [[id {:keys [log]}] family]
        (is (= (if (= id 1) 3 2) (count (filter #(= :link-demand (first (:item %))) log))))
        (let [res (:res (get results id))]
          (is (zero? (:resyncs res)))
          (is (empty? (:skipped res)))
          (is (empty? (:divergences res)) (pr-str [id (first (:divergences res))]))))
      (let [bad (assoc-in (subvec parent 0 (inc j)) [j :item 2] 0)]
        (is (seq (:divergences (oracle/replay bad :strict? true :logged-only? true))))))))
