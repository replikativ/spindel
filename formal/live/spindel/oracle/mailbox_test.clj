(ns spindel.oracle.mailbox-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle :as oracle]))

(defn- value [h] (sp/value h 5000 ::timeout))

(defn- mailbox-history []
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})
        child (volatile! nil)]
    (try
      (sp/with-world w
        (let [q (sp/mailbox {:capacity 1})
              a (sp/mailbox)
              b (sp/mailbox {:capacity 0})]
          (is (true? (sp/host-call! w #(sp/post! q nil))))
          (is (= :full (sp/host-call! w #(sp/offer! q :refused))))
          (let [put (sp/task (sp/put! q :second))]
            (is (nil? (value (sp/task (sp/take! q)))))
            (is (true? (value put)))
            (is (= :second (value (sp/task (sp/take! q))))))
          (let [choice (sp/task (sp/select! [[:put a :hello] [:take a] [:take b]]))
                fork (vreset! child (sp/fork! w))]
            (sp/with-world fork
              (let [fb (sp/in-world fork b) fc (sp/in-world fork choice)]
                (is (true? (sp/host-call! fork #(sp/post! fb :child))))
                (is (= [2 :child] (value fc)))))
            (is (= [0 :hello] (value (sp/task (sp/select! [[:take a] [:take b]])))))
            (is (= [0 true] (value choice))))
          (let [loser (sp/task (sp/select! [[:put a :cancelled] [:take b]]))]
            (sp/cancel-task! loser)
            (is (true? (sp/await-joined loser 5000 ::timeout)))
            (is (false? (sp/host-call! w #(sp/post! b :no-waiter)))))
          (let [choice (sp/task (sp/select! [[:take a] [:put b :closing]]))]
            (is (true? (sp/host-call! w #(sp/close! b))))
            (is (= [1 false] (value choice))))))
      (finally
        (when-let [fork @child]
          (sp/release-world! fork)
          (is (true? (sp/await-complete fork 5000 ::timeout))))
        (sp/release-world! w)
        (is (true? (sp/await-complete w 5000 ::timeout)))))
    (let [parent (verify/log w)
          at (first (keep-indexed (fn [i entry]
                                    (when (= :fork-host (first (:item entry))) i))
                                  parent))]
      {1 {:kind :root :log parent}
       2 {:kind :fork-host :engine-id (second (:item (nth parent at)))
          :from 1 :at at :log (verify/log @child)}})))

(deftest bounded-mailbox-choices-replay-without-skips
  (let [family (mailbox-history)
        parent (get-in family [1 :log])
        outcomes (oracle/replay-family family :strict? true :logged-only? true)]
    (is (every? #(contains? (:proj %) :mailboxes) (filter :accepted parent)))
    (is (= #{1 2} (set (keys outcomes))))
    (doseq [[id {:keys [res]}] outcomes]
      (is (empty? (:skipped res)) (pr-str [id (:skipped res)]))
      (is (zero? (:resyncs res)) (pr-str [id (:resyncs res)]))
      (is (empty? (:divergences res)) (pr-str [id (take 3 (:divergences res))])))
    (let [i (first (keep-indexed #(when (and (= :select (first (:item %2)))
                                             (some? (peek (:item %2))))
                                    %1)
                                 parent))
          corrupted (update-in parent [i :item] #(assoc % (dec (count %)) 1))
          outcomes (oracle/replay-family (assoc-in family [1 :log] corrupted)
                                        :strict? true :logged-only? true)]
      (is (some #(= i (:commit %)) (get-in outcomes [1 :res :divergences])))
      ;; This rendezvous wakes a parked put and returns a payload to the
      ;; immediate take. Neither result survives in the activation table.
      (is (= 2 (count (:mail-deliveries (nth parent i)))))
      (doseq [[field wrong] [[[0 1] 1] [[0 2] :refused] [[1 2] 99999]]]
        (let [tampered (assoc-in family (into [1 :log i :mail-deliveries] field) wrong)
              replay (oracle/replay-family tampered :strict? true :logged-only? true)]
          (is (some #(and (= i (:commit %)) (= :mail-deliveries (-> % :diffs first :table)))
                    (get-in replay [1 :res :divergences]))))))))

(defn check []
  (let [{:keys [fail error] :as result} (clojure.test/run-tests 'spindel.oracle.mailbox-test)]
    (assoc result :status (if (zero? (+ fail error)) :pass :divergence))))

(defn- recorded [scenario]
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})]
    (try (sp/with-world w (scenario w))
         (finally
           (sp/release-world! w)
           (is (true? (sp/await-complete w 5000 ::timeout)))))
    (verify/log w)))

(defn- replay [log] (oracle/replay log :strict? true :logged-only? true))

(defn- check-history [log]
  (let [r (replay log)]
    (is (empty? (:skipped r)))
    (is (zero? (:resyncs r)))
    (is (empty? (:divergences r)) (pr-str (first (:divergences r))))))

(deftest stale-take-fires-without-resuming
  (doseq [prune? [false true]]
    (check-history
     (recorded
      (fn [w]
        (let [s (sp/signal 0)
              m (sp/mailbox {:capacity 0})
              c (sp/spin
                 (if (zero? (iv/get-new (sp/track s)))
                   (do (sp/write! s 1)
                       (sp/send-world! w (fn []
                                           (when prune? (is (= :full (sp/offer! m :stale))))
                                           (sp/close! m)))
                       (sp/take! m))
                   :current))]
          (is (= :current (value (sp/task (sp/await c)))))))))))

(deftest readoption-preserves-capacity
  (let [log (recorded
             (fn [_]
               (let [s (sp/signal 1)
                     c (sp/spin [(iv/get-new (sp/track s)) (sp/mailbox {:capacity 1})])
                     stop (sp/observe! c (fn [_ _]))]
                 (sp/write! s 2)
                 (sp/write! s 3)
                 (stop))))
        ids (keep-indexed #(when (= :create-source (first (:item %2))) %1) log)
        i (last ids)]
    (is (< 1 (count ids)))
    (is (apply = (map #(get-in log [% :item 4]) ids)))
    (check-history log)
    (is (some #(= i (:commit %)) (:divergences (replay (assoc-in log [i :item 3] [:capacity 777])))))))

(deftest implicit-close-checks-delivery
  (let [log (recorded
             (fn [_]
               (let [published (sp/deferred)
                     gate (sp/deferred)
                     owner (sp/task (sp/deliver! published (sp/mailbox {:capacity 0})) (sp/await gate))
                     m (value published)
                     choice (sp/task (sp/select! [[:put m :w] [:take m]]))]
                 (sp/deliver! gate :done)
                 (is (= :done (value owner)))
                 (is (= [0 false] (value choice))))))
        i (first (keep-indexed #(when (:mail-deliveries %2) %1) log))]
    (check-history log)
    (is (= :complete (get-in log [i :item 0])))
    (doseq [bad [(assoc-in log [i :mail-deliveries 0 1] 9999)
                 (assoc-in log [i :mail-deliveries 0 2] :accepted)
                 (update log i dissoc :mail-deliveries)
                 (update log i dissoc :mail-closures)
                 (update log i dissoc :mail-closures :mail-deliveries)]]
      (is (some #(= i (:commit %)) (:divergences (replay bad)))))))

(deftest nested-scope-close-order
  (doseq [action [:finish :cancel :release]]
    (let [log (recorded
               (fn [_]
                 (let [p (sp/deferred) q (sp/deferred)
                       hold (sp/deferred) never (sp/deferred)
                       owner (sp/task
                              (sp/deliver! p (sp/mailbox {:capacity 0}))
                              (sp/task (sp/deliver! q (sp/mailbox {:capacity 0})) (sp/await never))
                              (sp/await hold))
                       a (value p) b (value q)
                       choice (sp/task (sp/select! [[:put a 1] [:put b 2]]))]
                   (case action
                     :finish (sp/deliver! hold true)
                     :cancel (sp/cancel-task! owner)
                     :release nil)
                   (when-not (= :release action)
                     (is (= [1 false] (value choice)))))))]
      (check-history log))))

(deftest close-can-wake-and-cancel-a-child-in-one-commit
  (check-history
   (recorded
    (fn [_]
      (let [gate (sp/deferred) ready (sp/deferred)
            parent (sp/task
                    (sp/with-scope
                      (let [m (sp/mailbox {:capacity 0})]
                        (sp/task (sp/deliver! ready true) (sp/put! m :pending))
                        (sp/await gate))))]
        (is (true? (value ready)))
        (sp/deliver! gate :end)
        (is (= :end (value parent))))))))
