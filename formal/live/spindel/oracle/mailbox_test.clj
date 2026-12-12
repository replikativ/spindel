(ns spindel.oracle.mailbox-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle :as oracle]))

(defn- value [h] (sp/value h 5000 ::timeout))

(defn- mailbox-history []
  (let [w (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})
        child (volatile! nil)]
    (try
      (sp/with-world w
        (let [q (sp/mailbox {:capacity 1})
              a (sp/mailbox {:capacity 0})
              b (sp/mailbox {:capacity 0})]
          (is (true? (sp/post! q nil)))
          (is (= :full (sp/offer! q :refused)))
          (let [put (sp/task (sp/put! q :second))]
            (is (nil? (value (sp/task (sp/take! q)))))
            (is (true? (value put)))
            (is (= :second (value (sp/task (sp/take! q))))))
          (let [choice (sp/task (sp/select! [[:put a :hello] [:take a] [:take b]]))
                fork (vreset! child (sp/fork! w))]
            (sp/with-world fork
              (let [fb (sp/in-world fork b) fc (sp/in-world fork choice)]
                (is (true? (sp/post! fb :child)))
                (is (= [2 :child] (value fc)))))
            (is (= [0 :hello] (value (sp/task (sp/select! [[:take a] [:take b]])))))
            (is (= [0 true] (value choice))))
          (let [loser (sp/task (sp/select! [[:put a :cancelled] [:take b]]))]
            (sp/cancel-task! loser)
            (is (true? (sp/await-joined loser 5000 ::timeout)))
            (is (false? (sp/post! b :no-waiter))))
          (let [choice (sp/task (sp/select! [[:take a] [:put b :closing]]))]
            (is (true? (sp/close! b)))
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
