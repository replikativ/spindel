(ns org.replikativ.spindel.tests.select-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- run-scenario [scenario done]
  (let [w (verify/check-rule-r! (sp/world {:slice-ms 0 :verify-rows? true}))
        result (sp/with-world w (scenario w))]
    #?(:clj (try
              (is (= :done (sp/value result 5000 ::timeout)))
              (finally
                (sp/release-world! w)
                (is (true? (sp/await-complete w 5000 ::timeout)))))
       :cljs (sp/with-world w
               (sp/value-async (sp/timeout result 5000 ::timeout)
                               (fn [v failed?]
                                 (js/setTimeout
                                  (fn []
                                    (try
                                      (is (not failed?) (pr-str v))
                                      (is (= :done v))
                                      (finally (sp/release-world! w) (done))))
                                  0)))))))

(defn- ready-takes [_]
  (let [a (sp/mailbox {:capacity 1})
        b (sp/mailbox {:capacity 1})]
    (sp/post! a nil)
    (sp/post! b :untouched)
    (sp/task
     (let [winner (sp/select! [[:take a] [:take b]])
           untouched (sp/take! b)]
       (is (= [[0 nil] :untouched] [winner untouched])))
     :done)))

(deftest selects-only-one-ready-take
  #?(:clj (run-scenario ready-takes nil)
     :cljs (async done (run-scenario ready-takes done))))

(defn- fork-choice [w]
  (let [a (sp/mailbox {:capacity 0})
        b (sp/mailbox {:capacity 0})
        choice (sp/task (sp/select! [[:take a] [:take b]]))
        child (sp/fork! w)
        ca (sp/in-world child a)
        cb (sp/in-world child b)
        cc (sp/in-world child choice)]
    (is (true? (sp/post! cb :child)))
    (is (false? (sp/post! ca :loser)))
    (is (true? (sp/post! a :parent)))
    (is (false? (sp/post! b :loser)))
    (sp/task
     (let [parent (sp/await choice)
           forked (sp/await-op (fn [resolve reject]
                                 (sp/value-async cc (fn [v failed?] ((if failed? reject resolve) v)))))]
       (is (= [[0 :parent] [1 :child]] [parent forked])))
     :done)))

(deftest a-parked-choice-wins-independently-after-fork
  #?(:clj (run-scenario fork-choice nil)
     :cljs (async done (run-scenario fork-choice done))))

(defn- sync-choices [_]
  (let [m (sp/mailbox {:capacity 0})
        spare (sp/mailbox {:capacity 0})
        sender (sp/task (sp/select! [[:take m] [:put m nil] [:put spare :loser]]))]
    ;; The two arms of sender on m could only have transferred to each other.
    (is (false? (sp/post! spare :unused)))
    (let [receiver (sp/task (sp/select! [[:take m] [:take spare]]))]
      (sp/task
       (let [sent (sp/await sender)
             received (sp/await receiver)]
         (is (= [[1 true] [0 nil]] [sent received])))
       (is (false? (sp/post! m :no-receiver)))
       :done))))

(deftest two-choices-rendezvous-without-matching-their-own-arms
  #?(:clj (run-scenario sync-choices nil)
     :cljs (async done (run-scenario sync-choices done))))

(defn- cancel-and-close [_]
  (let [a (sp/mailbox {:capacity 0})
        b (sp/mailbox {:capacity 0})
        cancelled (sp/task (sp/select! [[:take a] [:put b :cancelled]]))]
    (sp/cancel-task! cancelled)
    (is (false? (sp/post! a :ignored)))
    (let [choice (sp/task (sp/select! [[:put a :pending] [:take a] [:take a] [:take b]]))]
      (is (true? (sp/close! a)))
      (is (false? (sp/post! b :loser)))
      (sp/task
       (let [result (sp/await choice)]
         (is (= [0 false] result)))
       ;; A freshly parked ordinary take detects a leaked put on b.
       (let [receiver (sp/task (sp/take! b))
             sent (sp/put! b :fresh)
             received (sp/await receiver)]
         (is (= [true :fresh] [sent received])))
       :done))))

(deftest cancellation-and-close-withdraw-every-losing-arm
  #?(:clj (run-scenario cancel-and-close nil)
     :cljs (async done (run-scenario cancel-and-close done))))

(defn- closed-arm [_]
  (let [a (sp/mailbox {:capacity 0})
        b (sp/mailbox {:capacity 0})
        choice (sp/task
                (try (sp/select! [[:take a] [:take b]])
                     (catch #?(:clj Exception :cljs :default) e
                       (select-keys (ex-data e) [:type :arm-index]))))]
    (sp/close! b)
    (sp/task
     (let [expected {:type ::sp/closed :arm-index 1}
           parked (sp/await choice)
           ready (try (sp/select! [[:take a] [:take b]])
                      (catch #?(:clj Exception :cljs :default) e
                        (select-keys (ex-data e) [:type :arm-index])))]
       (is (= [expected expected] [parked ready])))
     :done)))

(deftest a-selected-closed-take-identifies-the-arm
  #?(:clj (run-scenario closed-arm nil)
     :cljs (async done (run-scenario closed-arm done))))

(defn- put-selection [_]
  (let [a (sp/mailbox {:capacity 1})
        b (sp/mailbox {:capacity 1})]
    (sp/post! a :first)
    (let [choice (sp/task (sp/select! [[:put a :loser] [:put b :winner]]))]
      (sp/task
       (let [result (sp/await choice)
             a-value (sp/take! a)
             b-value (sp/take! b)]
         (is (= [[1 true] :first :winner] [result a-value b-value])))
       (is (true? (sp/post! a :new-message)))
       :done))))

(deftest select-put-skips-a-full-buffer
  #?(:clj (run-scenario put-selection nil)
     :cljs (async done (run-scenario put-selection done))))

(defn- selected-put-to-a-parked-choice [_]
  (let [a (sp/mailbox {:capacity 0})
        b (sp/mailbox {:capacity 0})
        receiver (sp/task (sp/select! [[:take a] [:take b]]))]
    (sp/task
     (let [sent (sp/select! [[:put b :winner] [:put a :loser]])
           received (sp/await receiver)]
       (is (= [[0 true] [1 :winner]] [sent received])))
     (is (false? (sp/post! a :no-receiver)))
     :done)))

(deftest selected-put-claims-a-parked-receiver-choice
  #?(:clj (run-scenario selected-put-to-a-parked-choice nil)
     :cljs (async done (run-scenario selected-put-to-a-parked-choice done))))

(defn- invalid-arm [_]
  (let [m (sp/mailbox {:capacity 1})]
    (sp/post! m :untouched)
    (sp/task
     (let [invalid (try (sp/select! [[:take m] [:take (sp/signal nil)]])
                        (catch #?(:clj Exception :cljs :default) e (:reason (ex-data e))))
           value (sp/take! m)]
       (is (= [:select :untouched] [invalid value])))
     :done)))

(deftest validates-all-arms-before-committing-a-transfer
  #?(:clj (run-scenario invalid-arm nil)
     :cljs (async done (run-scenario invalid-arm done))))

(defn- stale-receiver [w]
  (let [s (sp/signal 0)
        m (sp/mailbox {:capacity 1})
        counts (sp/deferred)
        c (sp/spin
           (if (zero? (iv/get-new (sp/track s)))
             (do (sp/write! s 1)
                 (sp/send-world! w
                                 (fn []
                                   (let [waiter-count #(count (aget ^objects (engine/row-of m) rw/X-WAITERS))
                                         before (waiter-count)]
                                     (sp/offer! m :first)
                                     (sp/deliver! counts [before (waiter-count)]))))
                 (sp/take! m))
             :current))]
    (sp/task
     (let [result (sp/await c)
           sizes (sp/await counts)
           head (sp/take! m)]
       (is (= [:current [1 0] :first] [result sizes head])))
     :done)))

(deftest sending-discards-a-stale-receiver-from-the-index
  #?(:clj (run-scenario stale-receiver nil)
     :cljs (async done (run-scenario stale-receiver done))))

#?(:clj
   (deftest a-refused-choice-does-not-admit-an-alias
     (let [w (sp/world {:slice-ms 0})]
       (try
         (sp/with-world w
           (let [m (sp/mailbox {:capacity 0})
                 waiter (sp/task (sp/take! m))
                 ref (sp/world-ref m)
                 row (engine/row-of m)
                 held #(sp/host-call! w (fn [] (aget ^objects (engine/row-of row) rw/HANDLES)))]
             (sp/release! m)
             (let [alias (sp/resolve-ref w ref)
                   choice (sp/task
                           (try (sp/select! [[:take alias] :invalid])
                                (catch Exception e (:reason (ex-data e)))))]
               (is (= :select (sp/value choice 5000 ::timeout)))
               (is (zero? (held))))
             (sp/cancel-task! waiter)))
         (finally (sp/release-world! w) (sp/await-complete w 5000 ::timeout))))))
