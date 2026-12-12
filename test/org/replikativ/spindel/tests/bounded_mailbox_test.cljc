(ns org.replikativ.spindel.tests.bounded-mailbox-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as sp]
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

(defn- bounded-fifo [_]
  (let [m (sp/mailbox {:capacity 1})]
    (is (true? (sp/post! m :initial)))
    (let [first-put (sp/task (sp/put! m false))
          cancelled (sp/task (sp/put! m :cancelled))
          last-put (sp/task (sp/put! m nil))]
      (is (false? (sp/post! m :overflow)))
      (sp/cancel-task! cancelled)
      (sp/task
       (let [a (sp/take! m)]
         (is (= :initial a))
         (is (false? (sp/post! m :cannot-barge))))
       (let [ok (sp/await first-put)
             b (sp/await m)
             last-ok (sp/await last-put)
             c (sp/take! m)]
         (is (= [true false true nil] [ok b last-ok c])))
       (is (true? (sp/post! m :refilled)))
       (let [v (sp/take! m)] (is (= :refilled v)))
       :done))))

(deftest bounded-mailbox-fifo
  #?(:clj (run-scenario bounded-fifo nil)
     :cljs (async done (run-scenario bounded-fifo done))))

(defn- rendezvous [w]
  (let [m (sp/mailbox w {:capacity 0})
        n (sp/mailbox w {:capacity 0})]
    (is (false? (sp/post! m :no-receiver)))
    (let [sender (sp/task (sp/put! m nil))
          taker (sp/task (sp/take! n))]
      (is (false? (sp/post! m :only-a-sender)))
      (is (true? (sp/post! n :host)))
      (sp/task
       (let [x (sp/take! m)
             ok (sp/await sender)
             from-host (sp/await taker)]
         (is (= [nil true :host] [x ok from-host])))
       (let [t (sp/task (sp/take! m))
             ok (sp/put! m :from-task)
             v (sp/await t)]
         (is (= [true :from-task] [ok v])))
       (is (false? (sp/post! m :still-no-receiver)))
       :done))))

(deftest zero-capacity-rendezvous
  #?(:clj (run-scenario rendezvous nil)
     :cljs (async done (run-scenario rendezvous done))))

(defn- close-and-drain [_]
  (let [m (sp/mailbox {:capacity 1})
        empty (sp/mailbox {:capacity 0})]
    (is (true? (sp/post! m :buffered)))
    (let [waiting (sp/task (sp/put! m :pending))
          taker (sp/task (try (sp/take! empty)
                              (catch #?(:clj Exception :cljs :default) e (:type (ex-data e)))))]
      (is (true? (sp/close! m)))
      (is (true? (sp/close! empty)))
      (is (false? (sp/close! m)))
      (is (false? (sp/post! m :late)))
      (sp/task
       (let [pending (sp/await waiting)
             late (sp/put! m :late)
             buffered (sp/take! m)
             drained (try (sp/take! m)
                          (catch #?(:clj Exception :cljs :default) e (:type (ex-data e))))
             empty-result (sp/await taker)]
         (is (= [false false :buffered ::sp/closed ::sp/closed]
                [pending late buffered drained empty-result])))
       :done))))

(deftest close-rejects-puts-and-drains-buffer
  #?(:clj (run-scenario close-and-drain nil)
     :cljs (async done (run-scenario close-and-drain done))))

(defn- drain-child [child m sender]
  (sp/with-world child
    (let [cm (sp/in-world child m)
          cs (sp/in-world child sender)]
      (sp/task [(sp/take! cm) (sp/await cs) (sp/take! cm)]))))

(defn- fork-with-pending-put [w]
  (let [m (sp/mailbox {:capacity 1})
        _ (is (true? (sp/post! m :initial)))
        local (sp/task-with {:fork-local? true} (sp/put! m :fork-local))
        sender (sp/task (sp/put! m :inherited))
        child (sp/fork! w)
        child-result (drain-child child m sender)]
    (sp/task
     (let [received (sp/await-op
                     (fn [resolve reject]
                       (sp/value-async child-result
                                       (fn [v failed?] ((if failed? reject resolve) v)))))]
       (is (= [:initial true :inherited] received)))
     (sp/cancel-task! local)
     (sp/cancel-task! sender)
     (let [result (try (sp/await sender)
                       (catch #?(:clj Exception :cljs :default) e (:type (ex-data e))))
           initial (sp/take! m)
           offered (sp/post! m :parent)
           parent (sp/take! m)]
       (is (= [::sp/cancelled :initial true :parent] [result initial offered parent])))
     :done)))

(deftest fork-isolates-pending-put
  #?(:clj (run-scenario fork-with-pending-put nil)
     :cljs (async done (run-scenario fork-with-pending-put done))))

(defn- observed-buffer [w]
  (let [m (sp/mailbox {:capacity 1})
        _ (sp/post! m nil)
        seen (atom nil)
        stop (sp/observe! m (fn [v err?] (reset! seen [v err?])))
        _ (stop)
        [snapshot failed?] @seen
        child (sp/fork! w)]
    (is (vector? snapshot))
    (is (= [[nil] false] [snapshot failed?]))
    (is (= :full (sp/offer! (sp/in-world child m) :extra)))
    (sp/release-world! child)
    (sp/task
     (let [v (sp/take! m)]
       (is (nil? v))
       (is (= :accepted (sp/offer! m :replacement)))
       (is (= [nil] snapshot)))
     :done)))

(deftest mailbox-observers-receive-an-immutable-snapshot
  #?(:clj (run-scenario observed-buffer nil)
     :cljs (async done (run-scenario observed-buffer done))))

(defn- diff-buffer [w]
  (let [m (sp/mailbox {:capacity 3})
        _ (sp/post! m nil)
        child (sp/fork! w {:mergeable? true})]
    (try
      (sp/with-world child
        (let [cm (sp/in-world child m)
              _ (sp/post! cm :child)
              {:keys [base value] :as snapshot} (get (sp/diff child) cm)
              grandchild (sp/fork! child)]
          (try
            (is (and (vector? base) (vector? value)))
            (is (= {:base [nil] :value [nil :child]} snapshot))
            (is (true? (sp/post! cm :later)))
            (is (true? (sp/post! (sp/in-world grandchild cm) :other)))
            (is (= {:base [nil] :value [nil :child]} snapshot))
            (is (= {:base [nil] :value [nil :child :later]} (get (sp/diff child) cm)))
            (finally (sp/release-world! grandchild)))))
      (finally (sp/release-world! child)))
    (sp/task :done)))

(deftest mailbox-diffs-preserve-fork-time-and-current-snapshots
  #?(:clj (run-scenario diff-buffer nil)
     :cljs (async done (run-scenario diff-buffer done))))
