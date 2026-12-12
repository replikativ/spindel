(ns org.replikativ.spindel.tests.offer-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.core :as sp]
            #?(:clj [org.replikativ.spindel.impl.engine :as engine]
               :cljs [org.replikativ.spindel.impl.host :as host])
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- with-manual-world [inline? f]
  (let [queued (atom [])
        schedule #(swap! queued conj %)
        pump (fn []
               (loop []
                 (let [[before _] (swap-vals! queued #(if (seq %) (subvec % 1) %))]
                   (when-let [run (first before)]
                     #?(:clj (.run ^Runnable run) :cljs (run))
                     (recur)))))
        run (fn []
              (let [opts {:inline? inline? :slice-ms 0 :verify-rows? true}
                    opts #?(:clj (assoc opts :executor (reify java.util.concurrent.Executor
                                                         (execute [_ r] (schedule r))))
                            :cljs opts)
                    w (verify/check-rule-r! (sp/world opts))]
                (try (f w pump)
                     (finally (sp/release-world! w) (pump)))))]
    #?(:clj (run)
       :cljs (with-redefs [host/execute-surely! (fn [_ task] (schedule task))] (run)))))

(deftest offers-report-acceptance-full-and-closed
  (with-manual-world
    true
    (fn [w _pump]
      (let [m (sp/mailbox w {:capacity 1})]
        (is (= :accepted (sp/offer! m nil)))
        (is (= :full (sp/offer! m :late)))
        (is (true? (sp/close! m)))
        (is (= :closed (sp/offer! m :after-close)))))))

(deftest busy-offer-enqueues-nothing-and-cannot-overtake-ingress
  (with-manual-world
    true
    (fn [w pump]
      (let [m (sp/mailbox w {:capacity 1})
            first-status (atom nil)]
        (sp/send-world! w #(reset! first-status (sp/offer! m :first)))
        (is (= :busy (sp/offer! m :unsubmitted)))
        (pump)
        (is (= :accepted @first-status))
        (let [result (atom nil)
              task (sp/with-world w (sp/task (sp/take! m)))]
          (sp/value-async task (fn [v failed?] (reset! result [v failed?])))
          (pump)
          (is (= [:first false] @result)))
        (is (= :accepted (sp/offer! m :after-drain)))))))

(deftest submitted-offers-settle-once-outside-the-gate
  (with-manual-world
    false
    (fn [w pump]
      (let [m (sp/mailbox w {:capacity 1})
            _ (is (= :busy (sp/offer! m :not-submitted)))
            put (sp/submit! m nil)
            full (sp/submit! m :full)
            seen (atom [])
            observe (fn [tag] (fn [status failed?]
                                (swap! seen conj [tag status failed? (sp/processing-world)])))]
        (is (= [:pending :pending] [@put @full]))
        (is (identical? put (sp/on-receipt put (observe :early))))
        (pump)
        (is (= [:accepted :full] [@put @full]))
        (sp/on-receipt put (observe :late))
        (sp/send-world! w #(sp/on-receipt full (observe :already-settled-under-gate)))
        (pump)
        (is (= [[:early :accepted false nil]
                [:late :accepted false nil]
                [:already-settled-under-gate :full false nil]]
               @seen))
        (pump)
        (is (= 3 (count @seen)))))))

(deftest queued-receipts-distinguish-source-close-and-world-release
  (with-manual-world
    false
    (fn [w pump]
      (let [m (sp/mailbox w)
            other (sp/mailbox w)]
        (pump)
        (sp/close! m)
        (let [closed (sp/submit! m :after-close)]
          (sp/release-world! w)
          (let [released (sp/submit! other :after-release)]
            (is (= [:pending :pending] [@closed @released]))
            (pump)
            (is (= [:closed :released] [@closed @released]))
            (is (sp/complete? w))))))))

#?(:clj
   (deftest a-contended-gate-returns-busy-and-a-submission-gets-a-receipt
     (let [w (sp/world {:slice-ms 0})
           m (sp/mailbox w {:capacity 1})
           entered (promise)
           unblock (promise)
           done (promise)
           holder (future (sp/host-call! w
                                         (fn []
                                           (deliver entered true)
                                           (deref unblock 5000 ::timeout))))]
       (try
         (is (true? (deref entered 5000 ::timeout)))
         (is (= :busy (sp/offer! m :unsubmitted)))
         (let [receipt (sp/submit! m :submitted)]
           (is (= :pending @receipt))
           (sp/on-receipt receipt (fn [v failed?] (deliver done [v failed? (sp/processing-world)])))
           (deliver unblock true)
           (is (true? (deref holder 5000 ::timeout)))
           (is (= [:accepted false nil] (deref done 5000 ::timeout)))
           (is (= :submitted (sp/value (sp/with-world w (sp/task (sp/take! m))) 5000 ::timeout))))
         (finally
           (deliver unblock true)
           (sp/release-world! w)
           (sp/await-complete w 5000 ::timeout))))))

#?(:clj
   (deftest a-handoff-error-after-enqueue-leaves-the-decision-with-the-item
     (let [executor (reify java.util.concurrent.Executor
                      (execute [_ r] (.run ^Runnable r)))
           w (sp/world {:executor executor :slice-ms 0})
           m (sp/mailbox w)
           done (promise)
           reported (atom [])]
       (try
         (with-redefs [engine/report! (fn [what error] (swap! reported conj [what error]))]
           (let [receipt (sp/submit! m :accepted-by-the-fallback)]
             (sp/on-receipt receipt (fn [status failed?] (deliver done [status failed?])))
             (is (= [:accepted false] (deref done 5000 ::timeout)))
             (is (= :accepted @receipt))
             (is (= [["send receipt handoff" :executor]]
                    (mapv (fn [[what error]] [what (:reason (ex-data error))]) @reported)))))
         (finally
           (sp/release-world! w)
           (sp/await-complete w 5000 ::timeout))))))
