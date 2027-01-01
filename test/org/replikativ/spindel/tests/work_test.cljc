(ns org.replikativ.spindel.tests.work-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.work :as work]))

(defn- run-scenario [scenario done]
  (let [w (sp/world)
        result (sp/with-world w (scenario))]
    #?(:clj (try
              (is (= :done (sp/value result 5000 ::timeout)))
              (finally (sp/release-world! w)))
       :cljs (sp/with-world w
               (sp/value-async (sp/timeout result 5000 ::timeout)
                               (fn [v failed?]
                   ;; cljs.test may start the next test from done itself.
                                 (js/setTimeout
                                  (fn []
                                    (try
                                      (is (not failed?) (pr-str v))
                                      (is (= :done v))
                                      (finally (sp/release-world! w) (done))))
                                  0)))))))

(defn- registered-wait
  ([processor weight registered] (registered-wait processor weight registered identity))
  ([processor weight registered observe]
   (let [op (work/writable-op processor weight)]
     (sp/task
      (sp/await-op (fn [resolve reject]
                     (op (fn [status] (observe status) (resolve status)) reject)
                     (sp/deliver! registered true)))))))

(defn- bounded-drain []
  (sp/task
   (let [gate (sp/deferred)
         started (sp/deferred)
         registered (sp/deferred)
         seen (atom [])
         p (work/start! {:concurrency 1 :max-outstanding 3 :max-bytes 5 :size-of :bytes}
                        (fn [{:keys [job]}]
                          (sp/task
                           (swap! seen conj job)
                           (when (= job :first)
                             (sp/deliver! started true)
                             (sp/await gate))
                           (when (= job :fails) (throw (ex-info "job failed" {}))))))]
     (is (= :accepted (work/offer! p {:job :first :bytes 3})))
     (is (= :accepted (work/offer! p {:job :fails :bytes 1})))
     (is (= :full (work/offer! p {:job :too-many-bytes :bytes 2})))
     (is (= :too-large (work/offer! p {:job :oversize :bytes 6})))
     (is (= :accepted (work/offer! p {:job :last :bytes 0})))
     (is (= :full (work/offer! p {:job :too-many-records :bytes 0})))
     (sp/await started)
     (let [s (work/snapshot p)
           waiting (registered-wait p 3 registered)]
       (is (= [2 1 4 2] ((juxt :queued :running :bytes :full) s)))
       (is (some? (:oldest-queued-ms s)))
       (sp/await registered)
       (sp/deliver! gate nil)
       (let [ready (sp/await waiting)]
         (is (= :ready ready)))
       (is (= :accepted (work/offer! p {:job :refill :bytes 3}))))
     (work/close! p)
     (is (= :closed (work/offer! p {:job :closed :bytes 0})))
     (sp/await (work/completion p))
     (is (= [:first :fails :last :refill] @seen))
     (is (= [:closed 0 0 0 3 1 nil]
            ((juxt :phase :queued :running :bytes :completed :failed :oldest-queued-ms)
             (work/snapshot p))))
     :done)))

(deftest bounded-work-drains-and-refills
  #?(:clj (run-scenario bounded-drain nil)
     :cljs (async done (run-scenario bounded-drain done))))

(defn- cancel-while-running []
  (sp/task
   (let [entered (sp/deferred)
         joined (sp/deferred)
         registered (sp/deferred)
         p (work/start! {:max-outstanding 2 :max-bytes 5 :size-of identity}
                        (fn [_]
                          (sp/task
                             ;; This operation must acknowledge even after cancellation.
                           (sp/external (fn [complete!]
                                          (sp/deliver! entered complete!)
                                          nil)))))]
     (is (= :accepted (work/offer! p 3)))
     (is (= :accepted (work/offer! p 2)))
     (let [complete! (sp/await entered)
           waiter (registered-wait p 1 registered)]
       (sp/await registered)
       (sp/on-joined (work/completion p) #(sp/deliver! joined true))
       (work/cancel! p)
       (let [status (sp/await waiter)] (is (= :closed status)))
       (is (= [0 1 3 1 0]
              ((juxt :queued :running :bytes :discarded :cancelled) (work/snapshot p))))
       (complete! nil)
       (sp/await joined)
       (is (= [:closed 0 0 1 1]
              ((juxt :phase :running :bytes :discarded :cancelled) (work/snapshot p)))))
     :done)))

(deftest cancellation-retains-running-capacity-until-join
  #?(:clj (run-scenario cancel-while-running nil)
     :cljs (async done (run-scenario cancel-while-running done))))

(defn- cancel-capacity-wait []
  (sp/task
   (doseq [order [:cancel :close :refill]]
     (let [gate (sp/deferred)
           registered (sp/deferred)
           joined (sp/deferred)
           p (work/start! {:max-outstanding 1} (fn [_] (sp/task (sp/await gate))))]
       (is (= :accepted (work/offer! p :first)))
       (let [resolved (sp/deferred)
             statuses (atom [])
             waiter (registered-wait p 0 registered
                                     (fn [status]
                                       (swap! statuses conj status)
                                       (sp/deliver! resolved status)))]
         (sp/await registered)
         (sp/on-joined waiter #(sp/deliver! joined true))
         (case order
           :cancel nil
           :close (work/close! p)
           :refill (do (sp/deliver! gate nil) (sp/await resolved)))
         (sp/cancel-task! waiter)
         ;; A cancelled writer joins even if the processor stays full.
         (sp/await joined)
         (when-not (= order :refill) (sp/deliver! gate nil))
         (work/close! p)
         (sp/await (work/completion p))
         (is (= [(if (= order :refill) :ready :closed)] @statuses))
         (is (= 1 (:completed (work/snapshot p)))))))
   :done))

(deftest cancelled-capacity-waiter-joins
  #?(:clj (run-scenario cancel-capacity-wait nil)
     :cljs (async done (run-scenario cancel-capacity-wait done))))

(defn- scope-exits []
  (sp/task
   (let [child (sp/task
                (let [p (work/start! {:max-outstanding 2} identity)]
                  (is (= :accepted (work/offer! p nil)))
                  p))
         p (sp/await child)
         joined (sp/deferred)]
     (sp/on-joined child #(sp/deliver! joined true))
     (sp/await joined)
     (is (= :closed (work/offer! p :outside-scope)))
     (is (= [0 0 0] ((juxt :queued :running :bytes) (work/snapshot p))))
     :done)))

(deftest owner-scope-closes-admission-and-joins-work
  #?(:clj (run-scenario scope-exits nil)
     :cljs (async done (run-scenario scope-exits done))))

(defn- capacity-and-job-errors []
  (sp/task
   (let [borrowed (sp/task :owned-elsewhere)
         p (work/start! {:max-outstanding 3 :max-bytes 2 :size-of (constantly 0)}
                        (fn [job]
                          (case job
                            :borrowed borrowed
                            :throws (throw (ex-info "failed before returning a task" {}))
                            :ok nil)))
         ready (sp/await-op (work/writable-op p 1))
         too-large (sp/await-op (work/writable-op p 3))]
     (is (= :ready ready))
     (is (= :too-large too-large))
     (is (= :accepted (work/offer! p :borrowed)))
     (is (= :accepted (work/offer! p :throws)))
     (is (= :accepted (work/offer! p :ok)))
     (work/close! p)
     (sp/await (work/completion p))
     (let [borrowed-value (sp/await borrowed)]
       (is (= :owned-elsewhere borrowed-value)))
     (is (= [1 2 0] ((juxt :completed :failed :bytes) (work/snapshot p))))
     :done)))

(deftest capacity-waits-and-job-failures
  #?(:clj (run-scenario capacity-and-job-errors nil)
     :cljs (async done (run-scenario capacity-and-job-errors done))))

#?(:clj
   (deftest simultaneous-offers-respect-capacity
     (let [w (sp/world)
           gate (sp/deferred w)
           begin (promise)]
       (try
         (let [p (sp/with-world w
                   (work/start! {:concurrency 4 :max-outstanding 32 :max-bytes 50 :size-of identity}
                                (fn [_] (sp/task (sp/await gate)))))
               producers (doall (for [_ (range 16)]
                                  (future @begin (frequencies (repeatedly 128 #(work/offer! p 2))))))]
           (deliver begin true)
           (let [results (apply merge-with + (map #(deref % 5000 {}) producers))
                 {:keys [queued running bytes]} (work/snapshot p)]
             (is (= {:accepted 25 :full 2023} results))
             (is (= 25 (+ queued running)))
             (is (<= running 4))
             (is (= 50 bytes)))
           (work/close! p)
           (sp/deliver! gate nil)
           (is (true? (sp/await-joined (work/completion p) 5000 false)))
           (is (= [25 0] ((juxt :completed :bytes) (work/snapshot p)))))
         (finally (deliver begin true) (sp/release-world! w))))))

#?(:clj
   (deftest close-wins-before-an-offer-reserves-capacity
     (let [w (sp/world)
           sizing (promise)
           proceed (promise)
           seen (atom [])]
       (try
         (let [p (sp/with-world w
                   (work/start! {:max-outstanding 2 :max-bytes 2
                                 :size-of (fn [job]
                                            (when (= :racing job)
                                              (deliver sizing true)
                                              (deref proceed 5000 nil))
                                            1)}
                                #(swap! seen conj %)))
               offer (future (work/offer! p :racing))]
           (is (= :accepted (work/offer! p :existing)))
           (is (true? (deref sizing 5000 false)))
           (work/close! p)
           (deliver proceed true)
           (is (= :closed (deref offer 5000 ::timeout)))
           (is (true? (sp/await-joined (work/completion p) 5000 false)))
           (is (= [:existing] @seen)))
         (finally (deliver proceed true) (sp/release-world! w))))))

#?(:clj
   (deftest forks-cannot-drive-the-parent-processor
     (let [w (sp/world)]
       (try
         (let [p (sp/with-world w (work/start! {:max-outstanding 1} identity))
               child (sp/fork! w)]
           (try
             (is (sp/fork-local? (work/completion p)))
             (is (= :lineage (sp/with-world child
                               (try (work/offer! p 1)
                                    (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))))
             (is (= :accepted (work/offer! p 2)))
             (work/close! p)
             (is (true? (sp/await-joined (work/completion p) 5000 false)))
             (is (= 1 (:completed (work/snapshot p))))
             (finally (sp/release-world! child))))
         (finally (sp/release-world! w))))))

(defn- latest-joins-before-replacing []
  (sp/task
   (let [started (sp/deferred)
         cancelling (sp/deferred)
         seen (atom [])
         p (work/start! {:policy :latest :max-outstanding 2 :max-bytes 5 :size-of :bytes}
                        (fn [{:keys [id]}]
                          (swap! seen conj id)
                          (when (= :first id)
                            (sp/task
                             (sp/external (fn [complete!]
                                            (sp/deliver! started complete!)
                                            (fn [] (sp/deliver! cancelling true) nil)))))))]
     (is (= :accepted (work/offer! p {:id :first :bytes 3})))
     (let [finish! (sp/await started)]
       (is (= :full (work/offer! p {:id :over-budget :bytes 3})))
       (is (= :accepted (work/offer! p {:id :second :bytes 1})))
       (sp/await cancelling)
       (is (= :accepted (work/offer! p {:id :third :bytes 2})))
       (is (= :full (work/offer! p {:id :refused :bytes 3})))
       (work/close! p)
       (is (= [:first] @seen))
       (is (= [1 1 5 1] ((juxt :running :queued :bytes :discarded) (work/snapshot p))))
       (finish! nil))
     (sp/await (work/completion p))
     (is (= [:first :third] @seen))
     (is (= [3 1 1 1 0] ((juxt :accepted :completed :cancelled :discarded :bytes) (work/snapshot p))))
     :done)))

(deftest latest-holds-capacity-until-physical-join
  #?(:clj (run-scenario latest-joins-before-replacing nil)
     :cljs (async done (run-scenario latest-joins-before-replacing done))))

(defn- policy-limits []
  (sp/task
   (doseq [opts [{:policy :unknown :max-outstanding 2}
                 {:policy :latest :max-outstanding 1}
                 {:policy :latest :max-outstanding 2 :concurrency 2}]]
     (is (= :work (try (work/start! opts identity) nil
                       (catch #?(:clj Throwable :cljs :default) e (:reason (ex-data e)))))))
   (let [seen (atom [])
         p (work/start! {:policy :latest :max-outstanding 8} #(swap! seen conj %))]
     (doseq [v [1 2 3]] (is (= :accepted (work/offer! p v))))
     (work/close! p)
     (is (= :closed (work/offer! p 4)))
     (sp/await (work/completion p))
     (is (= [3] @seen))
     (is (= 2 (:discarded (work/snapshot p)))))
   :done))

(deftest latest-coalesces-before-dispatch
  #?(:clj (run-scenario policy-limits nil)
     :cljs (async done (run-scenario policy-limits done))))
