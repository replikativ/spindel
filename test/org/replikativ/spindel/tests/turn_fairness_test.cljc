(ns org.replikativ.spindel.tests.turn-fairness-test
  "H2 under continuous contention. Drive real turns, including handoffs,
   with no reliance on the relative speeds of a producer and a drainer."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.incremental.interval :as iv]
            #?(:cljs [org.replikativ.spindel.impl.host :as hs])))

(defn- controlled [budget f]
  (let [q #?(:clj (java.util.concurrent.LinkedBlockingQueue.) :cljs (array))
        tick #?(:clj #(when-let [r (.poll q)] (.run ^Runnable r))
                :cljs #(when-let [r (.shift q)] (r)))
        drive (fn [n] (dotimes [_ n] (tick)))
        run (fn []
              (let [w (sp/world {:inline? false :budget budget :slice-ms 0
                                 #?@(:clj [:executor (reify java.util.concurrent.Executor
                                                       (execute [_ r] (.add q r)))])})]
                (try
                  (f w drive)
                  (finally
                    (sp/release-world! w)
                    (drive 128)
                    ;; A child may acknowledge its owner asynchronously.
                    #?(:clj (loop [left 100]
                              (when (and (pos? left) (not (sp/complete? w)))
                                (when-let [r (.poll q 25 java.util.concurrent.TimeUnit/MILLISECONDS)]
                                  (.run ^Runnable r))
                                (recur (dec left)))))
                    (is (sp/complete? w))))))]
    #?(:clj (run) :cljs (with-redefs [hs/macrotask! #(.push q %)] (run)))))

(deftest a-host-item-that-reposts-cannot-starve-internal-work
  (doseq [budget [1 2 5]]
    (controlled
     budget
     (fn [w drive]
       (let [seen (atom [])
             posts (atom 0)
             s (sp/signal w 0)
             c (sp/with-world w (sp/spin (iv/get-new (sp/track s))))]
         (sp/observe! c (fn [v _] (swap! seen conj v)))
         (drive 12)
         (is (= [0] @seen))
         (letfn [(post []
                   (when (< (swap! posts inc) 64)
                     (sp/send-world! w post)))]
           (sp/with-world w (sp/task (sp/write! s 1)))
           (sp/send-world! w post)
           (drive (quot 30 budget))
           (is (< 1 @posts 64))
           (is (= [0 1] @seen))
           (drive 80)
           (is (= 64 @posts))))))))

(deftest a-start-backlog-cannot-starve-resumes-or-dispatch
  (controlled
   1
   (fn [w drive]
     (let [d (sp/deferred w)
           s (sp/signal w 0)
           resumed (atom nil)
           seen (atom [])
           starts (atom 0)
           c (sp/with-world w (sp/spin (iv/get-new (sp/track s))))]
       (sp/observe! c (fn [v _] (swap! seen conj v)))
       (sp/with-world w (sp/task (reset! resumed (sp/await d))))
       (drive 16)
       (sp/send-world! w (fn []
                           (dotimes [_ 32]
                             (sp/with-world w (sp/task (swap! starts inc))))
                           (sp/deliver! d :done)
                           (sp/write! s 1)))
       (drive 12)
       (is (< 0 @starts 32))
       (is (= :done @resumed))
       (is (= [0 1] @seen))
       (drive 64)
       (is (= 32 @starts))))))

(deftest a-reservation-orders-service-without-pinning-a-task
  (doseq [budget [1 2]
          [op before after] [[:cancel [] [0]] [:release [] [0]]
                             [:write [1] [0]] [:fork [0 0] [0]]]
          queued? [true false]]
    (testing (str [budget op queued?])
      (controlled
       budget
       (fn [w drive]
         (let [s (sp/signal w 0)
               _ (drive 4)
               seen (atom [])
               child (atom nil)
               t (sp/with-world w (sp/task (let [v (iv/get-new (sp/track s))]
                                             (swap! seen conj v) :done)))
               action (fn []
                        (case op
                          :cancel (sp/cancel-task! t)
                          :release (sp/release-world! w)
                          :write (sp/write! s 1)
                          :fork (sp/send-world! w #(reset! child (sp/fork! w)))))]
           (try
             (sp/send-world! w (fn []))
             (when queued? (action))
             ;; Creation and the competing no-op have committed. The next
             ;; drainer will service the prefix ahead of the reservation.
             (drive (quot 2 budget))
             (when-not queued? (action))
             (drive 24)
             (when (= op :fork) (is (some? @child)))
             (is (= (if queued? before after) @seen))
             (finally (when-let [c @child] (sp/release-world! c))))))))))
