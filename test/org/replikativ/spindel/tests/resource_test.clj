(ns org.replikativ.spindel.tests.resource-test
  "Resources (T15, T17, T18): offload and timers, and their join on cancel."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await offload sleep]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv])
  (:import [java.util.concurrent CompletableFuture CountDownLatch TimeUnit]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- census [w]
  (let [fr (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG)))))]
    {:runs (get fr rw/T-RUN 0) :res (get fr rw/T-RES 0) :edges (get fr rw/T-EDGE 0)}))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

(deftest offload-returns
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (inc (offload #(+ 1 2))))]
         (is (= 4 (core/value t 5000 ::timeout)))
         (is (wait-until #(zero? (:res (census w)))))
         (is (zero? (:runs (census w)))))))))

(deftest offload-error-propagates
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (offload #(throw (ex-info "boom" {:x 1}))))]
         (is (= {:x 1} (try (core/value t 5000 ::timeout) (catch Exception e (ex-data e))))))))))

(deftest sleep-and-continue
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (sleep 20) :woke)]
         (is (= :woke (core/value t 5000 ::timeout))))))))

(deftest cancel-waits-for-the-offload-to-join
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             release (CompletableFuture.)
             t (task (offload #(do (deliver started true)
                                   (.join (.orTimeout release 15 TimeUnit/SECONDS)))))]
         (try
           (is (true? (deref started 5000 false)) "the worker entered before cancellation")
           (core/cancel-task! t)
           (is (core/cancelled? (try (core/value t 1000 ::timeout) (catch Exception e e))))
           (is (= 1 (:runs (census w))) "the run stays in cleanup until the resource joins")
           (finally (.complete release :late)))
         (is (true? (core/await-joined t 5000 ::timeout)) "then it retires")
         (is (zero? (:res (census w)))))))))

(deftest cancel-interrupts-blocking-offload
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             interrupted (promise)
             gate (CountDownLatch. 1)
             t (task (offload #(do (deliver started true)
                                   (try (.await gate 15 TimeUnit/SECONDS)
                                        (catch InterruptedException _
                                          (deliver interrupted true))))))]
         (try
           (is (true? (deref started 5000 false)) "the worker entered before cancellation")
           (core/cancel-task! t)
           (is (true? (deref interrupted 5000 false)) "cancellation interrupted the worker")
           (finally (.countDown gate)))
         (is (true? (core/await-joined t 5000 ::timeout)) "the interrupted function returned and joined"))))))

(deftest cancel-unschedules-a-timer
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (sleep 60000) :never)]
         (core/cancel-task! t)
         (is (zero? (:runs (census w))))
         (is (zero? (:res (census w)))))))))

(deftest computation-offload
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 2)
             c (spin (let [v (iv/get-new (track x))] (offload #(* v v))))
             seen (atom [])
             u (core/observe! c (fn [v _] (swap! seen conj v)))]
         (is (wait-until #(= [4] @seen)))
         (core/write! x 3)
         (is (wait-until #(= [4 9] @seen)))
         (u))))))

(defn- reg-size [w] (count (aget ^objects w rw/W-REG)))

(deftest finalizers-act-after-release
  ;; Z#56: a cleanup slice of a released world may still deliver (Z#40)
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d (core/deferred) d2 (core/deferred) ran (atom nil)
             _ (task (try (await d) (finally (core/deliver! d2 :from-finally) (reset! ran :done))))]
         (core/value (core/signal 0) 100 nil)
         (let [left (core/release-world! w)]
           (is (wait-until #(= :done @ran)) "the finalizer ran to its end")
           (is (wait-until #(zero? (left))))))))))

(deftest offload-joins-after-release
  ;; Z#56: an offload running at release completes into the released world,
  ;; joins, and its run retires
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             release (CompletableFuture.)
             _ (task (offload #(do (deliver started true)
                                   (.join (.orTimeout release 15 TimeUnit/SECONDS)))))]
         (let [left (try
                      (is (true? (deref started 5000 false)) "the worker entered before release")
                      (let [left (core/release-world! w)]
                        (is (pos? (left)) "the offload is outstanding")
                        left)
                      (finally (.complete release :done)))]
           (is (true? (core/await-complete w 5000 ::timeout)))
           (is (zero? (left)) "no rows left once the offload returned")
           (is (= 1 (reg-size w)) "only the root scope")))))))
