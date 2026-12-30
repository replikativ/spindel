(ns org.replikativ.spindel.tests.dispatch-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.dispatch :as d])
  (:import [java.util.concurrent CountDownLatch Executor LinkedBlockingQueue
            RejectedExecutionException TimeUnit]))

;; All reachable queues of three accounts, four reusable tickets and
;; at most one submission selected but not yet started. Exercise the
;; dispatcher's own transitions against the premise of dispatch-by-rank.
(defn- ranks [{:keys [ring lines]}]
  (into {} (for [[ahead a] (map-indexed vector ring)
                 [older ticket] (map-indexed vector (lines a))]
             [ticket [older ahead]])))

(defn- successors [{:keys [ring lines starting] :as q}]
  (let [before (ranks q)
        arrivals (for [a [:a :b :c] t (range 4)
                       :when (and (not= t starting) (not (contains? before t)))]
                   (let [n (#'d/admit q a t)
                         after (ranks n)]
                     (assert (= before (dissoc after t)))
                     (assert (= [(count (lines a)) (count (take-while #(not= a %) ring))]
                                (after t)))
                     n))]
    (assert (= (count ring) (count lines) (count (set ring))))
    (assert (= (set ring) (set (keys lines))))
    (assert (every? seq (vals lines)))
    (assert (= (count before) (reduce + (map count (vals lines)))))
    (assert (not (contains? before starting)))
    (cond
      starting (conj arrivals (dissoc q :starting))
      (seq ring)
      (let [[t n] (#'d/select-one q) after (ranks n)]
        (assert (= [0 0] (before t)))
        (assert (= (set (keys (dissoc before t))) (set (keys after))))
        (doseq [[k rank] after]
          (assert (neg? (compare rank (before k)))))
        (conj arrivals (assoc n :starting t)))
      :else arrivals)))

(deftest service-rank
  (loop [seen #{@#'d/empty-q} todo [@#'d/empty-q] edges 0]
    (if-let [s (peek todo)]
      (let [out (vec (successors s)) unseen (remove seen out)]
        (recur (into seen unseen) (into (pop todo) unseen) (+ edges (count out))))
      (is (= [2321 5500] [(count seen) edges])))))

(deftest a-burst-cannot-overtake-the-next-account
  ;; Hold the worker before it acknowledges entry. Step through the
  ;; wrappers in order, including after close, with no timing assumptions.
  (let [q (LinkedBlockingQueue.)
        backend (reify Executor (execute [_ r] (.add q r)))
        dispatcher (#'d/open-dispatcher backend)
        bulk (d/account dispatcher) quiet (d/account dispatcher)
        seen (atom [])
        submit (fn [^Executor ex k] (.execute ex #(swap! seen conj k)))
        take! #(or (.poll q 5 TimeUnit/SECONDS) (throw (Exception. "No selection")))]
    (try
      (submit bulk :busy)
      (let [first-item (take!)]
        (dotimes [i 1000] (submit bulk i))
        (submit quiet :reply)
        (.close dispatcher)
        (is (thrown? RejectedExecutionException (submit quiet :late)))
        (is (.isEmpty q))
        (.run ^Runnable first-item)
        (dotimes [_ 1001] (.run ^Runnable (take!)))
        (is (= (concat [:busy 0 :reply] (range 1 1000)) @seen)))
      (finally (.close dispatcher)))))

(deftest worker-entry-does-not-wait-for-completion
  (with-open [dispatcher (d/dispatcher)]
    (let [ex (d/account dispatcher)
          submissions (atom 0)
          counted (reify Executor
                    (execute [_ r] (swap! submissions inc) (.execute ^Executor ex r)))
          parent (sp/world {:executor counted :inline? false :budget 1})
          result (promise)]
      (try
        (let [child (sp/fork! parent)
              before @submissions]
          (.execute ^Executor ex #(deliver result (sp/host-call! child (fn [] :running))))
          (is (= :running (deref result 5000 :timeout)))
          (is (< before @submissions) "the fork inherits the executor")
          (sp/release-world! child)
          (is (true? (sp/await-complete child 5000 false))))
        (finally (sp/release-world! parent)
                 (is (true? (sp/await-complete parent 5000 false))))))))

(deftest a-rejection-after-enqueue-cannot-run-work-twice
  (let [late (promise) ran (promise) n (atom 0)
        ex (reify Executor
             (execute [_ r] (deliver late r) (throw (RejectedExecutionException.))))]
    (with-open [dispatcher (#'d/open-dispatcher ex)]
      (let [a (d/account dispatcher)]
        (is (thrown? NullPointerException (.execute ^Executor a nil)))
        (.execute ^Executor a #(deliver ran (swap! n inc)))
        (is (= 1 (deref ran 5000 :timeout)))
        (when-let [r (deref late 5000 nil)] (.run ^Runnable r))
        (is (= 1 @n))))))

(deftest concurrent-handoffs
  (with-open [dispatcher (d/dispatcher)]
    (let [a (d/account dispatcher)
          worlds (mapv #(sp/world {:executor % :inline? false :budget 1})
                       [a (d/account dispatcher) a])
          seen (atom {}) done (CountDownLatch. 600)]
      (try
        (let [senders (mapv (fn [i]
                              (future
                                (dotimes [j 100]
                                  (sp/send-world! (nth worlds (mod i 3))
                                                  #(do (swap! seen update i (fnil conj []) j)
                                                       (.countDown done))))))
                            (range 6))]
          (doseq [s senders] (is (nil? (deref s 5000 :timeout))))
          (is (.await done 5 TimeUnit/SECONDS))
          (is (= (zipmap (range 6) (repeat (vec (range 100)))) @seen)))
        (finally
          (run! sp/release-world! worlds)
          (doseq [w worlds] (is (true? (sp/await-complete w 5000 false)))))))))
