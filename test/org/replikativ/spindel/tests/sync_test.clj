(ns org.replikativ.spindel.tests.sync-test
  "Mailboxes, semaphores and finalizers on cancellation."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await take! acquire!]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- census [w]
  (let [fr (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG)))))]
    {:tasks (get fr rw/T-TASK 0) :runs (get fr rw/T-RUN 0) :edges (get fr rw/T-EDGE 0)
     :acts (get fr rw/T-ACT 0)}))

(defn- outcome [h]
  (try (let [v (core/value h 100 ::pending)] (if (= ::pending v) [:pending] [:ok v]))
       (catch Exception e [:err e])))

(deftest mailbox-fifo
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [mb (core/mailbox {:capacity 1})
             got (atom [])
             a (task (swap! got conj [:a (take! mb)]))
             b (task (swap! got conj [:b (take! mb)]))]
         (core/post! mb 1)
         (core/post! mb 2)
         (core/post! mb 3)
         (is (= [[:a 1] [:b 2]] @got) "waiters are served in order, one message each")
         (let [c (task (take! mb))]
           (is (= 3 (core/value c)) "a queued message is taken at once"))
         (is (= 0 (:edges (census w)))))))))

(deftest cancelled-waiter-loses-its-place
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [mb (core/mailbox)
             a (task (take! mb))
             b (task (take! mb))]
         (core/cancel-task! a)
         (core/post! mb :m)
         (is (= :m (core/value b)))
         (is (= :err (first (outcome a)))))))))

(deftest semaphore-permits
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/semaphore 1)
             log (atom [])
             t1 (task (acquire! s) (swap! log conj :t1) :t1)
             t2 (task (acquire! s) (swap! log conj :t2) :t2)]
         (is (= [:t1] @log))
         (core/release-permit! s)
         (is (= [:t1 :t2] @log))
         (core/release-permit! s)
         (is (= 1 (aget ^objects (engine/row-of s) rw/X-VALUE))))))))

(deftest finalizer-runs-on-cancel
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             s (core/semaphore 1)
             _ (core/value (task (acquire! s)) 1000 ::timeout)   ; taken: 0 left, max 1 (Z#62)
             log (atom [])
             t (task (try (await d)
                          (swap! log conj :body)
                          (finally (swap! log conj :finally)
                                   (core/release-permit! s))))]
         (core/cancel-task! t)
         (is (= [:finally] @log) "the finally region ran in a cleanup slice")
         (is (= 1 (aget ^objects (engine/row-of s) rw/X-VALUE)) "and could release a shared semaphore")
         (is (= :err (first (outcome t))))
         (is (= 0 (:runs (census w))) "the run retired after its finalizer"))))))

(deftest finalizer-runs-on-normal-exit
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             log (atom [])
             t (task (try (await d) (finally (swap! log conj :finally))))]
         (core/deliver! d 7)
         (is (= 7 (core/value t)))
         (is (= [:finally] @log))
         (is (= 0 (:runs (census w)))))))))

(deftest structured-cancel-runs-child-finalizers
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             log (atom [])
             t (task (let [child (task (try (await d) (finally (swap! log conj :child))))]
                       (await child)))]
         (core/cancel-task! t)
         (is (= [:child] @log))
         (is (= 0 (:runs (census w)))))))))

(defmacro with-cleanup [log & body]
  `(try ~@body (finally (swap! ~log conj :macro-finally))))

(deftest macro-generated-finally-runs-on-cancel
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             log (atom [])
             t (task (with-cleanup log (await d)))]
         (core/cancel-task! t)
         (is (= [:macro-finally] @log) "a finally region from a user macro is registered")
         (is (= 0 (:runs (census w)))))))))

(defn- waiter-on-closed [mk op]
  ;; the source is owned by k's run scope; cancelling k closes it (T16) while
  ;; a task and a computation wait on it
  (let [w (vworld)]
    (core/with-world w
      (let [src (promise) gk (core/deferred)
            k (task (let [x (mk)]
                      (when (= op :acquire) (acquire! x))     ; k holds the only permit
                      (deliver src x)
                      (await gk)))
            x (deref src 1000 nil)
            t (case op
                :take (task (take! x))
                :acquire (task (acquire! x))
                :await (task (await x)))
            c (case op
                :take (spin (try (take! x) (catch Exception e [:caught (ex-data e)])))
                :acquire (spin (try (acquire! x) (catch Exception e [:caught (ex-data e)])))
                :await (spin (try (await x) (catch Exception e [:caught (ex-data e)]))))
            seen (atom [])]
        (core/observe! c (fn [v _] (swap! seen conj v)))
        (core/cancel-task! k)
        (core/value (core/signal 0) 100 nil)
        {:task (let [[tag v] (outcome t)] [tag (if (= :err tag) (ex-data v) v)])
         :comp @seen}))))

(deftest waiters-on-a-closed-source-get-an-error
  ;; Z#53: a closed source without a value wakes its waiters with err ::closed
  (checked
   (doseq [[mk op] [[core/mailbox :take] [#(core/semaphore 1) :acquire] [core/deferred :await]]]
     (testing (name op)
       (let [{:keys [task comp]} (waiter-on-closed mk op)]
         (is (= [:err {:type ::core/closed}] task))
         (is (= [[:caught {:type ::core/closed}]] comp)))))))

(deftest awaiting-an-already-closed-deferred-fails-at-once
  ;; Z#53/D1: a closed deferred without a value is final. A waiter registered
  ;; after the close (task, computation, host read) gets err ::closed at once
  ;; instead of parking on a source that can never be delivered.
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [src (promise) gk (core/deferred)
             k (task (let [x (core/deferred)] (deliver src x) (await gk)))
             x (deref src 1000 nil)]
         (core/cancel-task! k)                      ; closes x (T16)
         (let [t (task (await x))
               seen (atom [])
               c (spin (try (await x) (catch Exception e [:caught (ex-data e)])))]
           (core/observe! c (fn [v _] (swap! seen conj v)))
           (is (= [:err {:type ::core/closed}] (let [[tag v] (outcome t)] [tag (if (= :err tag) (ex-data v) v)])))
           (is (= [[:caught {:type ::core/closed}]] @seen))
           (is (= [:err {:type ::core/closed}] (let [[tag v] (outcome x)] [tag (if (= :err tag) (ex-data v) v)])))
           (is (= 0 (:acts (census w))) "no activation parks on the closed deferred")))))))

(deftest task-observers-receive-completion-and-cancellation
  (checked
   (doseq [cancel? [false true]]
     (testing (if cancel? "cancellation" "completion")
       (core/with-world (vworld)
         (let [gate (core/deferred)
               k (task (await gate))
               seen (atom [])]
           (core/observe! k (fn [v err?] (swap! seen conj [v err?])))
           (is (empty? @seen))
           (if cancel? (core/cancel-task! k) (core/deliver! gate :done))
           (if cancel?
             (let [[[err err?]] @seen]
               (is (= 1 (count @seen)))
               (is (and err? (core/cancelled? err))))
             (is (= [[:done false]] @seen)))))))))

(deftest closing-a-deferred-delivers-only-to-pending-observers
  (checked
   (core/with-world (vworld)
     (let [sources (promise)
           gate (core/deferred)
           k (task (core/with-scope
                     (deliver sources [(core/deferred) (core/deferred) (core/deferred)])
                     (await gate)))
           [pending delivered withdrawn] (deref sources 1000 nil)
           seen (atom [])
           observe (fn [d label]
                     (core/observe! d (fn [v err?]
                                        (swap! seen conj [label (if err? (ex-data v) v) err?]))))
           stop (observe withdrawn :withdrawn)]
       (observe pending :pending)
       (observe delivered :delivered)
       (is (empty? @seen))
       (stop)
       (core/deliver! delivered :value)
       (is (= [[:delivered :value false]] @seen))
       (core/deliver! gate :done)
       (is (= :done (core/value k 1000 ::pending)))
       (is (= [[:delivered :value false] [:pending {:type ::core/closed} true]] @seen))))))

(defn- invalid [t]
  (let [[tag v] (outcome t)] (when (= :err tag) (:reason (ex-data v)))))

(deftest operations-by-source-kind
  ;; Z#54: await on a mailbox takes; track is for signals and cells; other
  ;; reads of a mailbox or semaphore are errors
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [m (core/mailbox) s (core/semaphore 1) d (core/deferred) x (core/signal 1)]
         (testing "await on a mailbox takes, FIFO"
           (let [a (task (await m)) b (task (await m))]
             (core/post! m :one)
             (core/post! m :two)
             (is (= [[:ok :one] [:ok :two]] [(outcome a) (outcome b)]))))
         (testing "await on a semaphore is refused; acquire! still works"
           (is (= :await (invalid (task (await s)))))
           (is (= [:ok :acquired] (outcome (task (acquire! s))))))
         (testing "group awaits with a consuming member are refused"
           (is (= :await-all (invalid (task (core/await-all [d m])))))
           (is (= :await-any (invalid (task (core/await-any [s d]))))))
         (testing "track on a non-signal is refused"
           (is (= :track (invalid (task (track m)))))
           (is (= :track (invalid (task (track d)))))
           (is (= [:ok 1] (outcome (task (iv/get-new (track x)))))))
         (testing "a host read of a mailbox or semaphore is refused"
           (is (thrown-with-msg? Exception #"Z#54" (core/value m 100 nil)))
           (is (thrown-with-msg? Exception #"Z#54" (core/value s 100 nil)))))))))

(deftest consuming-a-closed-source
  ;; Z#57: take/acquire on a closed source consume what is left, then fail
  ;; at once with err ::closed instead of parking forever
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [src (promise) gk (core/deferred)
             k (task (let [m (core/mailbox {:capacity 1}) s (core/semaphore 1)]
                       (core/post! m :left)
                       (deliver src [m s])
                       (await gk)))
             [m s] (deref src 1000 nil)
             closed (fn [t] (let [[tag v] (outcome t)] (when (= :err tag) (= ::core/closed (:type (ex-data v))))))]
         (core/cancel-task! k)                   ; closes the scope's sources (T16)
         (core/value (core/signal 0) 100 nil)
         (is (= [:ok :left] (outcome (task (take! m)))) "a closed mailbox still hands out its backlog")
         (is (closed (task (take! m))) "then fails at once")
         (is (closed (task (await m))) "await on a mailbox is take (Z#54)")
         (is (= [:ok :acquired] (outcome (task (acquire! s)))) "a closed semaphore still hands out its permits")
         (is (closed (task (acquire! s)))))))))
