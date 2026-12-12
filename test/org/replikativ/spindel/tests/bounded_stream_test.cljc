(ns org.replikativ.spindel.tests.bounded-stream-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.incremental.interval :as iv]
            #?(:clj [org.replikativ.spindel.testing.gate :refer [with-held-gate]])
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

(defn- read-now [p]
  #?(:clj (sp/value p 2000 ::timeout)
     :cljs (let [a (atom ::pending)]
             (sp/value-async p (fn [v err?] (reset! a (if err? ::error v))))
             @a)))

(defn- automatic-credit [_]
  (let [s (sp/stream {:id :same-name :capacity 2})
        other (sp/stream {:id :same-name :capacity 1})
        head (sp/position s)
        foreign (sp/position other)
        _ (is (= :accepted (sp/offer! other :untouched)))
        _ (is (= :accepted (sp/offer! s nil)))
        _ (is (= :accepted (sp/offer! s :second)))
        a (sp/task (sp/append! s :third))
        cancelled (sp/task (sp/append! s :cancelled))
        b (sp/task (sp/append! s :fourth))]
    (sp/cancel-task! cancelled)
    (sp/task
     (let [[v tail] (sp/await-any [head foreign])
           ok (sp/await a)
           [replay _] (sp/await head)]
       (is (= [nil true nil] [v ok replay]))
       (is (= :full (sp/offer! other :loser)))
       (is (= 3 (second (sp/position-id (sp/position s)))))
       (is (= :full (sp/offer! s :cannot-barge)))
       (let [[v2 next] (sp/await tail)
             ok (sp/await b)
             [third fourth-pos] (sp/await next)
             [fourth end] (sp/await fourth-pos)]
         (is (= [:second true :third :fourth] [v2 ok third fourth]))
         (is (true? (sp/close! s)))
         (is (nil? (sp/await end)))))
     :done)))

(deftest only-a-successful-read-advances-the-prefix
  #?(:clj (run-scenario automatic-credit nil)
     :cljs (async done (run-scenario automatic-credit done))))

(defn- parked-read [w]
  (let [s (sp/stream {:capacity 1})
        head (sp/position s)
        t (sp/task (sp/await head))]
    (sp/host-call! w
                   (fn []
                     (is (= :accepted (sp/offer! s :first)))
                     (is (= :accepted (sp/offer! s :second)))))
    (sp/task
     (let [[v p] (sp/await t)
           [v2 _] (sp/await p)]
       (is (= [:first :second] [v v2])))
     :done)))

(deftest a-waiting-reader-releases-capacity-on-delivery
  #?(:clj (run-scenario parked-read nil)
     :cljs (async done (run-scenario parked-read done))))

(defn- fork-credit [w]
  (let [s (sp/stream {:capacity 1})
        head (sp/position s)
        _ (sp/offer! s :first)
        writer (sp/task (sp/append! s :pending))
        child (sp/fork! w)
        child-result (sp/with-world child
                       (let [s (sp/in-world child s)
                             head (sp/in-world child head)
                             writer (sp/in-world child writer)]
                         (sp/task
                          (let [[_ tail] (sp/await head)]
                            (sp/await writer)
                            (first (sp/await tail))))))]
    (sp/task
     (let [received (sp/await-op
                     (fn [ok err]
                       (sp/value-async child-result (fn [v failed?] ((if failed? err ok) v)))))]
       (is (= :pending received))
       (is (= :full (sp/offer! s :still-full)))
       (is (true? (sp/close! s)))
       (is (false? (sp/await writer)))
       (let [[first-value tail] (sp/await head)]
         (is (= :first first-value))
         (is (nil? (sp/await tail)))))
     :done)))

(deftest read-prefix-and-parked-writers-are-local-to-a-fork
  #?(:clj (run-scenario fork-credit nil)
     :cljs (async done (run-scenario fork-credit done))))

(defn- owner-closes [_]
  (let [published (sp/deferred)
        keep-open (sp/deferred)
        owner (sp/task
               (sp/deliver! published (sp/stream {:capacity 1}))
               (sp/await keep-open))]
    (sp/task
     (let [s (sp/await published)
           head (sp/position s)]
       (is (= :accepted (sp/offer! s :accepted)))
       (let [writer (sp/task (sp/append! s :parked))]
         (is (= :full (sp/offer! s :still-full)))
         (sp/deliver! keep-open true)
         (is (true? (sp/await owner)))
         (is (false? (sp/await writer)))
         (let [[v next] (sp/await head)]
           (is (= :accepted v))
           (is (nil? (sp/await next))))))
     :done)))

(deftest closing-the-creating-scope-settles-parked-appends
  #?(:clj (run-scenario owner-closes nil)
     :cljs (async done (run-scenario owner-closes done))))

(defn- released-producer [_]
  (let [published (sp/deferred)
        finish (sp/deferred)
        owner (sp/task
               (let [s (sp/stream)
                     head (sp/position s)]
                 (sp/append! s :first)
                 (sp/deliver! published head)
                 (sp/release! s)
                 (sp/await finish)))]
    (sp/task
     (let [head (sp/await published)
           [v tail] (sp/await head)]
       (is (= :first v))
       (sp/deliver! finish :finished)
       (let [result (sp/await owner)
             end (sp/await tail)]
         (is (= :finished result))
         (is (nil? end))))
     :done)))

(deftest releasing-the-producer-preserves-the-tail-for-scope-close
  #?(:clj (run-scenario released-producer nil)
     :cljs (async done (run-scenario released-producer done))))

(defn- diff-positions [w]
  (let [stream (sp/stream {:capacity 1})
        head (sp/position stream)
        child (sp/fork! w {:mergeable? true})]
    (try
      (sp/with-world child
        (let [s (sp/in-world child stream)
              _ (sp/offer! s :child)
              {:keys [base value]} (get (sp/diff child) s)]
          (is (= (sp/in-world child head) base))
          (is (= (sp/position s) value))
          (sp/release! base)
          (sp/release! value)
          (is (= :child (first (read-now (sp/in-world child head)))))
          (is (= :accepted (sp/offer! s :later)))
          (is (true? (sp/close! s)))))
      (finally (sp/release-world! child)))
    (sp/task
     (let [ok (sp/append! stream :parent)] (is (true? ok)))
     (let [[v _] (sp/await head)] (is (= :parent v)))
     :done)))

(deftest releasing-diff-positions-preserves-engine-owned-tails
  #?(:clj (run-scenario diff-positions nil)
     :cljs (async done (run-scenario diff-positions done))))

(defn- read-only-diff [w]
  (let [stream (sp/stream {:capacity 1})
        head (sp/position stream)
        _ (sp/offer! stream :first)
        signal (sp/signal 0)
        child (sp/fork! w {:mergeable? true})]
    (try
      (sp/with-world child
        (let [s (sp/in-world child stream)
              tail (sp/position s)]
          (is (empty? (sp/diff child)))
          (is (= :first (first (read-now (sp/in-world child head)))))
          (let [d (get (sp/diff child) s)]
            (is (= [0 1] [(:base-read d) (:read d)]))
            (is (and (= tail (:base d)) (= tail (:value d)))))
          (sp/write! (sp/in-world child signal) 1)
          (sp/seal! child)))
      (is (false? (sp/merge! w child)))
      (is (= :full (sp/offer! stream :second)))
      (finally (sp/release-world! child)))
    (sp/task
     (let [v (sp/await (sp/spin (iv/get-new (sp/track signal))))] (is (= 0 v)))
     :done)))

(deftest read-prefix-is-an-inherited-stream-change
  #?(:clj (run-scenario read-only-diff nil)
     :cljs (async done (run-scenario read-only-diff done))))

(defn- bounded-fold [_]
  (let [s (sp/stream {:capacity 2})
        sum (sp/reduce + 0 (sp/position s))
        writer (sp/task
                (loop [n 0]
                  (if (< n 128)
                    (when (sp/append! s n) (recur (inc n)))
                    (sp/close! s))))]
    (sp/task
     (let [result (sp/await sum)
           closed (sp/await writer)
           replay (sp/await sum)]
       (is (true? closed))
       (is (= (reduce + (range 128)) result replay)))
     :done)))

(deftest a-lazy-fold-drives-a-bounded-producer-through-close
  #?(:clj (run-scenario bounded-fold nil)
     :cljs (async done (run-scenario bounded-fold done))))

(defn- coordinated [w]
  (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
        p (sp/position s)
        a (sp/subscribe s)
        b (sp/subscribe s)]
    (is (= (sp/position-id p) (sp/position-id a) (sp/position-id b)))
    (is (= :accepted (sp/host-call! w #(sp/offer! s 1))))
    (is (= 1 (first (read-now p))))
    (is (= :full (sp/host-call! w #(sp/offer! s 2))))
    (let [writer (sp/task (sp/append! s 2))]
      (sp/task
       (let [[x a1] (sp/await a)
             [y _] (sp/await a)]
         (is (= 1 x y))
         (is (not (sp/ready? a1)))
         (let [[z b1] (sp/await b) ok (sp/await writer)]
           (is (= 1 z))
           (is (true? ok))
           (let [[v a2] (sp/await a1)]
             (is (= 2 v))
             (is (= :full (sp/offer! s 3)))
             (is (true? (sp/unsubscribe! b1)))
             (is (false? (sp/unsubscribe! b)))
             (is (= :accepted (sp/offer! s 3)))
             (sp/close! s)
             (let [[b2 end] (sp/await b1)
                   last-b (sp/await end)
                   [a3 end-a] (sp/await a2)
                   last-a (sp/await end-a)]
               (is (= 2 b2))
               (is (= 3 a3))
               (is (nil? last-a))
               (is (nil? last-b))))))
       :done))))

(deftest slowest-subscription-sets-credit
  #?(:clj (run-scenario coordinated nil)
     :cljs (async done (run-scenario coordinated done))))

(defn- scoped-sub [_]
  (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
        a (sp/subscribe s)
        gate (sp/deferred)
        started (sp/deferred)
        owner (sp/task (sp/subscribe s) (sp/deliver! started true) (sp/await gate))]
    (sp/task
     (sp/await started)
     (sp/append! s :one)
     (sp/await a)
     (is (= :full (sp/offer! s :two)))
     (let [sender (sp/task (sp/append! s :two))]
       (sp/cancel-task! owner)
       (let [v (sp/await sender)] (is (true? v))))
     :done)))

(deftest scope-retirement-releases-parked-writer
  #?(:clj (run-scenario scoped-sub nil)
     :cljs (async done (run-scenario scoped-sub done))))

(defn- fork-sub [w]
  (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
        a (sp/subscribe s)
        b (sp/subscribe s)
        _ (sp/host-call! w #(sp/offer! s :before))
        c (sp/fork! w)]
    (try
      (sp/with-world c
        (is (true? (sp/unsubscribe! (sp/in-world c b))))
        (let [[v next] (read-now (sp/in-world c a))]
          (is (= :before v))
          (is (= :accepted (sp/host-call! c #(sp/offer! (sp/in-world c s) :child))))
          (is (= :child (first (read-now next))))))
      (finally (sp/release-world! c)))
    (read-now a)
    (is (= :full (sp/host-call! w #(sp/offer! s :parent))))
    (let [[_ tail] (read-now b)]
      (is (= :accepted (sp/host-call! w #(sp/offer! s :parent))))
      (is (= :parent (first (read-now tail)))))
    (sp/task :done)))

(deftest subscription-progress-is-world-local
  #?(:clj (run-scenario fork-sub nil)
     :cljs (async done (run-scenario fork-sub done))))

(defn- owned-stream [_]
  (let [ready (sp/deferred)
        exit (sp/deferred)
        owner (sp/task
               (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
                     a (sp/subscribe s)
                     b (sp/subscribe s)]
                 (sp/deliver! ready [s a b])
                 (sp/await exit)))]
    (sp/task
     (let [[s a b] (sp/await ready)]
       (sp/append! s :first)
       (let [[v tail] (sp/await a)
             sender (sp/task (sp/append! s :second))]
         (is (= :first v))
         (sp/deliver! exit true)
         (sp/await owner)
         (is (false? (sp/await sender)))
         (is (nil? (sp/await tail)))
         (let [[other end] (sp/await b)]
           (is (= :first other))
           (is (nil? (sp/await end))))))
     :done)))

(deftest owner-close-refuses-parked-append-before-retiring-readers
  #?(:clj (run-scenario owned-stream nil)
     :cljs (async done (run-scenario owned-stream done))))

#?(:clj
   (deftest interrupted-subscribe-does-not-leave-a-reader
     (let [w (sp/world {:slice-ms 0})]
       (try
         (sp/with-world w
           (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
                 p (sp/position s)
                 result (promise)]
             (with-held-gate [w :turn]
               (let [t (Thread. ^Runnable
                        (fn []
                          (try (deliver result (sp/with-world w (sp/subscribe s)))
                               (catch Throwable e (deliver result e)))))]
                 (.start t)
                 (let [deadline (+ (System/nanoTime) 3000000000)]
                   (while (and (not= Thread$State/WAITING (.getState t))
                               (< (System/nanoTime) deadline))
                     (Thread/yield)))
                 (is (= Thread$State/WAITING (.getState t)))
                 (.interrupt t)
                 (is (instance? InterruptedException (deref result 3000 ::timeout)))))
             (is (= :accepted (sp/host-call! w #(sp/offer! s 1))))
             (is (= 1 (first (read-now p))))
             (is (= :accepted (sp/host-call! w #(sp/offer! s 2))))))
         (finally (sp/release-world! w))))))

(defn- finalizer-subscription [_]
  (let [s (sp/stream {:backpressure :subscribers})
        join #(sp/subscribe s)
        reason (atom nil)
        owner (sp/task
               (try true
                    (finally
                      (try (join)
                           (catch #?(:clj Throwable :cljs :default) e
                             (reset! reason (:reason (ex-data e))))))))]
    (sp/task
     (sp/await owner)
     (is (= :finalizer @reason))
     :done)))

(deftest a-finalizer-cannot-create-subscriptions
  #?(:clj (run-scenario finalizer-subscription nil)
     :cljs (async done (run-scenario finalizer-subscription done))))

#?(:clj
   (deftest retiring-a-reader-cannot-admit-its-cancelled-sibling
     (doseq [writer-first? [false true] cancel? [false true]]
       (let [w (verify/check-rule-r! (sp/world {:slice-ms 0 :verify-rows? true}))]
         (try
           (sp/with-world w
             (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
                   fast (sp/subscribe s)
                   ready (sp/deferred)
                   exit (sp/deferred)
                   send (sp/deferred)
                   pending (sp/deferred)
                   reader #(sp/task (sp/subscribe s) (sp/deliver! ready true) (sp/await (sp/deferred)))
                   writer #(sp/task (sp/await send) (sp/append! s :cancelled))
                   owner (sp/task
                          (let [sender (if writer-first?
                                         (let [t (writer)] (reader) t)
                                         (do (reader) (writer)))]
                            (sp/await ready)
                            (sp/append! s :first)
                            (sp/await fast)
                            (sp/deliver! send true)
                            (sp/deliver! pending sender)
                            (sp/await exit)))
                   sender (sp/value pending 3000 ::timeout)
                   [v tail] (read-now fast)]
               (is (= :first v))
               (is (= ::parked (sp/value sender 20 ::parked)))
               (if cancel? (sp/cancel-task! owner) (sp/deliver! exit true))
               (is (thrown? Exception (sp/value sender 3000 ::timeout)))
               (is (not (sp/ready? tail)))
               (is (= :accepted (sp/host-call! w #(sp/offer! s :next))))
               (is (= :next (first (read-now tail))))))
           (finally (sp/release-world! w)))))))

(defn- passive-position [_]
  (let [s (sp/stream {:capacity 1 :backpressure :subscribers})
        passive (sp/position s)
        subscriber (sp/subscribe s)]
    (sp/task
     (sp/append! s :one)
     (let [[v _] (sp/await subscriber)]
       (is (= :one v))
       (is (= :accepted (sp/offer! s :two)))
       (let [[a next] (sp/await passive)
             [b _] (sp/await next)]
         (is (= [:one :two] [a b]))
         (is (= :full (sp/offer! s :three)))))
     :done)))

(deftest passive-positions-neither-hold-nor-release-subscriber-credit
  #?(:clj (run-scenario passive-position nil)
     :cljs (async done (run-scenario passive-position done))))
