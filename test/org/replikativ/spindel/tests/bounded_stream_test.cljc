(ns org.replikativ.spindel.tests.bounded-stream-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as sp]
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

(defn- explicit-credit [_]
  (let [s (sp/stream {:id :same-name :capacity 2})
        other (sp/stream {:id :same-name :capacity 1})
        head (sp/position s)
        foreign (sp/position other)
        _ (is (= :accepted (sp/offer! s nil)))
        _ (is (= :accepted (sp/offer! s :second)))
        a (sp/task (sp/append! s :third))
        cancelled (sp/task (sp/append! s :cancelled))
        b (sp/task (sp/append! s :fourth))]
    (sp/cancel-task! cancelled)
    (sp/task
     (let [[v tail] (sp/await-any [head])
           [v2 next] (sp/await tail)
           [replay _] (sp/await head)
           bad (try (sp/ack! s foreign)
                    (catch #?(:clj Exception :cljs :default) e (:reason (ex-data e))))]
       (is (= [nil :second nil :ack] [v v2 replay bad]))
       (is (= :full (sp/offer! s :before-ack)))
       (is (true? (sp/ack! s next)))
       (is (false? (sp/ack! s next)))
       (is (false? (sp/ack! s tail)))
       (is (= :full (sp/offer! s :cannot-barge)))
       (is (true? (sp/await a)))
       (is (true? (sp/await b)))
       (let [[third fourth-pos] (sp/await next)
             [fourth end] (sp/await fourth-pos)]
         (is (= [:third :fourth] [third fourth]))
         (is (true? (sp/close! s)))
         (is (nil? (sp/await end)))
         (is (false? (sp/ack! s end)))))
     :done)))

(deftest bounded-stream-refills-only-after-explicit-acknowledgment
  #?(:clj (run-scenario explicit-credit nil)
     :cljs (async done (run-scenario explicit-credit done))))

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
                            (sp/ack! s tail)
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

(deftest acknowledged-prefix-and-parked-writers-are-local-to-a-fork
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
          (is (true? (sp/ack! s (sp/position s))))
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

(defn- ack-only-diff [w]
  (let [stream (sp/stream {:capacity 1})
        _ (sp/offer! stream :first)
        signal (sp/signal 0)
        child (sp/fork! w {:mergeable? true})]
    (try
      (sp/with-world child
        (let [s (sp/in-world child stream)
              tail (sp/position s)]
          (is (empty? (sp/diff child)))
          (is (true? (sp/ack! s tail)))
          (let [d (get (sp/diff child) s)]
            (is (= [0 1] [(:base-ack d) (:ack d)]))
            (is (and (= tail (:base d)) (= tail (:value d)))))
          (sp/write! (sp/in-world child signal) 1)
          (sp/seal! child)))
      (is (false? (sp/merge! w child)))
      (is (= :full (sp/offer! stream :second)))
      (finally (sp/release-world! child)))
    (sp/task
     (let [v (sp/await (sp/spin (iv/get-new (sp/track signal))))] (is (= 0 v)))
     :done)))

(deftest acknowledged-prefix-is-an-inherited-stream-change
  #?(:clj (run-scenario ack-only-diff nil)
     :cljs (async done (run-scenario ack-only-diff done))))
