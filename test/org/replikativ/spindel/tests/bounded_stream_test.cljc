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
