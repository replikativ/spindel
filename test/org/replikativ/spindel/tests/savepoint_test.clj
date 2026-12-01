(ns org.replikativ.spindel.tests.savepoint-test
  "§8.2 savepoints: publish, in-place resume, instantiate/activate, abandon."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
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

(defn- outcome [w h]
  (try [:ok (core/value (core/in-world w h) 1000 ::timeout)] (catch Exception e [:err (ex-data e)])))

(deftest no-handler-is-identity
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (inc (core/savepoint :site 41)))]
         (is (= 42 (core/value t 1000 ::timeout))))))))

(deftest handler-resumes-in-place
  (checked
   (let [w (vworld)]
     (core/install-handlers! w {:site (fn [p] (core/resume! p (* 10 (:payload p))))})
     (binding [core/*world* w]
       (let [t (task (inc (core/savepoint :site 4)))]
         (is (= 41 (core/value t 1000 ::timeout))))))))

(deftest instantiate-particles
  (checked
   (let [w (vworld)
         pubs (atom [])]
     (core/install-handlers! w {:choose (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [x (core/signal 100)
             t (task (let [v (core/savepoint :choose nil)]
                       (+ v (iv/get-new (track x)))))]
         (is (= ::pending (core/value t 100 ::pending)) "parked at the savepoint")
         (let [p (first @pubs)
               worlds (mapv (fn [v] (doto (core/instantiate p) (core/activate! v))) [1 2 3])]
           (is (= [[:ok 101] [:ok 102] [:ok 103]] (mapv #(outcome % t) worlds)) "independent particles")
           (core/abandon! p)
           (is (:spindel/cancelled (second (outcome w t))) "the source run is abandoned")))))))

(deftest other-pending-savepoints-fail-in-an-instance
  (checked
   (let [w (vworld)
         pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (binding [core/*world* w]
       (let [a (task (try (core/savepoint :s :a) (catch Exception e (if (:spindel/forked (ex-data e)) :forked (throw e)))))
             b (task (core/savepoint :s :b))]
         (core/value (core/signal 0) 100 nil)
          ;; b's basis was taken while a was pending
         (let [i (doto (core/instantiate (get @pubs :b)) (core/activate! :went))]
           (is (= [:ok :went] (outcome i b)))
           (is (= [:ok :forked] (outcome i a)) "a has no publication in b's instance")))))))

(deftest resume-after-cancel-is-refused
  (checked
   (let [w (vworld)
         pubs (atom [])
         ran (atom false)]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (binding [core/*world* w]
       (let [t (task (do (core/savepoint :s nil) (reset! ran true) :after))]
         (core/value (core/signal 0) 100 nil)
         (core/cancel-task! t)
         (core/resume! (first @pubs) 7)
         (core/value (core/signal 0) 100 nil)
         (is (= :pending @(:state (first @pubs))) "a refused fire leaves the publication unchanged")
         (is (false? @ran) "a cancelled run does not continue from its savepoint")
         (is (:spindel/cancelled (second (outcome w t)))))))))

(deftest abandon-after-cancel-leaves-the-publication-unchanged
  (let [w (core/world {:verify? true :slice-ms 0})
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (binding [core/*world* w]
      (let [t (task (core/savepoint :s nil))
            pub (deref published 1000 ::timeout)]
        (core/cancel-task! t)
        (is (:spindel/cancelled (second (outcome w t))))
        (core/abandon! pub)
        (is (= :pending @(:state pub)))
        (is (identical? w (aget ^objects (.-cell ^org.replikativ.spindel.core.Publication pub) 0)))))
    (core/release-world! w)))

(deftest activate-after-cancel-leaves-the-instance-unborn
  (let [w (core/world {:verify? true :slice-ms 0})
        published (promise)]
    (core/install-handlers! w {:s #(deliver published %)})
    (binding [core/*world* w]
      (let [t (task (core/savepoint :s nil))
            pub (deref published 1000 ::timeout)
            instance (core/instantiate pub)
            child-task (core/in-world instance t)]
        (core/cancel-task! child-task)
        (let [pending (aget ^objects instance rw/W-PENDING-ACT)
              projection (verify/projection instance)]
          (is (some? pending))
          (core/activate! instance :too-late)
          (is (true? (aget ^objects instance rw/W-UNBORN)))
          (is (= pending (aget ^objects instance rw/W-PENDING-ACT)))
          (is (= projection (verify/projection instance)))
          (is (= [:resource-fire pending] (:item (peek (verify/log instance)))))
          (is (false? (:accepted (peek (verify/log instance))))))
        (core/release-world! instance)))
    (core/release-world! w)))

(deftest consume-preflights-every-instance-before-claiming-the-publication
  (doseq [refusal [:foreign-owner :second-initializer]]
    (let [w (core/world {:verify? true :slice-ms 0})
          foreign (core/world {:slice-ms 0})
          published (promise)
          failure (ex-info "invalid initial state" {})]
      (core/install-handlers! w {:s #(deliver published %)})
      (binding [core/*world* w]
        (let [t (task (try (core/savepoint :s nil) (finally nil)))
              pub (deref published 1000 ::timeout)
              snapshot (fn []
                         (let [r (aget ^objects (core/row-of t) rw/K-RUN)]
                           [(#'core/peek-id w) @(:state pub) (aget ^objects r rw/R-FINS)
                            (count (filter :accepted (verify/log w)))]))]
          (core/host-call! w
                           (fn []
                             (let [before (snapshot)
                                   error (try
                                           (case refusal
                                             :foreign-owner (core/consume pub 1 foreign)
                                             :second-initializer
                                             (core/consume pub 2 w (fn [i] (fn [s] (if (zero? i) s (throw failure))))))
                                           nil
                                           (catch Exception e e))]
                               (case refusal
                                 :foreign-owner (is (= :lineage (:spindel/invalid (ex-data error))))
                                 :second-initializer (is (identical? failure error)))
                               (is (= before (snapshot)) (name refusal)))))
          (core/resume! pub :retry)
          (is (= [:ok :retry] (outcome w t)))))
      (core/release-world! foreign)
      (core/release-world! w))))

(deftest computation-body-refuses-a-publication
  (testing "S1: with a handler, a savepoint in a computation body fails"
    (checked
     (let [w (vworld)
           pubs (atom [])]
       (core/install-handlers! w {:choose (fn [p] (swap! pubs conj p))})
       (binding [core/*world* w]
         (let [c (spin (core/savepoint :choose 1))
               [tag _] (outcome w (task (await c)))]
           (is (= :err tag))
           (is (empty? @pubs) "no publication reaches the handler")))
       (core/release-world! w))))
  (testing "S1: without a handler it is the identity, as in any body"
    (checked
     (let [w (vworld)]
       (binding [core/*world* w]
         (let [c (spin (inc (core/savepoint :choose 1)))]
           (is (= [:ok 2] (outcome w (task (await c)))))))
       (core/release-world! w)))))

(defn- wait-until-true [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(deftest no-savepoint-is-armed-in-a-released-world
  ;; T21 cancels what the root scope owns, but a task a computation's basis
  ;; retains, and the tasks in its run scope (whose parent is no scope),
  ;; survive while the computation is retained: here by that task's own
  ;; wait on it. Such a run still runs after the release, and its
  ;; savepoint is refused with ::released in its body before any state
  ;; change (§8.2 S1): nothing is armed and the handler never sees it.
  (let [w (core/world {:verify? true})
        published (atom 0)
        log (atom [])
        go (binding [core/*world* w] (core/deferred))
        cref (atom nil)]
    (core/install-handlers! w {:s (fn [_] (swap! published inc))})
    (binding [core/*world* w]
      (let [never (core/deferred)
            c (spin (let [_t (task (let [b (task (await go)
                                                 (core/release-world! w)
                                                 (swap! log conj [:released (core/released? w)])
                                                 (try (core/savepoint :s 1)
                                                      (swap! log conj :armed)
                                                      (catch clojure.lang.ExceptionInfo e
                                                        (swap! log conj [:refused (:spindel/released (ex-data e))]))))]
                                     (swap! log conj :awaiting-c)
                                     (await @cref)
                                     (await b)))]
                      (await never)))]
        (reset! cref c)
        (core/observe! c (fn [_ _]))
        (is (wait-until-true #(some #{:awaiting-c} @log)))
        (core/deliver! go :go)))
    (is (wait-until-true #(= 3 (count @log))) (str @log))
    (is (= [:awaiting-c [:released true] [:refused true]] (take 3 @log))
        "the surviving run runs after T21; its savepoint fails with ::released")
    (let [items (map :item (verify/log w))
          after (rest (drop-while #(not= :release-world (first %)) items))]
      (is (seq (take-while #(not= :release-world (first %)) items)))
      (is (not-any? #(= :arm (first %)) after) "nothing is armed after the release"))
    (Thread/sleep 50)
    (is (zero? @published) "the handler never sees a publication")))
