(ns org.replikativ.spindel.tests.savepoint-test
  "§8.2 savepoints: publish, in-place resume, instantiate/activate, abandon."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await with-scope]]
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

;; A run live after T21 (§3.1 root 4): a computation C awaits its basis
;; task T1; T1 spawns T3, which awaits C, and works inside an open explicit
;; scope. The scope's parent is T1's run scope, outside the root scope's
;; subtree (T1 is owned by C), so T21's cascade does not close it; as a root
;; it keeps T3's run, whose wait edge keeps C, whose basis keeps T1.
(defmacro ^:private scope-held!
  "Starts the shape above in `w` with `body` inside T1's explicit scope (a
   macro: the effects of `body` must be lexical in the task, Rule 2), once
   the host delivers the returned gate. Returns {:c :gate}; `log` gets
   :t3-awaiting when T3 parked on C."
  [w log & body]
  `(binding [core/*world* ~w]
     (let [self# (atom nil)
           gate# (core/deferred)
           c# (spin (let [t1# (task (let [_t3# (task (swap! ~log conj :t3-awaiting) (await @self#))]
                                      (with-scope (await gate#) ~@body)
                                      :t1))]
                      (await t1#)))]
       (reset! self# c#)
       (core/observe! c# (fn [_# _#]))
       (is (wait-until-true #(some #{:t3-awaiting} @~log)))
       {:c c# :gate gate#})))

(deftest no-savepoint-is-armed-in-a-released-world
  ;; The run in the open explicit scope releases its own world and then
  ;; publishes: it is live after T21, and its savepoint is refused with
  ;; ::released in its body before any state change (§8.2 S1): nothing is
  ;; armed, the handler never sees it, and the world completes.
  (let [w (core/world {:verify? true})
        published (atom 0)
        log (atom [])]
    (core/install-handlers! w {:s (fn [_] (swap! published inc))})
    (let [{:keys [gate]} (scope-held! w log
                                      (core/release-world! w)
                                      (swap! log conj [:released (core/released? w)])
                                      (try (core/savepoint :s 1)
                                           (swap! log conj :armed)
                                           (catch clojure.lang.ExceptionInfo e
                                             (swap! log conj [:refused (boolean (:spindel/released (ex-data e)))]))))]
      (core/deliver! gate :go))
    (is (wait-until-true #(= 3 (count @log))) (str @log))
    (is (= [:t3-awaiting [:released true] [:refused true]] @log)
        "the live run runs after T21; its savepoint fails with ::released")
    (let [items (map :item (verify/log w))
          after (rest (drop-while #(not= :release-world (first %)) items))]
      (is (some #(= :release-world (first %)) items))
      (is (not-any? #(= :arm (first %)) after) "nothing is armed after the release"))
    (is (true? (core/await-complete w 2000 ::timeout)))
    (is (zero? @published) "the handler never sees a publication")))

(defn- pending-pub
  "A publication in a run that will be live after T21 (`scope-held!`): the
   run parks at a savepoint. Returns the world, the publication and the
   log."
  []
  (let [w (core/world {:verify? true})
        pub (promise)
        log (atom [])]
    (core/install-handlers! w {:s (fn [p] (deliver pub p))})
    (let [{:keys [gate]} (scope-held! w log
                                      (try (swap! log conj [:resumed (core/savepoint :s 1)])
                                           (finally (swap! log conj :finally))))]
      (core/deliver! gate :go))
    (let [p (deref pub 2000 nil)]
      (is (some? p) "armed before the release")
      [w p log])))

(defn- pending-at-release
  "`pending-pub`, then the world is released."
  []
  (let [[w p log] (pending-pub)]
    (core/release-world! w)
    (is (wait-until-true #(core/released? w)))
    (Thread/sleep 50)
    (is (not-any? #{:finally} @log) "the parked run survives T21: the publication is a root")
    (is (false? (core/complete? w)))
    [w p log]))

(deftest an-owner-ends-its-pending-publication-after-the-release
  ;; T21 keeps a world's own pending publication (root 6) until its owner
  ;; ends it; the release still admits that (§8.2): the parked run then
  ;; ends and the world completes.
  (testing "abandon"
    (let [[w p log] (pending-at-release)]
      (is (nil? (core/abandon! p)))
      (is (wait-until-true #(some #{:finally} @log)) "the parked run unwinds")
      (is (true? (core/await-complete w 2000 ::timeout)))))
  (testing "dispose"
    (let [[w p log] (pending-at-release)]
      (is (nil? (core/dispose! p)))
      (is (wait-until-true #(some #{:finally} @log)))
      (is (true? (core/await-complete w 2000 ::timeout)))))
  (testing "resume"
    (let [[w p log] (pending-at-release)]
      (is (nil? (core/resume! p 7)))
      (is (wait-until-true #(some #{:finally} @log)))
      (is (= [:resumed 7] (some #(when (and (vector? %) (= :resumed (first %))) %) @log))
          "the run continues with the value")
      (is (true? (core/await-complete w 2000 ::timeout))))))

(defn- with-release-injected
  "`(f)` with the release of `w` (T21) committed at the first admission or
   ingress of `w` that `f` reaches: between an operation's start (and any
   check it makes there) and its admission or item."
  [w f]
  (let [admit @#'core/admit-world!
        ingress @#'core/ingress*
        armed (atom true)
        inject! (fn [x]
                  (when (and (identical? x w) (compare-and-set! armed true false))
                    (core/release-world! w)
                    (is (wait-until-true #(core/released? w)))))]
    (with-redefs-fn {#'core/admit-world! (fn [x] (inject! x) (admit x))
                     #'core/ingress* (fn [x g a?] (inject! x) (ingress x g a?))}
      #(do (f) (is (false? @armed) "the release was injected")))))

(deftest an-owner-ends-its-pending-publication-when-the-release-races
  ;; T21 commits after the operation started and before its item: the
  ;; owner's resume or abandonment is still admitted, and the item finds
  ;; the savepoint armed
  (testing "abandon"
    (let [[w p log] (pending-pub)]
      (with-release-injected w #(is (nil? (core/abandon! p))))
      (is (wait-until-true #(some #{:finally} @log)) "the parked run unwinds")
      (is (true? (core/await-complete w 2000 ::timeout)))))
  (testing "resume"
    (let [[w p log] (pending-pub)]
      (with-release-injected w #(is (nil? (core/resume! p 7))))
      (is (wait-until-true #(some #{:finally} @log)))
      (is (some #{[:resumed 7]} @log) "the run continues with the value")
      (is (true? (core/await-complete w 2000 ::timeout))))))

(deftest an-unborn-instance-released-refuses-observe-with-released
  ;; T21 before E4's unborn refusal: an instance discarded by its release
  ;; refuses a host observe with ::released
  (let [w (core/world)
        pub (promise)]
    (core/install-handlers! w {:s (fn [p] (deliver pub p))})
    (let [t (binding [core/*world* w] (task (core/savepoint :s 1)))
          p (deref pub 2000 nil)
          inst (core/instantiate p)]
      (core/release-world! inst)
      (is (wait-until-true #(core/released? inst)))
      (is (= :released (try (core/observe! (core/in-world inst t) (fn [_ _])) :observed
                            (catch clojure.lang.ExceptionInfo e
                              (cond (:spindel/released (ex-data e)) :released
                                    (:spindel/unborn (ex-data e)) :unborn
                                    :else e)))))
      (core/release-world! w))))
