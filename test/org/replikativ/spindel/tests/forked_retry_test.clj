(ns org.replikativ.spindel.tests.forked-retry-test
  "B3 (0.2 API cut §2.1): a pull step cut by a fork retries at most once
   per link and world, and only for the ::forked that world injected into
   the step's own run at its first turn, rethrown unchanged. Every other
   ::forked (forged, wrapped, fork-local, inherited, a fresh attempt's) is
   memoized. Each witness asserts attempt counts and terminal results at
   runtime and checks the journals: at most one omitted realization per
   link and world, each followed by at most one replacement demand."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task task-with await aseq]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 600) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- outcome [h]
  (try [:ok (core/value h 3000 ::timeout)]
       (catch Exception e [:err e])))

(defn- items
  "The accepted items of `w`'s journal."
  [w]
  (core/host-call! w #(into [] (comp (filter :accepted) (map :item)) (seq (aget ^objects w rw/W-LOG)))))

(defn- link-id [p] (aget ^objects (engine/row-of p) rw/ID))

(defn- demands
  "The realizer demands of link `l` in `w`'s journal."
  [w l]
  (count (filter #(and (= :link-demand (first %)) (= l (second %))) (items w))))

(defn- realizations [w l]
  (filterv #(and (= :link-realize (first %)) (= l (second %))) (items w)))

(defn- forked? [e] (= :org.replikativ.spindel.core/forked (:type (ex-data e))))

(deftest a-forged-forked-is-memoized
  ;; (a)
  (checked
   (let [w (vworld) starts (atom 0)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! starts inc) (throw (ex-info "forged" {:type :org.replikativ.spindel.core/forked
                                                                         :fork-local? false})))
             a (outcome (task (await xs)))
             b (outcome (task (await xs)))]
         (is (= :err (first a) (first b)))
         (is (identical? (second a) (second b)) "the same memoized error")
         (is (= 1 @starts) "one realizer start")
         (is (= 1 (count (realizations w (link-id xs)))))))
     (core/release-world! w))))

(deftest a-fork-local-forked-is-terminal
  ;; (b)
  (checked
   (let [w (vworld) starts (atom 0) gate (promise)]
     (core/with-world w
       (let [inner (task-with {:fork-local? true} (core/offload #(deref gate 3000 :late)))
             xs (aseq [n 0] (swap! starts inc) [(await inner) nil])
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 @starts)))
             child (core/fork! w)
             [tag e] (outcome (core/in-world child reader))]
         (is (= :err tag))
         (is (and (forked? e) (:fork-local? (ex-data e))) "the fork-local ::forked")
         (is (= 1 @starts) "no retry in the child")
         (is (= 0 (demands child (link-id xs))))
         (deliver gate :v)
         (is (= [:ok :v] (outcome reader)) "the parent is unaffected")
         (core/release-world! child)))
     (core/release-world! w))))

(defn- parked-step
  "A sequence whose first step parks on an offload until `gate`, counting
   its starts per world in `starts` (a map world-id -> n)."
  [starts gate]
  (aseq [n 0]
        (swap! starts update (core/world-id (core/current-world)) (fnil inc 0))
        [(core/offload #(deref gate 3000 :late)) (inc n)]))

(deftest an-injected-forked-retries-once-hot
  ;; (c), hot: the child's reader demands the link
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (get @starts (core/world-id w)))))
             child (core/fork! w)
             in-child (promise)]
         (core/value-async (core/in-world child reader) (fn [v err?] (deliver in-child [v err?])))
         (is (wait-until #(= 1 (get @starts (core/world-id child)))) "the child restarts the step")
         (deliver gate :value)
         (is (= [:value false] (deref in-child 3000 ::timeout)) "and settles normally")
         (is (= [:ok :value] (outcome reader)) "the parent is unaffected")
         (is (= 1 (get @starts (core/world-id w))))
         (is (= 1 (get @starts (core/world-id child))) "one retry")
         (is (empty? (core/host-call! child #(:credit-positions (verify/projection child))))
             "a pull retry marker is not a push stream origin")
         (let [l (link-id xs)]
           (is (= 1 (demands child l)) "one replacement link-demand in the child")
           (is (= 1 (count (realizations child l))))
           (is (= 1 (demands w l))))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest an-injected-forked-retries-once-cold
  ;; (c), cold: nothing demands the link in the child until a later reader
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (get @starts (core/world-id w)))))
             _ (core/cancel-task! reader)
             child (core/fork! w)
             l (link-id xs)]
         ;; the child's first turn injects ::forked into the inherited step
         (core/host-call! child (fn [] nil))
         (is (wait-until #(some (fn [i] (and (= :complete (first i)) (= 2 (nth i 2)))) (items child))))
         (is (= 0 (demands child l)) "cold: no restart yet")
         (is (= [] (realizations child l)) "and nothing realized")
         (let [late (core/with-world child (task (first (await xs))))]
           (is (wait-until #(= 1 (get @starts (core/world-id child)))) "the next demand restarts it")
           (deliver gate :value)
           (is (= [:ok :value] (outcome late))))
         (is (= 1 (demands child l)))
         (is (= 1 (get @starts (core/world-id w))))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-wrapped-forked-is-memoized
  ;; (d)
  (checked
   (let [w (vworld) starts (atom 0) gate (promise)]
     (core/with-world w
       (let [xs (aseq [n 0] (swap! starts inc)
                      (try [(core/offload #(deref gate 3000 :late)) nil]
                           (catch Exception e (throw (ex-info "wrapped" {:wrapped true} e)))))
             reader (task (await xs))
             _ (is (wait-until #(= 1 @starts)))
             child (core/fork! w)
             [tag e] (outcome (core/in-world child reader))]
         (is (= [:err true] [tag (:wrapped (ex-data e))]))
         (is (forked? (ex-cause e)))
         (is (= 1 @starts) "no retry")
         (is (= 0 (demands child (link-id xs))))
         (is (= 1 (count (realizations child (link-id xs)))) "memoized")
         (deliver gate :v)
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-fresh-attempts-forked-is-memoized
  ;; (e): the fresh attempt awaits a link whose step read a fork-local task
  ;; the child retired: it fails with that (terminal) ::forked, which is not
  ;; an injection into its own run: memoized after two attempts
  (checked
   (let [w (vworld) starts (atom 0) gate (promise)]
     (core/with-world w
       (let [local (task-with {:fork-local? true} (core/offload #(deref gate 3000 :late)))
             other (aseq [n 0] [(await local) nil])
             xs (aseq [n 0]
                      (if (= 1 (swap! starts inc))
                        [(core/offload #(deref gate 3000 :late)) nil]
                        [(first (await other)) nil]))
             reader (task (await xs))
             _ (is (wait-until #(= 1 @starts)))
             child (core/fork! w)
             [tag e] (outcome (core/in-world child reader))]
         (is (= :err tag))
         (is (and (forked? e) (:fork-local? (ex-data e))) "the other link's terminal ::forked")
         (is (= 2 @starts) "attempt count 2, no third start")
         (is (= 1 (demands child (link-id xs))) "one replacement")
         (is (= 1 (count (realizations child (link-id xs)))) "memoized")
         (deliver gate :v)
         (core/release-world! child)))
     (core/release-world! w))))

(defn- starts-in [starts w] (get @starts (core/world-id w) 0))

(deftest a-grandchild-cut-while-the-resource-is-armed-retries-too
  ;; (f): the grandchild inherits the still-armed resource and injects its
  ;; own ::forked at its first turn
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (starts-in starts w))))
             child (core/fork! w)
             gc (core/fork! child)
             r-child (promise) r-gc (promise)]
         (core/value-async (core/in-world child reader) (fn [v e] (deliver r-child [v e])))
         (core/value-async (core/in-world gc reader) (fn [v e] (deliver r-gc [v e])))
         (is (wait-until #(and (= 1 (starts-in starts child)) (= 1 (starts-in starts gc)))))
         (deliver gate :value)
         (is (= [:value false] (deref r-child 3000 ::timeout)))
         (is (= [:value false] (deref r-gc 3000 ::timeout)))
         (is (= [1 1 1] (map #(starts-in starts %) [w child gc])) "one retry in each world")
         (is (= [1 1] (map #(demands % (link-id xs)) [child gc])))
         (core/release-world! gc)
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-grandchild-cut-after-the-fire-memoizes-the-inherited-forked
  ;; (g): the child's step catches the injected ::forked, parks on a
  ;; deferred, then rethrows the exact instance. The grandchild is cut while
  ;; it is parked there: it inherits the child's injection, which names the
  ;; child, so in the grandchild it is terminal; the child retries once.
  (checked
   (let [w (vworld) starts (atom {}) caught (atom {}) gate (promise)]
     (core/with-world w
       (let [d (core/deferred)
             xs (aseq [n 0]
                      (swap! starts update (core/world-id (core/current-world)) (fnil inc 0))
                      [(try (core/offload #(deref gate 3000 :late))
                            (catch Exception e
                              (swap! caught update (core/world-id (core/current-world)) (fnil inc 0))
                              (await d)
                              (throw e)))
                       nil])
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (starts-in starts w))))
             child (core/fork! w)
             r-child (promise) r-gc (promise)]
         (core/value-async (core/in-world child reader) (fn [v e] (deliver r-child [v e])))
         (is (wait-until #(= 1 (starts-in caught child))) "the child's step caught its injection")
         (let [gc (core/fork! child)]
           (core/value-async (core/in-world gc reader) (fn [v e] (deliver r-gc [v e])))
           (core/deliver! (core/in-world child d) :go)
           (core/deliver! (core/in-world gc d) :go)
           (let [[v err?] (deref r-gc 3000 ::timeout)]
             (is (true? err?))
             (is (forked? v) "the inherited ::forked is terminal in the grandchild"))
           (is (= 0 (starts-in starts gc)) "no retry in the grandchild")
           (is (= 0 (demands gc (link-id xs))))
           (is (= 1 (count (realizations gc (link-id xs)))) "memoized")
           (is (wait-until #(= 1 (starts-in starts child))) "the child retries once")
           (deliver gate :value)
           (is (= [:value false] (deref r-child 3000 ::timeout)))
           (is (= [:ok :value] (outcome reader)) "the parent never caught")
           (is (= 0 (starts-in caught w)))
           (core/release-world! gc))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest a-grandchild-cut-after-the-childs-retry-retries-once
  ;; (h): the child spent its retry; its fresh attempt is parked on its own
  ;; resource when the grandchild is cut: one retry in the grandchild
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (starts-in starts w))))
             child (core/fork! w)
             r-child (promise) r-gc (promise)]
         (core/value-async (core/in-world child reader) (fn [v e] (deliver r-child [v e])))
         (is (wait-until #(= 1 (starts-in starts child))) "the child's fresh attempt")
         (let [gc (core/fork! child)]
           (core/value-async (core/in-world gc reader) (fn [v e] (deliver r-gc [v e])))
           (is (wait-until #(= 1 (starts-in starts gc))) "one retry in the grandchild")
           (deliver gate :value)
           (is (= [:value false] (deref r-gc 3000 ::timeout)))
           (is (= [:value false] (deref r-child 3000 ::timeout)))
           (is (= [1 1 1] (map #(starts-in starts %) [w child gc])))
           (is (= [1 1] (map #(demands % (link-id xs)) [child gc])))
           (core/release-world! gc))
         (core/release-world! child)))
     (core/release-world! w))))

(deftest sibling-copies-of-a-link-have-independent-marks
  ;; (i)
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (starts-in starts w))))
             a (core/fork! w)
             b (core/fork! w)
             ra (promise) rb (promise)]
         (core/value-async (core/in-world a reader) (fn [v e] (deliver ra [v e])))
         (is (wait-until #(= 1 (starts-in starts a))))
         (core/value-async (core/in-world b reader) (fn [v e] (deliver rb [v e])))
         (is (wait-until #(= 1 (starts-in starts b))) "a's retry does not spend b's")
         (deliver gate :value)
         (is (= [[:value false] [:value false]] [(deref ra 3000 ::timeout) (deref rb 3000 ::timeout)]))
         (is (= [:ok :value] (outcome reader)))
         (is (nil? (core/host-call! w #(aget ^objects (engine/row-of xs) rw/X-RETRIED))) "the parent's copy has no mark")
         (core/release-world! a)
         (core/release-world! b)))
     (core/release-world! w))))

(deftest a-released-fork-starts-no-replacement
  ;; (j): the fork's root closes before its first turn: nothing restarts
  (checked
   (let [w (vworld) starts (atom {}) gate (promise)]
     (core/with-world w
       (let [xs (parked-step starts gate)
             reader (task (first (await xs)))
             _ (is (wait-until #(= 1 (starts-in starts w))))
             child (core/fork! w)]
         (core/release-world! child)
         (deliver gate :value)
         (is (= [:ok :value] (outcome reader)))
         (Thread/sleep 50)
         (is (= 0 (starts-in starts child)))
         (is (= 1 (starts-in starts w)))))
     (core/release-world! w))))

(deftest an-ordinary-run-keeps-no-injection-evidence
  ;; retention: only a realizer's run consults the injection record, so an
  ;; ordinary task that catches its ::forked and parks keeps no reference
  ;; to it on its run
  (checked
   (let [w (vworld) gate (promise) started (atom 0) caught (atom {})]
     (core/with-world w
       (let [d (core/deferred)
             t (task (swap! started inc)
                     (try (core/offload #(deref gate 3000 :late))
                          (catch Exception e
                            (swap! caught update (core/world-id (core/current-world)) (fnil inc 0))
                            (await d))))
             _ (is (wait-until #(= 1 @started)))
             child (core/fork! w)
             ct (core/in-world child t)]
         (core/value-async ct (fn [_ _]))
         (is (wait-until #(= 1 (get @caught (core/world-id child) 0))) "the child caught its injection and parked")
         (is (nil? (core/host-call! child #(let [k (#'engine/row-view-of child ct)
                                                 r (#'engine/peek-row child (aget ^objects k rw/K-RUN))]
                                             (aget ^objects r rw/R-FORKED))))
             "no evidence on the parked run")
         (core/deliver! (core/in-world child d) :go)
         (deliver gate :v)
         (is (= [:ok :v] (outcome t)))
         (core/release-world! child)))
     (core/release-world! w))))
