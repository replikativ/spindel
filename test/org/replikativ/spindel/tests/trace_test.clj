(ns org.replikativ.spindel.tests.trace-test
  "Traces and replay (org.replikativ.spindel.trace)."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.trace :as trace]))

(defn- run-op [op]
  (let [p (promise)]
    (op #(deliver p [:ok %]) #(deliver p [:err %]))
    (deref p 5000 [:timeout])))

(defn- program []
  (task (let [a (sp/savepoint :choose 1 {:id :a})
              b (sp/savepoint :choose 2 {:id :b})
              c (sp/savepoint :choose 3 {:id :c})]
          [a b c])))

(deftest run-records-every-site-in-order
  (let [w (core/world) s (sp/open! w)
        [k t] (run-op (trace/run s program trace/payload-policy))]
    (is (= :ok k))
    (is (= [1 2 3] (:trace/result t)))
    (is (= [:a :b :c] (:trace/order t)))
    (is (= 2 (get-in t [:trace/entries :b :value])))
    (is (every? sp/anchor? (keep :savepoint (vals (:trace/entries t)))))
    ((sp/close! s) identity identity)))

(deftest replay-from-an-address-reuses-upstream-and-asks-downstream
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program trace/payload-policy))
        asked (atom [])
        policy (fn [sp old] (swap! asked conj (:savepoint/address sp))
                 (if (= :b (:savepoint/address sp)) {:value 20} {:value (:value old)}))
        [k t2] (run-op (trace/replay t :b policy))]
    (is (= :ok k))
    (is (= [1 20 3] (:trace/result t2)))
    (is (= [:b :c] @asked) "upstream :a is reused, not decided again")
    (is (= [:a :b :c] (:trace/order t2)))
    (is (= [1 2 3] (:trace/result t)) "the original trace is unchanged")
    (is (= :c (trace/earliest t2 #{:c :b2})))
    (trace/release! t t2)
    (is (not (sp/anchor? (get-in t [:trace/entries :c :savepoint]))) "the loser's own anchors are disposed")
    (is (sp/anchor? (get-in t2 [:trace/entries :a :savepoint])) "a shared upstream anchor survives")
    ((sp/close! s) identity identity)))

(deftest until-parks-a-decided-site
  (let [w (core/world) s (sp/open! w)
        [k t] (run-op (trace/run s program trace/payload-policy {:until #(= :b (:savepoint/address %))}))]
    (is (= :ok k))
    (is (= 2 (:trace/pending-value t)))
    (is (sp/pending? (:trace/pending t)))
    (trace/release! t)
    ;; Abandonment is a host item when the publisher still owns the gate.
    (let [pending (promise)]
      (core/host! w #(deliver pending (sp/pending? (:trace/pending t))))
      (is (false? (deref pending 3000 ::timeout))))
    ((sp/close! s) identity identity)))

(deftest constrained-policy-fixes-addresses
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program (trace/constrained-policy {:c 30} trace/payload-policy)))]
    (is (= [1 2 30] (:trace/result t)))
    ((sp/close! s) identity identity)))

(deftest completions-run-as-host-code
  (let [w (core/world) s (sp/open! w)
        p (promise)]
    ((trace/run s program trace/payload-policy)
     (fn [t] (deliver p [(core/processing-world) (core/get-in-world (:trace/world t) [:savepoint/seed])]))
     (fn [e] (deliver p [:err e])))
    (let [[cw seed] (deref p 5000 [:timeout])]
      (is (nil? cw) "not inside any world")
      (is (some? seed) "so it may read a world's state"))
    ((sp/close! s) identity identity)))

(defn- released-between-end-and-delivery
  "`(f)` with every session end delivered only after its world's owner
   released it (T21): the interleaving where a run's task returned, its
   end was observed with the result, and a release landed before the
   result handler read the world."
  [f]
  (let [dispatch @#'sp/dispatch-terminal!]
    (with-redefs-fn {#'sp/dispatch-terminal!
                     (fn [s w hs site payload]
                       (core/release-world! w)
                       (loop [n 0]
                         (when (and (not (core/released? w)) (< n 400))
                           (Thread/sleep 5) (recur (inc n))))
                       (dispatch s w hs site payload))}
      f)))

(deftest a-run-whose-root-is-released-before-its-end-is-delivered-rejects
  ;; T21: the release reaches the run; its trace is gone with the world
  (let [w (core/world) s (sp/open! w)
        [k e] (released-between-end-and-delivery
               #(run-op (trace/run s program trace/payload-policy)))]
    (is (= :err k))
    (is (:spindel/released (ex-data e)))))

(deftest a-replay-whose-fork-is-released-before-its-end-is-delivered-rejects
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program trace/payload-policy))
        [k e] (released-between-end-and-delivery
               #(run-op (trace/replay t :b (trace/keep-policy trace/payload-policy))))]
    (is (= :err k))
    (is (:spindel/released (ex-data e)))
    ((sp/close! s) identity identity)))
