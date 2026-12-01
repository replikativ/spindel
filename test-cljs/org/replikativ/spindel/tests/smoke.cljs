(ns org.replikativ.spindel.tests.smoke
  "Node smoke run of the runtime (CLJS)."
  (:require [org.replikativ.spindel.core :as core :refer [spin task track await await-all take!]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn -main []
  (let [w (core/world)
        out (atom [])]
    (binding [core/*world* w]
      (let [a (core/atom 0) seen (atom [])]
        (core/host-call! w #(binding [core/*world* nil]
                            (add-watch a :k (fn [_ _ o n] (swap! seen conj [o n])))))
        (swap! a inc)
        (assert (= [[0 1]] @seen))
        (remove-watch a :k)
        (let [b (core/atom 0)]
          (swap! a (fn [v] (swap! b inc) (inc v)))
          (assert (= 1 @b)))
        (let [other (core/world)
              b (binding [core/*world* other] (core/atom :other))]
          (binding [core/*world* other]
            (assert (contains? (try (reset! a :wrong) {} (catch :default e (ex-data e))) :spindel/missing-state))
            (assert (= :other @b)))))
      (let [p (comb/parallel (spin 10) (spin 20))]
        (core/value-async p (fn [v err?] (assert (not err?)) (assert (= [10 20] v)))))
      (let [s (core/signal :first)
            c (spin (iv/get-new (track s)))
            keep (core/observe! c (fn [_ _]))
            r (comb/race c (core/deferred))
            seen (atom [])]
        (core/value-async r (fn [v err?] (assert (not err?)) (swap! seen conj v)))
        (core/write! s :changed)
        (core/value-async r (fn [v err?] (assert (not err?)) (swap! seen conj v)))
        (assert (= [:first :first] @seen))
        (keep))
      (let [ready (core/deferred)
            trigger (core/deferred)
            bad (task (await trigger) (throw (ex-info "first error" {:first true})))
            r (comb/race bad ready)
            seen (atom [])]
        (core/value-async r (fn [v err?] (swap! seen conj [(:first (ex-data v)) err?])))
        (core/deliver! trigger :fail)
        (core/deliver! ready :late)
        (assert (= [[true true]] @seen)))
      (let [winner (core/deferred) finish (core/deferred)
            shared (task (await finish))
            r (comb/race winner shared)
            seen (atom [])]
        (core/deliver! winner :winner)
        (core/deliver! finish :shared)
        (core/value-async r (fn [v err?] (assert (not err?)) (swap! seen conj v)))
        (core/value-async shared (fn [v err?] (assert (not err?)) (swap! seen conj v)))
        (assert (= [:winner :shared] @seen)))
      (let [x (core/signal 1)
            a (spin (* 10 (iv/get-new (track x))))
            b (spin (+ 1 (await a)))
            d (core/deferred)
            mb (core/mailbox)
            t (task (let [[p q] (await-all [b d])] (+ p q (take! mb))))
            _ (core/observe! b (fn [v _] (swap! out conj [:b v])))]
        (core/write! x 2)
        (core/deliver! d 100)
        (core/post! mb 1000)
        (core/value-async t (fn [v err?] (swap! out conj [:t v err?])))
        (js/setTimeout
         (fn []
           (let [expected [[:b 11] [:b 21] [:t 1111 false]]]
             (println "observed" @out)
             (if (= expected @out)
               (println "SMOKE OK")
               (do (println "SMOKE FAIL, expected" expected) (js/process.exit 1)))))
         50)))))

(set! *main-cli-fn* -main)
