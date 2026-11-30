;; From the repo root: clojure -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/v2/oracle/gen/samples-i15.clj
(ns samples-i15
  (:refer-clojure :exclude [await])
  (:require [clojure.string :as str]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track await]]
            [org.replikativ.spindel.v2.verify :as v]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn world []
  (v2/world {:verify? true :slice-ms nil :budget 4096
             :hook (v/coherence-hook)}))

(defn dump! [name w]
  (v2/release-world! w)
  (assert (true? (v2/await-complete w 2000 ::timeout)))
  (spit (str "formal/test/spindel/v2/oracle/i15-" name ".edn")
        (str "[" (str/join "\n " (map pr-str (v/log w))) "]\n")))

(defn output [s x] (v/body-result (first x) [(v/body-read s x)]))

;; The first version completes and is validated without a run. Two writes
;; under one gate overtake the first invalidation. Then an equal-value write
;; produces an equal result carrying different read metadata.
(let [w (world)]
  (binding [v2/*world* w]
    (let [s (v2/signal (v/versioned-value 5 0))
          c (spin (output s (iv/get-new (track s))))
          cb (fn [_ _])
          stop (v2/observe! c cb)]
      (assert (= [5] (v2/value c 2000 ::timeout)))
      (stop)
      (let [stop (v2/observe! c cb)]
        (v2/call-in! w #(do (v2/write! s (v/versioned-value 6 1))
                            (v2/write! s (v/versioned-value 7 2))))
        (let [old (v2/value c 2000 ::timeout)]
          (assert (= [7] old))
          (v2/write! s (v/versioned-value 7 3))
          (let [cached (v2/value c 2000 ::timeout)]
            (assert (identical? old cached))
            (assert (< (::v/producer-epoch (meta cached))
                       (:epoch (first (vals (:witnesses (peek (v/log w))))))))))
        (stop))))
  (dump! "writes" w))

;; Invalidating one's own read before returning submits a stale completion.
(let [w (world)]
  (binding [v2/*world* w]
    (let [s (v2/signal (v/versioned-value 1 0))
          c (spin (let [x (iv/get-new (track s))
                        p (output s x)]
                    (when (= 1 (first x)) (v2/write! s (v/versioned-value 2 1)))
                    p))]
      (assert (= [2] (v2/value c 2000 ::timeout)))))
  (dump! "stale" w))

(let [w (world)]
  (binding [v2/*world* w]
    (let [s (v2/signal (v/versioned-value 1 0))
          c (spin (output s (iv/get-new (track s))))
          old (v2/value c 2000 ::timeout)
          _ (v2/write! s (v/versioned-value 1 1))
          _ (assert (identical? old (v2/value c 2000 ::timeout)))
          child (v2/fork! w)]
      (v2/write! (v2/in-world child s) (v/versioned-value 3 2))
      (assert (= [3] (v2/value (v2/in-world child c) 2000 ::timeout)))
      (assert (= [1] (v2/value c 2000 ::timeout)))
      (dump! "child" child)))
  (dump! "parent" w))

;; The inner produces two distinct outputs, so their predicted versions are
;; 1 and 2. The outer witnesses the delivered inner value, including on a
;; resumed await. Demanding the idle outer validates both saved results.
(let [w (world)]
  (binding [v2/*world* w]
    (let [s (v2/signal (v/versioned-value 1 0))
          inner (spin (let [x (iv/get-new (track s))]
                        (v/body-result (first x) [(v/body-read s x)] (first x))))
          outer (spin (output inner (await inner)))
          cb (fn [_ _])]
      ((v2/observe! outer cb))
      (let [stop (v2/observe! outer cb)]
        (assert (= [1] (v2/value outer 2000 ::timeout)))
        (stop))
      (v2/write! s (v/versioned-value 2 1))
      (assert (= [2] (v2/value outer 2000 ::timeout)))))
  (dump! "nested" w))

;; The retained loser supplied no value to the body.
(let [w (world)]
  (binding [v2/*world* w]
    (let [a (v2/signal (v/versioned-value 31 0))
          b (v2/signal (v/versioned-value 41 0))
          c (spin (output a (v2/await-any [a b])))
          stop (v2/observe! c (fn [_ _]))]
      (assert (= [31] (v2/value c 2000 ::timeout)))
      (stop)))
  (dump! "await-any" w))

;; A group site restarts from the body. As in no-fired-sibling-outlives-a-reentry,
;; the second invocation skips the group. Keep the payload equal across the write.
(let [w (world)]
  (binding [v2/*world* w]
    (let [a (v2/signal (v/versioned-value 31 0))
          b (v2/signal (v/versioned-value 41 0))
          first-run? (atom true)
          c (spin (if (compare-and-set! first-run? true false)
                    (output a (v2/await-any [a b]))
                    (v/body-result 31 [])))
          stop (v2/observe! c (fn [_ _]))]
      (assert (= [31] (v2/value c 2000 ::timeout)))
      (v2/write! a (v/versioned-value 31 1))
      (assert (= [31] (v2/value c 2000 ::timeout)))
      (stop)))
  (dump! "restart-skips-read" w))

;; Final delivery is part of the producer tape even after its handle goes.
(let [w (world)]
  (binding [v2/*world* w]
    (let [d (v2/deferred)
          _ (v2/deliver! d (v/versioned-value 42 1))
          c (spin (output d (await d)))
          stop (v2/observe! c (fn [_ _]))]
      (assert (= [42] (v2/value c 2000 ::timeout)))
      (v2/release! d)
      (assert (= [42] (v2/value c 2000 ::timeout)))
      (stop)))
  (dump! "final-read" w))

(shutdown-agents)
