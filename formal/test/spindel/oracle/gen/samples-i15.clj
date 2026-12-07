;; From the repo root: clojure -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/oracle/gen/samples-i15.clj
(ns samples-i15
  (:refer-clojure :exclude [await])
  (:require [clojure.string :as str]
            [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.testing.verify :as v]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]))

(defn world []
  (core/world {:verify? true :slice-ms nil :budget 4096
               :hook (v/coherence-hook)}))

(defn dump!
  "Releases `w` and records its log; `expect` states the logged event the scenario exists for.
   Every accepted entry carries the coherence hook's witnesses."
  [name w expect]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 ::timeout)))
  (gs/expect! (every? (comp map? :witnesses) (filter :accepted (v/log w))) (str name ": every commit is instrumented"))
  (expect (v/log w))
  (spit (str "formal/test/spindel/oracle/i15-" name ".edn")
        (v/recording-edn (v/log w) true)))

(defn output [s x] (v/body-result (first x) [(v/body-read s x)]))

;; The first version completes and is validated without a run. Two writes
;; under one gate overtake the first invalidation. Then an equal-value write
;; produces an equal result carrying different read metadata.
(let [w (world)]
  (core/with-world w
    (let [s (core/signal (v/versioned-value 5 0))
          c (spin (output s (iv/get-new (track s))))
          cb (fn [_ _])
          stop (core/observe! c cb)]
      (assert (= [5] (core/value c 2000 ::timeout)))
      (stop)
      (let [stop (core/observe! c cb)]
        (core/host-call! w #(do (core/write! s (v/versioned-value 6 1))
                                (core/write! s (v/versioned-value 7 2))))
        (let [old (core/value c 2000 ::timeout)]
          (assert (= [7] old))
          (core/write! s (v/versioned-value 7 3))
          (let [cached (core/value c 2000 ::timeout)]
            (assert (identical? old cached))
            (assert (< (::v/producer-epoch (meta cached))
                       (:epoch (first (vals (:witnesses (peek (v/log w))))))))))
        (stop))))
  (dump! "writes" w #(gs/expect-item! % (fn [it] (and (= :complete (first it)) (= :equal (nth it 5 nil))))
                                      "writes: the equal-value write completes :equal")))

;; Invalidating one's own read before returning submits a stale completion.
(let [w (world)]
  (core/with-world w
    (let [s (core/signal (v/versioned-value 1 0))
          c (spin (let [x (iv/get-new (track s))
                        p (output s x)]
                    (when (= 1 (first x)) (core/write! s (v/versioned-value 2 1)))
                    p))]
      (assert (= [2] (core/value c 2000 ::timeout)))))
  (dump! "stale" w #(gs/expect-item! % :write "stale: the body writes the signal it read")))

(let [w (world)]
  (core/with-world w
    (let [s (core/signal (v/versioned-value 1 0))
          c (spin (output s (iv/get-new (track s))))
          old (core/value c 2000 ::timeout)
          _ (core/write! s (v/versioned-value 1 1))
          _ (assert (identical? old (core/value c 2000 ::timeout)))
          child (core/fork! w)]
      (core/write! (core/in-world child s) (v/versioned-value 3 2))
      (assert (= [3] (core/value (core/in-world child c) 2000 ::timeout)))
      (assert (= [1] (core/value c 2000 ::timeout)))
      (dump! "child" child #(gs/expect-item! % :write "child: the child writes its copy"))))
  (dump! "parent" w #(gs/expect-item! % :fork-host "parent: a host fork")))

;; The inner produces two distinct outputs, so their predicted versions are
;; 1 and 2. The outer witnesses the delivered inner value, including on a
;; resumed await. Demanding the idle outer validates both saved results.
(let [w (world)]
  (core/with-world w
    (let [s (core/signal (v/versioned-value 1 0))
          inner (spin (let [x (iv/get-new (track s))]
                        (v/body-result (first x) [(v/body-read s x)] (first x))))
          outer (spin (output inner (await inner)))
          cb (fn [_ _])]
      ((core/observe! outer cb))
      (let [stop (core/observe! outer cb)]
        (assert (= [1] (core/value outer 2000 ::timeout)))
        (stop))
      (core/write! s (v/versioned-value 2 1))
      (assert (= [2] (core/value outer 2000 ::timeout)))))
  (dump! "nested" w #(gs/expect-item! % :await "nested: the outer awaits the inner")))

;; The retained loser supplied no value to the body.
(let [w (world)]
  (core/with-world w
    (let [a (core/signal (v/versioned-value 31 0))
          b (core/signal (v/versioned-value 41 0))
          c (spin (output a (core/await-any [a b])))
          stop (core/observe! c (fn [_ _]))]
      (assert (= [31] (core/value c 2000 ::timeout)))
      (stop)))
  (dump! "await-any" w #(gs/expect-item! % (fn [it] (and (= :await (first it)) (= :any (nth it 3 nil))))
                                         "await-any: an await-any over both signals")))

;; A group site restarts from the body. As in no-fired-sibling-outlives-a-reentry,
;; the second invocation skips the group. Keep the payload equal across the write.
(let [w (world)]
  (core/with-world w
    (let [a (core/signal (v/versioned-value 31 0))
          b (core/signal (v/versioned-value 41 0))
          first-run? (atom true)
          c (spin (if (compare-and-set! first-run? true false)
                    (output a (core/await-any [a b]))
                    (v/body-result 31 [])))
          stop (core/observe! c (fn [_ _]))]
      (assert (= [31] (core/value c 2000 ::timeout)))
      (core/write! a (v/versioned-value 31 1))
      (assert (= [31] (core/value c 2000 ::timeout)))
      (stop)))
  (dump! "restart-skips-read" w #(gs/expect-item! % :dispatch "restart-skips-read: the write restarts the body")))

;; Final delivery is part of the producer tape even after its handle goes.
(let [w (world)]
  (core/with-world w
    (let [d (core/deferred)
          _ (core/deliver! d (v/versioned-value 42 1))
          c (spin (output d (await d)))
          stop (core/observe! c (fn [_ _]))]
      (assert (= [42] (core/value c 2000 ::timeout)))
      (core/release! d)
      (assert (= [42] (core/value c 2000 ::timeout)))
      (stop)))
  (dump! "final-read" w #(gs/expect-item! % :handle-drop "final-read: the deferred's handle is released")))

(shutdown-agents)
