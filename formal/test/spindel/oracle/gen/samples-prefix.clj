;; Run from the repository root with src and test on the classpath.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-prefix.clj
(ns samples-prefix
  (:refer-clojure :exclude [await])
  (:require [clojure.pprint :as pp]
            [clojure.string :as str]
            [org.replikativ.spindel.core :as core :refer [spin task await await-any track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]))

(defn record!
  "Records `run`'s log. Every scenario reruns its computation after a write: it expects
   `writes` accepted writes and a rerun (a :dispatch)."
  [scenario writes run]
  (let [issues (atom [])
        w (core/world {:verify? true :slice-ms nil :budget 4096
                       :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try
      (core/with-world w (run))
      (finally (core/release-world! w)))
    (assert (true? (core/await-complete w 2000 ::timeout)))
    (assert (empty? @issues) (pr-str @issues))
    (gs/expect! (= writes (count (gs/entries (verify/log w) :write true))) (str scenario ": the writes commit"))
    (gs/expect-item! (verify/log w) :dispatch (str scenario ": a write reruns the computation"))
    (spit (str "formal/test/spindel/oracle/prefix-" scenario ".edn")
          (verify/recording-edn (verify/log w) true))))

(record! "vanished-key" 1
         (fn []
           (let [key-input (atom :old)
                 trigger (core/signal 0)
                 c (spin (core/with-key (deref key-input) (spin :child))
                         (try (iv/get-new (track trigger)) (finally nil)))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (assert (= 0 (core/value c 2000 ::timeout)))
               (reset! key-input :new)
               (core/write! trigger 1)
               (assert (= 1 (core/value c 2000 ::timeout)))
               (finally (stop))))))

(record! "reshaped-reads" 1
         (fn []
           (let [left (core/signal 10) right (core/signal 20) trigger (core/signal 0)
                 left? (atom true)
                 c (spin (try (let [v (iv/get-new (track (if (deref left?) left right)))
                                    tick (track trigger)]
                                [v (:old tick) (:new tick)])
                              (finally nil)))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (assert (= 10 (first (core/value c 2000 ::timeout))))
               (reset! left? false)
               (core/write! trigger 1)
               (assert (= [20 0 1] (core/value c 2000 ::timeout)))
               (finally (stop))))))

;; Sample 13 keeps both fires in one turn, followed by the skipped group
;; and the original two host reads. Its historical trace ends at unobserve.
(let [w (core/world {:verify? true :slice-ms nil :budget 4096 :hook (verify/projecting-hook)})]
  (core/with-world w
    (let [a (core/signal 1) b (core/signal 2) runs (atom 0)
          c (spin (if (= 1 (swap! runs inc)) (core/await-all [a b]) :no-await))
          d (spin [:saw (core/await c)]) stop (core/observe! d (fn [_ _]))]
      (core/host-call! w #(do (core/write! a 10) (core/write! b 20)))
      (assert (= [:saw :no-await] (core/value d 2000 ::timeout)))
      (core/write! b 30)
      (assert (= [:saw :no-await] (core/value d 2000 ::timeout)))
      (stop)))
  (gs/expect! (= 3 (count (gs/entries (verify/log w) :write true))) "13: two writes in one host item, then one more")
  (gs/expect-item! (verify/log w) :dispatch "13: the writes rerun the chain")
  (spit "formal/test/spindel/oracle/log-sample-13.edn"
        (verify/recording-edn (verify/log w))))

(record! "interrupted" 3
         (fn []
           (let [key-input (atom 0) tick (core/signal 0) gate (core/deferred)
                 a (core/signal 1) b (core/signal 2)
                 c (spin (core/with-key (deref key-input) (core/task (core/await gate)))
                         (try (track (if (even? (deref key-input)) a b))
                              (track tick) (core/await gate) (finally nil)))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (doseq [i [1 2 3]]
                 (reset! key-input i)
                 (core/write! tick i))
               (finally (stop))))))

(record! "effect-order" 3
         (fn []
           (let [a (core/signal 1) b (core/signal 20) tick (core/signal 0) initial? (atom true)
                 c (spin (if (deref initial?)
                           (try [(iv/get-new (track a)) (iv/get-new (track tick))] (finally nil))
                           [(iv/get-new (track b)) (iv/get-new (track tick))]))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (assert (= [1 0] (core/value c 2000 ::timeout)))
               (reset! initial? false)
               (core/write! tick 1)
               (assert (= [20 1] (core/value c 2000 ::timeout)))
               (core/write! tick 2)
               (assert (= [20 2] (core/value c 2000 ::timeout)))
               (core/write! b 99)
               (assert (= [99 2] (core/value c 2000 ::timeout)))
               (finally (stop))))))

(record! "rewired-loser" 1
         (fn []
           (let [a (core/signal 31) b (core/signal 41) reversed? (atom false)
                 c (spin (core/await-any (if (deref reversed?) [b a] [a b])))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (assert (= 31 (core/value c 2000 ::timeout)))
               (reset! reversed? true)
               (core/write! a 32)
               (assert (= 41 (core/value c 2000 ::timeout)))
               (finally (stop))))))

;; The independent review’s trace1, including its two host reads.
(record! "expiry-fires-entry" 2
         (fn []
           (let [mode (atom :r0) xh (atom nil) never (core/deferred) gate (core/deferred)
                 s1 (core/signal 1) s2 (core/signal 0) u (core/signal 0)
                 c (spin
                    (if (= :r0 (deref mode))
                      (let [x (task (await never))]
                        (reset! xh x)
                        (let [r (await-any [x s1])]
                          (await-any [s2])
                          r))
                      (let [r (await-any [(deref xh) s1])
                            uv (iv/get-new (track u))]
                        (await gate)
                        [r uv])))
                 stop (core/observe! c (fn [_ _]))]
             (try
               (assert (= 1 (core/value c 2000 ::timeout)))
               (reset! mode :r1)
               (core/write! s2 1)
               (core/write! u 7)
               (core/deliver! gate 3)
               (assert (= "cancelled" (try (core/value c 2000 ::timeout) (catch Throwable t (ex-message t)))))
               (finally (stop))))))
(shutdown-agents)
