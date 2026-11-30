;; Run from the repository root with src and test on the classpath.
(ns samples-prefix
  (:refer-clojure :exclude [await])
  (:require [clojure.pprint :as pp]
            [clojure.string :as str]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin task await await-any track]]
            [org.replikativ.spindel.v2.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn record! [scenario run]
  (let [issues (atom [])
        w (v2/world {:verify? true :slice-ms nil :budget 4096
                     :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try
      (binding [v2/*world* w] (run))
      (finally (v2/release-world! w)))
    (assert (true? (v2/await-complete w 2000 ::timeout)))
    (assert (empty? @issues) (pr-str @issues))
    (spit (str "formal/test/spindel/v2/oracle/prefix-" scenario ".edn")
          (str "[" (str/join "\n " (map pr-str (verify/log w))) "]\n"))))

(record! "vanished-key"
         (fn []
           (let [key-input (atom :old)
                 trigger (v2/signal 0)
                 c (spin (v2/with-key (deref key-input) (spin :child))
                         (try (iv/get-new (track trigger)) (finally nil)))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= 0 (v2/value c 2000 ::timeout)))
               (reset! key-input :new)
               (v2/write! trigger 1)
               (assert (= 1 (v2/value c 2000 ::timeout)))
               (finally (stop))))))

(record! "reshaped-reads"
         (fn []
           (let [left (v2/signal 10) right (v2/signal 20) trigger (v2/signal 0)
                 left? (atom true)
                 c (spin (try (let [v (iv/get-new (track (if (deref left?) left right)))
                                   tick (track trigger)]
                               [v (:old tick) (:new tick)])
                             (finally nil)))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= 10 (first (v2/value c 2000 ::timeout))))
               (reset! left? false)
               (v2/write! trigger 1)
               (assert (= [20 0 1] (v2/value c 2000 ::timeout)))
               (finally (stop))))))

;; Sample 13 keeps both fires in one turn, followed by the skipped group
;; and the original two host reads. Its historical trace ends at unobserve.
(let [w (v2/world {:verify? true :slice-ms nil :budget 4096 :hook (verify/projecting-hook)})]
  (binding [v2/*world* w]
    (let [a (v2/signal 1) b (v2/signal 2) runs (atom 0)
          c (spin (if (= 1 (swap! runs inc)) (v2/await-all [a b]) :no-await))
          d (spin [:saw (v2/await c)]) stop (v2/observe! d (fn [_ _]))]
      (v2/call-in! w #(do (v2/write! a 10) (v2/write! b 20)))
      (assert (= [:saw :no-await] (v2/value d 2000 ::timeout)))
      (v2/write! b 30)
      (assert (= [:saw :no-await] (v2/value d 2000 ::timeout)))
      (stop)))
  (spit "formal/test/spindel/v2/oracle/log-sample-13.edn"
        (with-out-str (pp/pprint (verify/log w)))))

(record! "interrupted"
         (fn []
           (let [key-input (atom 0) tick (v2/signal 0) gate (v2/deferred)
                 a (v2/signal 1) b (v2/signal 2)
                 c (spin (v2/with-key (deref key-input) (v2/task (v2/await gate)))
                         (try (track (if (even? (deref key-input)) a b))
                              (track tick) (v2/await gate) (finally nil)))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (doseq [i [1 2 3]]
                 (reset! key-input i)
                 (v2/write! tick i))
               (finally (stop))))))

(record! "effect-order"
         (fn []
           (let [a (v2/signal 1) b (v2/signal 20) tick (v2/signal 0) initial? (atom true)
                 c (spin (if (deref initial?)
                           (try [(iv/get-new (track a)) (iv/get-new (track tick))] (finally nil))
                           [(iv/get-new (track b)) (iv/get-new (track tick))]))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= [1 0] (v2/value c 2000 ::timeout)))
               (reset! initial? false)
               (v2/write! tick 1)
               (assert (= [20 1] (v2/value c 2000 ::timeout)))
               (v2/write! tick 2)
               (assert (= [20 2] (v2/value c 2000 ::timeout)))
               (v2/write! b 99)
               (assert (= [99 2] (v2/value c 2000 ::timeout)))
               (finally (stop))))))

(record! "rewired-loser"
         (fn []
           (let [a (v2/signal 31) b (v2/signal 41) reversed? (atom false)
                 c (spin (v2/await-any (if (deref reversed?) [b a] [a b])))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= 31 (v2/value c 2000 ::timeout)))
               (reset! reversed? true)
               (v2/write! a 32)
               (assert (= 41 (v2/value c 2000 ::timeout)))
               (finally (stop))))))

;; The independent review’s trace1, including its two host reads.
(record! "expiry-fires-entry"
  (fn []
    (let [mode (atom :r0) xh (atom nil) never (v2/deferred) gate (v2/deferred)
          s1 (v2/signal 1) s2 (v2/signal 0) u (v2/signal 0)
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
          stop (v2/observe! c (fn [_ _]))]
      (try
        (assert (= 1 (v2/value c 2000 ::timeout)))
        (reset! mode :r1)
        (v2/write! s2 1)
        (v2/write! u 7)
        (v2/deliver! gate 3)
        (assert (= "cancelled" (try (v2/value c 2000 ::timeout) (catch Throwable t (ex-message t)))))
        (finally (stop))))))
(shutdown-agents)
