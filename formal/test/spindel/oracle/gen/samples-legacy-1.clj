;; Oracle sample 1, reconstructed from its legacy log (no generator in the repository): a
;; computation tracks a signal, is observed, the signal is written, the observer is withdrawn.
;; Samples 2 and 3 were sample 4's scenario; sample 4 is their regeneration.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-legacy-1.clj
(ns samples-legacy-1
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn settle [] (Thread/sleep 50))

(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          seen (atom [])
          unobserve (core/observe! c (fn [v _] (swap! seen conj v)))]
      (settle)
      (core/write! s 2)
      (settle)
      (unobserve)
      (Thread/sleep 50)
      (prn :sample-1 @seen)
      (gs/expect! (= [2 4] @seen) "1: the observer sees the value before and after the write")
      (gs/expect-item! (verify/log w) :write "1: the signal is written")
      (gs/expect-item! (verify/log w) :unobserve "1: the observer is withdrawn")
      (gs/expect-agrees! acc "1")
      (prn (dump! (str dir "log-sample-1.edn") (verify/log w)))
      (prn :divergences @acc))))

(shutdown-agents)
(System/exit 0)
