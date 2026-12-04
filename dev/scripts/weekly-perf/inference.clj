(ns weekly-perf.inference
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [org.replikativ.foerster.dist :as dist]
            [org.replikativ.foerster.effects :refer [observe sample]]
            [org.replikativ.foerster.inference.smc :as smc]
            [org.replikativ.foerster.measure :as measure]
            [org.replikativ.foerster.random :as random]
            [org.replikativ.foerster.runtime.execution :as execution]
            [org.replikativ.spindel.core :as spindel :refer [task]])
  (:import [java.util.concurrent ExecutorService]))

(def script-dir (.getParentFile (io/file *file*)))
(load-file (str (io/file script-dir "common.clj")))
(require '[weekly-perf.common :as perf])

(def foerster-sha
  (get-in (edn/read-string (slurp (io/file script-dir "foerster" "deps.edn")))
          [:deps 'org.replikativ/foerster :git/sha]))

(def seed 22)
(def particle-count 64)
;; The three-state HMM from Foerster's benchmark-test exercises both
;; ordinary barriers and barriers that resample by forking particle worlds.
(def observations [0.9 0.8 0.7 0.0 -0.025 -5.0 -2.0 -0.1
                   0.0 0.13 0.45 6.0 0.2 0.3 -1.0 -1.0])
(def initial (dist/discrete [1.0 1.0 1.0]))
(def transitions [(dist/discrete [0.1 0.5 0.4])
                  (dist/discrete [0.2 0.2 0.6])
                  (dist/discrete [0.15 0.15 0.7])])
(def emissions [(dist/normal -1 1) (dist/normal 1 1) (dist/normal 0 1)])

(defn model []
  (task
   (loop [step 0
          states [(sample initial :id :initial)]]
     (if (= step (count observations))
       states
       (let [state (sample (nth transitions (peek states)) :id [:state step])]
         (observe (nth emissions state) (nth observations step) :id [:observation step])
         (recur (inc step) (conj states state)))))))

(defn run-smc [executor]
  (random/set-seed! seed)
  (let [root (spindel/world {:executor executor})
        result (promise)]
    (try
      (binding [spindel/*world* root]
        ((smc/smc model particle-count {:executor executor
                                        :resample-threshold 0.5
                                        :resampling :systematic})
         #(deliver result [:ok %])
         #(deliver result [:error %])))
      (let [[status value] (deref result 120000 [:timeout nil])]
        (case status
          :ok value
          :error (throw value)
          :timeout (throw (ex-info "Foerster SMC timed out" {}))))
      (finally
        (spindel/release-world! root)
        (when-not (spindel/await-complete root 60000 false)
          (throw (ex-info "Foerster's root world did not complete after release" {})))))))

(defn summarize [result]
  (let [particles (count (measure/get-particles result))
        barriers (count (:history result))
        resamples (count (filter :resampled? (:history result)))
        evidence (measure/log-marginal result)]
    (when-not (and (= particle-count particles)
                   (= (count observations) barriers)
                   (= 3 resamples)
                   (Double/isFinite evidence)
                   (< (Math/abs (+ evidence 44.30925046809831)) 1.0e-9))
      (throw (ex-info "Foerster SMC did not complete the expected workload"
                      {:particles particles :barriers barriers
                       :resamples resamples :log-evidence evidence})))
    {:particles particles :barriers barriers
     :resamples resamples :log-evidence evidence}))

(defn run [mode]
  (let [[warmups samples] (case mode
                            "smoke" [1 2]
                            "weekly" [5 9])
        expected (volatile! nil)]
    (with-open [^ExecutorService executor (execution/thread-pool-executor {:threads 1})]
      (let [measurement
            (perf/measure
             {:operations 1
              :warmup warmups
              :repeats samples
              :validate (fn [_ result]
                          (let [summary (summarize result)]
                            (when (and @expected (not= @expected summary))
                              (throw (ex-info "Fixed-seed Foerster SMC results varied between runs"
                                              {:expected @expected :actual summary})))
                            (vreset! expected summary)))}
             #(run-smc executor))]
        (assoc measurement
               :case :foerster/smc-hmm
               :seed seed
               :executor-threads 1
               :foerster-sha foerster-sha
               :result @expected)))))

(prn (run (or (first *command-line-args*) "weekly")))
