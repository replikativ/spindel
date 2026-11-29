;; Samples 63–65 exercise B8 after Z#66, and the orphan-leave refusal.
(ns samples-t11
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.v2.core :as v2 :refer [spin task track await]]
            [org.replikativ.spindel.v2.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/v2/oracle/")
(defn dump! [path l]
  (spit path (with-out-str (clojure.pprint/pprint l)))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (v2/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- in [w g] (binding [v2/*world* w] (g)))

(defn finish! [n w acc]
  (v2/release-world! w)
  (assert (true? (v2/await-complete w 2000 :timeout)) "the world completes")
  (prn (dump! (str dir "log-sample-" n "-w.edn") (verify/log w)))
  (prn :sample n :divergences @acc))

(doseq [n [63 64]]
  (let [acc (atom []) w (vworld acc)
        c (in w #(let [s (v2/signal 1)
                       d (v2/deferred)]
                   (v2/deliver! d :ready)
                   (if (= n 63)
                     (spin (try :v (finally (track s))))
                     (spin (try :v (finally (await d)))))))
        error (try (v2/value c 2000 :timeout) (catch Exception e (:spindel/invalid (ex-data e))))]
    (assert (= :finalizer error))
    (finish! n w acc)))

;; 65
(let [acc (atom []) w (vworld acc)
      t (in w #(task (v2/leave-finalizer!) :unreached))
      r (try (v2/value t 2000 :timeout) (catch clojure.lang.ExceptionInfo e (:spindel/invalid (ex-data e))))]
  (assert (= :finally-leave r) "the task fails with the refusal")
  (finish! 65 w acc))

(shutdown-agents)
