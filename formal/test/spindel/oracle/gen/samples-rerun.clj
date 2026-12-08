;; Run from the engine root with src and test on the classpath.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-rerun.clj
(ns samples-rerun
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(defn sample! [n scenario]
  (let [errors (atom [])
        w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook errors))})]
    (try (core/with-world w (scenario))
         (finally (core/release-world! w)))
    (assert (true? (core/await-complete w 2000 :timeout)))
    (assert (empty? @errors) @errors)
    (let [log (verify/log w)]
      (assert (= 1 (count (filter #(= :rerun (first (:item %))) log))))
      (gs/expect-item! log :rerun (str n ": the rerun is accepted"))
      (spit (str "formal/test/spindel/oracle/log-sample-" n "-w.edn")
            (verify/recording-edn log)))))

;; An undemanded fresh computation has no result to reuse on first demand.
(sample! 85
         #(let [c (spin :fresh)]
            (core/rerun! c)
            (assert (= :fresh (core/value c 2000 :timeout)))))

;; A forced cut on an observed computation keeps both the keyed identity
;; for readoption and the baseline for its next track.
(sample! 86
         #(let [s (core/signal 7)
                c (spin (core/with-key :prefix (spin :child))
                        (let [i (track s)] [(:old i) (:new i)]))
                stop (core/observe! c (fn [_ _]))]
            (try
              (assert (= [nil 7] (core/value c 2000 :timeout)))
              (core/rerun! c)
              (assert (= [7 7] (core/value c 2000 :timeout)))
              (finally (stop)))))

;; A rerun admitted while the world is open and processed after its release is refused in its
;; item (engine #401: refused like write!, nothing committed). The gate is held so the rerun stays
;; queued while the release lands.
(defn- wait-until [f] (loop [n 400] (or (f) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(let [errors (atom [])
      w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook errors))})
      c (core/with-world w (spin 1))
      _ (assert (= 1 (core/value c 2000 :timeout)))
      lk (rw/g w rw/W-LOCK)
      queued #(count (seq (rw/g w rw/W-INGRESS)))]
  (hs/lock! lk)
  (let [rerun (future (core/rerun! c))]
    (assert (wait-until #(= 1 (queued))))
    (core/release-world! w)
    (hs/unlock! lk)
    (#'impl/process! w)
    (deref rerun 2000 ::timeout))
  (assert (true? (core/await-complete w 2000 :timeout)))
  (assert (empty? @errors) @errors)
  (let [log (verify/log w)]
    (assert (= [false] (keep #(when (= :rerun (first (:item %))) (:accepted %)) log)) log)
    (spit "formal/test/spindel/oracle/log-sample-87-w.edn" (verify/recording-edn log))))
