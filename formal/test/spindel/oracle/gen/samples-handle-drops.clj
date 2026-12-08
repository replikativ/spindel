;; T19 log sample for the oracle (sample 93): handle generations ended deterministically.
;; The host keeps one signal, and ends the generations of a signal, a deferred, a computation and a
;; task by `release!`: four ordinary drops, each a committed `[:handle-drop id]` with its projection.
;; A fifth signal's handle is dropped and collected (the metadata path, which logs a bare entry
;; without a projection): a bounded collection loop (at most 50 rounds) waits for its drop, and the
;; generator fails if the collection did not happen. After the five drops and before the release,
;; the world's projection is captured under its gate (`host-call!`) into the sidecar
;; log-sample-93-observations.edn ({:at log-length :proj p}), which the replay compares with the
;; model's world at that point.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-handle-drops.clj
(ns samples-handle-drops
  (:require [org.replikativ.spindel.core :as core :refer [task spin]]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

(defn- id-of [h] (#'impl/handle-id h))

(defn- drops [w] (gs/entries (verify/log w) :handle-drop true))
(defn- dropped-ids [w] (set (map (comp second :item) (drops w))))

(defn- create-collected!
  "A signal in `w` whose handle is unreachable on return; its id."
  [w]
  (core/with-world w (id-of (core/signal 5))))

(let [acc (atom []) w (vworld acc)
      kept (core/with-world w (core/signal 1))
      [_ _ c t :as hs] (core/with-world w [(core/signal 2) (core/deferred) (spin 3) (task 4)])
      _ (gs/expect! (= [3 4] [(core/value c 2000 :timeout) (core/value t 2000 :timeout)]) "93: the computation and the task complete")
      released (mapv id-of hs)
      _ (doseq [h hs] (core/release! h))
      _ (gs/expect! (= (set released) (dropped-ids w)) "93: each release ends its generation (T19)" {:released released :dropped (dropped-ids w)})
      _ (gs/expect! (every? :proj (drops w)) "93: an ordinary drop is a projected commit")
      collected (create-collected! w)
      rounds (loop [n 0]
               (if (or (contains? (dropped-ids w) collected) (>= n 50))
                 n
                 (do (System/gc) (Thread/sleep 20) (core/host-call! w (fn [] nil)) (recur (inc n)))))
      _ (gs/expect! (contains? (dropped-ids w) collected) "93: the dropped handle was collected within 50 rounds" {:rounds rounds})
      [at proj] (core/host-call! w (fn [] [(count (verify/log w)) (verify/projection w)]))]
  (gs/expect! (= 5 (count (drops w))) "93: one drop per generation")
  (gs/expect! (not (contains? (dropped-ids w) (id-of kept))) "93: the kept generation did not end")
  (gs/expect! (= 1 (core/value kept 2000 :timeout)) "93: the kept handle still reads")
  (core/release-world! w)
  (core/await-complete w 2000 :timeout)
  (gs/expect-agrees! acc "93")
  (prn (dump! (str dir "log-sample-93-w.edn") (verify/log w)))
  (spit (str dir "log-sample-93-observations.edn") (verify/recording-edn [{:at at :proj proj}]))
  (prn :sample 93 :collected-after rounds :divergences @acc))

(shutdown-agents)
