;; T19 log sample for the oracle (sample 93): handle generations ended by collection, recorded
;; deterministically. Other samples drop handles only when a collection happens to run before
;; their dump; here the host creates a signal it keeps, then a signal, a deferred, a computation and
;; a task whose handles it drops, and a bounded collection loop (at most 50 rounds) waits until the
;; world has logged one accepted `[:handle-drop id]` per dropped handle. The generator fails unless
;; exactly those four generations ended and the kept one did not. The order of the four drops is
;; the collector's; the replay does not depend on it.
;; From the repository root: clojure -M:bench -i formal/test/spindel/oracle/gen/samples-handle-drops.clj
(ns samples-handle-drops
  (:require [org.replikativ.spindel.core :as core :refer [task spin]]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (with-out-str (clojure.pprint/pprint l))) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

(defn- id-of [h] (#'impl/handle-id h))

(defn- dropped-ids [w] (set (map (comp second :item) (gs/entries (verify/log w) :handle-drop true))))

(defn- create-and-drop!
  "Creates four rows in `w` and returns their ids only: their handles are unreachable on return."
  [w]
  (core/with-world w
    (let [s (core/signal 2)
          d (core/deferred)
          c (spin 3)
          t (task 4)]
      (gs/expect! (= [3 4] [(core/value c 2000 :timeout) (core/value t 2000 :timeout)]) "93: the computation and the task complete")
      (mapv id-of [s d c t]))))

(let [acc (atom []) w (vworld acc)
      kept (core/with-world w (core/signal 1))
      ids (create-and-drop! w)]
  (loop [n 0]
    (when (and (< n 50) (not= (set ids) (dropped-ids w)))
      (System/gc)
      (Thread/sleep 20)
      (core/host-call! w (fn [] nil))
      (recur (inc n))))
  (gs/expect! (= (set ids) (dropped-ids w)) "93: each dropped handle's generation ended (T19)" {:ids ids :dropped (dropped-ids w)})
  (gs/expect! (= 4 (count (gs/entries (verify/log w) :handle-drop true))) "93: one drop per generation")
  (gs/expect! (= 1 (core/value kept 2000 :timeout)) "93: the kept handle still reads")
  (gs/expect! (not (contains? (dropped-ids w) (id-of kept))) "93: the kept generation did not end")
  (core/release-world! w)
  (core/await-complete w 2000 :timeout)
  (gs/expect-agrees! acc "93")
  (prn (dump! (str dir "log-sample-93-w.edn") (verify/log w)))
  (prn :sample 93 :divergences @acc))

(shutdown-agents)
