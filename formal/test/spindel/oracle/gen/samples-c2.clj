;; C2 log samples for the oracle (samples 39-42, spec Z#74): seal, resolver merge, transfer.
;; 39  seal: host changes queued before the seal and processed after it are refused in the item
;;     ({:accepted false}); a queued observe makes no item.
;; 40  resolver merge: a throwing resolver and a refusing one refuse the whole merge; a value
;;     resolver merges (the conflicting source takes the resolver's value).
;; 41  §9 guard: a merge is refused while the child has a run parked on an armed timer; once the
;;     run retired (its write after the seal is a body write, accepted), the merge succeeds.
;; 42  transfer: m (owned by k1's root scope) moves to k2; k1 completes without m; closing k2
;;     releases m. No world item; the sidecar has per world :owner (the id of the world whose
;;     obligation it is), :kids (pending obligations) and :holder-live (its owner's holder).
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-c2.clj
(ns samples-c2
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- f [^objects row i] (aget row (int i)))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- queued [w] (count (seq (f w rw/W-INGRESS))))

(defn- under-gate [w g]
  (let [lk (f w rw/W-LOCK)]
    (hs/lock! lk)
    (try (g) (finally (hs/unlock! lk) (#'impl/handoff! w)))))

(defn- obs [^objects w]
  (under-gate
   w
   (fn []
     {:released? (boolean (f w rw/W-RELEASED))
      :complete? (core/complete? w)
      :sealed? (core/sealed? w)
      :owner (some-> (#'impl/owner-world w) (f rw/ID))
      :kids (if-let [k (f w rw/W-KIDS)] (hs/kids-count k) 0)
      :holder-live (when-let [h (f w rw/W-HOLDER)] (not (#'impl/holder-dead? h)))})))

(defn checkpoint! [sidecar worlds step]
  (Thread/sleep 60)
  (swap! sidecar conj {:step step
                       :log-length (into (sorted-map) (map (fn [[n w]] [n (count (verify/log w))])) worlds)
                       :obs (into (sorted-map) (map (fn [[n w]] [n (obs w)])) worlds)}))

(defn finish! [n worlds sidecar acc]
  (gs/expect-agrees! acc (str n))
  (doseq [[nm w] worlds]
    (prn (dump! (str dir "log-sample-" n "-" (name nm) ".edn") (verify/log w))))
  (when sidecar
    (spit (str dir "log-sample-" n "-observations.edn") (with-out-str (clojure.pprint/pprint @sidecar))))
  (prn :sample n :divergences @acc))

;; 39
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1) m (core/mailbox)
          child (core/fork! w {:mergeable? true})
          cs (core/in-world child s) cm (core/in-world child m)
          lk (f child rw/W-LOCK)
          seen (promise)]
      (core/write! cs 2)
      (hs/lock! lk)
      (let [sealer (future (core/seal! child))]
        (wait-until #(= 1 (queued child)))
        ;; admitted before the seal runs, processed after it
        (let [ops [(future (core/write! cs 3))
                   (future (core/post! cm :x))
                   (future (core/observe! cs (fn [v err?] (deliver seen [(= ::core/sealed (:type (ex-data v))) err?]))))]]
          (wait-until #(= 4 (queued child)))
          (hs/unlock! lk)
          (#'impl/handoff! child)
          @sealer
          (run! deref ops)))
      (let [o (deref seen 2000 :timeout) v (core/value cs 1000 :timeout)]
        (prn :39-observe o :value v)
        (gs/expect! (= [[true true] 2] [o v]) "39: the queued observe is refused ::sealed and the queued write not applied"))
      (gs/expect-item! (verify/log child) :write "39: the write queued before the seal is refused in its item" false)
      (gs/expect-item! (verify/log child) :post "39: the post queued before the seal is refused in its item" false)
      (finish! 39 {:parent w :child child} nil acc))))

;; 40
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1) t (core/signal 10)
          child (core/fork! w {:mergeable? true})]
      (core/write! (core/in-world child s) 2)
      (core/write! (core/in-world child t) 13)
      (core/write! t 11)
      (core/seal! child)
      (let [cl (verify/log child)
            r1 (core/merge! w child {:resolve (fn [_ _ _ _] (throw (ex-info "boom" {})))})
            r2 (core/merge! w child {:resolve (fn [_ _ _ _] :org.replikativ.spindel.core/refuse)})
            r3 (core/merge! w child {:resolve (fn [_ base pv cv] (+ pv (- cv base)))})]
        (let [vs (mapv core/value [s t])]
          (prn :40 [r1 r2 r3] vs)
          (gs/expect! (= [[false false true] [2 14]] [[r1 r2 r3] vs])
                      "40: throwing and refusing resolvers refuse the merge; the value resolver merges"))
        (Thread/sleep 100)
        (prn (dump! (str dir "log-sample-40-child.edn") cl))
        (finish! 40 {:parent w} nil acc)))))

;; 41
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1)
          child (core/fork! w {:mergeable? true})
          cs (core/in-world child s)
          t (core/with-world child (task (core/sleep 150) (core/write! cs 11) :woke))]
      (core/write! cs 10)
      (core/seal! child)
      (let [r1 (core/merge! w child)
            _ (core/value t 2000 :timeout)
            _ (wait-until #(zero? (long (f child rw/W-RUNS))))
            cl (verify/log child)
            r2 (core/merge! w child)]
        (let [v (core/value s)]
          (prn :41 [r1 r2] v)
          (gs/expect! (= [[false true] 11] [[r1 r2] v]) "41: refused while a run is parked; merged once it retired"))
        (Thread/sleep 100)
        (prn (dump! (str dir "log-sample-41-child.edn") cl))
        (finish! 41 {:parent w} nil acc)))))

;; 42
(let [acc (atom []) w (vworld acc) sidecar (atom [])]
  (core/with-world w
    (let [k1 (core/fork! w) k2 (core/fork! w)
          m (core/fork! w {:owner k1})
          worlds {:root w :k1 k1 :k2 k2 :m m}]
      (checkpoint! sidecar worlds :before)
      (let [r (core/transfer! m k2)]
        (prn :42-transfer r)
        (gs/expect! (true? r) "42: m moves to k2"))
      (checkpoint! sidecar worlds :transferred)
      (core/release-world! k1)
      (core/await-complete k1 2000 :timeout)
      (checkpoint! sidecar worlds :k1-released)
      (core/release-world! k2)
      (core/await-complete k2 2000 :timeout)
      (checkpoint! sidecar worlds :k2-released)
      (gs/expect! (true? (core/await-complete m 2000 :timeout)) "42: closing k2 releases m")
      (finish! 42 worlds sidecar acc))))

(shutdown-agents)
