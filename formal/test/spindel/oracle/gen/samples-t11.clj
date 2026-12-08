;; The original Z#81 programs from samples 63 and 64. B8 now refuses
;; their ordinary track/await on the first finalizer entry, so neither
;; outer computation subscribes or reruns after the signal write.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-t11.clj
(ns samples-t11
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- in [w g] (core/with-world w (g)))

(defn finish! [n w acc]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)) "the world completes")
  (gs/expect-agrees! acc (str n))
  (prn (dump! (str dir "log-sample-" n "-w.edn") (verify/log w))))

;; 63
(let [acc (atom []) w (vworld acc) seen (promise)
      [s d c] (in w #(let [s (core/signal 0) d (core/deferred)]
                       [s d (spin (try :v
                                       (finally
                                         (let [x (iv/get-new (track s))]
                                           (when (= 1 x) (await d))))))]))]
  (core/observe! c (fn [v err?] (deliver seen [(if err? (:reason (ex-data v)) v) err?])))
  (assert (= [:finalizer true] (deref seen 2000 :timeout)))
  (core/write! s 1)
  (core/deliver! d :late)
  (gs/expect-item! (verify/log w) :track "63: the finalizer's track is refused (B8)" false)
  (gs/expect-no-item! (verify/log w) :track "63: no track is accepted")
  (finish! 63 w acc)
  (java.lang.ref.Reference/reachabilityFence [s d c]))

;; 64
(let [acc (atom []) w (vworld acc) runs (atom 0) seen (promise) changed (promise)
      [s inner c] (in w #(let [s (core/signal 0)
                               inner (spin (iv/get-new (track s)))]
                           (core/observe! inner (fn [v err?] (when (and (not err?) (= v 1)) (deliver changed v))))
                           [s inner (spin (try (swap! runs inc) :v (finally (await inner))))]))]
  (core/observe! c (fn [v err?] (deliver seen [(:reason (ex-data v)) err?])))
  (assert (= [:finalizer true] (deref seen 2000 :timeout)))
  (core/write! s 1)
  (assert (= 1 (deref changed 2000 :timeout)))
  (assert (= 1 @runs) "only the live inner computation reruns")
  (gs/expect-item! (verify/log w) :await "64: the finalizer's await is refused (B8)" false)
  (finish! 64 w acc)
  (java.lang.ref.Reference/reachabilityFence [s inner c]))

;; 65
(let [acc (atom []) w (vworld acc)
      t (in w #(task (impl/leave-finalizer!) :unreached))
      r (try (core/value t 2000 :timeout) (catch clojure.lang.ExceptionInfo e (:op (ex-data e))))]
  (assert (= :finally-leave r) "the task fails with the refusal")
  (gs/expect-item! (verify/log w) :finally-leave "65: the leave without a running clause is refused" false)
  (finish! 65 w acc))

(shutdown-agents)
