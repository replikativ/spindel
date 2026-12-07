;; Z#78 host throws: oracle log samples 61-62 (engine-v2 a1e7b88, PR #316). A queued host item or a host
;; callback that throws belongs to its caller: the thread that drives the turn reports it and the turn goes on.
;; The model has no host exceptions (a throwing item commits nothing); these samples pin that the items after
;; the throw still commit, in the order they were queued.
;;
;; 61  w: while w's gate is held, a `send-world!` item that throws is queued, then (from other threads) a host
;;     write, a `send-world!` item that writes, and a host task start; then the gate is released. The drainer
;;     processes all four in one turn: no item for the throw, then [:write s 1], [:write s 2], [:spawn-top ..].
;; 62  w: two observers of a signal, the first throws on every delivery; three writes. Every write commits and the
;;     second observer sees every value; the writer never receives the observer's exception.
;;
;; From the repository root, with the engine's `src` first on the classpath (one -Xmx1g JVM), e.g.
;;   clojure -J-Xmx1g -Sdeps '{:paths ["../spindel-v2-aseq/src" "../spindel-v2-aseq/test"]}' -M \
;;     -i formal/test/spindel/oracle/gen/samples-host-throws.clj
;; Generated logs are registered in oracle_test.clj (`host-throw-specs`).
(ns samples-host-throws
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- f [^objects row i] (aget row (int i)))
(defn- queued [w] (count (seq (f w rw/W-INGRESS))))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- in [w g] (core/with-world w (g)))

(defn- under-gate
  "`(g)` while holding `w`'s gate, without running a turn; queued work is
   handed off afterwards (H2)."
  [w g]
  (let [lk (f w rw/W-LOCK)]
    (hs/lock! lk)
    (try (g) (finally (hs/unlock! lk) (#'impl/handoff! w)))))

(defn finish! [n w acc]
  (gs/expect-agrees! acc (str n))
  (prn (dump! (str dir "log-sample-" n "-w.edn") (verify/log w)))
  (prn :sample n :divergences @acc))

;; 61
(let [acc (atom []) w (vworld acc)
      s (in w #(core/signal 0))
      t0 (core/value (in w #(task :warm)) 2000 :timeout)]
  (under-gate
   w
   (fn []
     (core/send-world! w (fn [] (throw (ex-info "a sent item throws" {:sample 61}))))
     @(future (core/write! s 1))
     (core/send-world! w (fn [] (core/write! s 2)))
     @(future (in w #(task :after)))
     (assert (= 4 (queued w)) "four items queued behind the gate")))
  (wait-until #(zero? (queued w)))
  (Thread/sleep 100)
  (assert (= 2 (core/value s)) "both writes after the throw committed")
  (assert (= :warm t0))
  (core/release-world! w)
  (core/await-complete w 2000 :timeout)
  (gs/expect! (= [:write :write :spawn-top]
                 (->> (verify/log w) (map (comp first :item)) (drop-while #(not= :write %)) (take 3)))
              "61: the items queued after the throw commit in order")
  (finish! 61 w acc))

;; 62
(let [acc (atom []) w (vworld acc)
      s (in w #(core/signal 0))
      seen (atom [])]
  (core/observe! s (fn [_ _] (throw (ex-info "an observer throws" {:sample 62}))))
  (core/observe! s (fn [v _] (swap! seen conj v)))
  (Thread/sleep 50)
  (doseq [v [1 2 3]]
    (core/write! s v)
    (Thread/sleep 30))
  (wait-until #(= 3 (last @seen)))
  (assert (= 3 (last @seen)) "the second observer saw every value")
  (core/release-world! w)
  (core/await-complete w 2000 :timeout)
  (gs/expect! (= 3 (count (gs/entries (verify/log w) :write true))) "62: every write commits despite the throwing observer")
  (finish! 62 w acc))

(shutdown-agents)
(System/exit 0)
