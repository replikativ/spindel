;; C0 async-sequence log samples for the oracle (samples 18-21): each world's own log.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-seq.clj
(ns samples-seq
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await aseq]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn walk [p] (task (loop [p p acc []] (if-let [[v nx] (await p)] (recur nx (conj acc v)) acc))))

;; 18: a pull sequence of two elements read by two tasks: one realization per element, shared;
;; the second reader finds the realized links.
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [xs (aseq [n 0] (when (< n 2) [n (inc n)]))
          a (walk xs)
          b (walk xs)]
      (let [va (core/value a 2000 :timeout) vb (core/value b 2000 :timeout)]
        (prn va vb)
        (gs/expect! (= [0 1] va vb) "18: both readers read the two elements"))
      (gs/expect! (= 3 (count (gs/entries (verify/log w) :link-realize true))) "18: one realization per link, shared by the readers")
      (gs/expect-agrees! acc "18")
      (prn (dump! (str dir "log-sample-18.edn") (verify/log w)))
      (prn :divergences @acc))))

;; 19: a fork while an element's realizer is parked on an offload. The parent's realizer finishes;
;; in the child it ends with ::forked at the child's first turn, the link stays unrealized and,
;; demanded by the child's copy of the reader, a new realizer starts there.
(let [acc (atom []) w (vworld acc) gate (promise)]
  (core/with-world w
    (let [xs (aseq [n 0] (when (< n 1) [(core/offload (fn [] (deref gate 5000 :late))) (inc n)]))
          r (task (first (await xs)))
          _ (core/value (core/signal 0) 200 nil)
          child (core/fork! w)]
      (core/with-world child (core/value-async (core/in-world child r) (fn [_ _])))
      (Thread/sleep 100)
      (deliver gate :v)
      (let [vp (core/value r 2000 :timeout) vc (core/with-world child (core/value (core/in-world child r) 2000 :timeout))]
        (prn vp vc)
        (gs/expect! (= :v vp vc) "19: the reader gets the element in both worlds"))
      (Thread/sleep 100)
      (core/value (core/signal 0) 200 nil)
      ;; parent and child commit concurrently on one family allocator: assert no ids
      (gs/expect-item! (verify/log w) :fork-host "19: a host fork while the realizer is parked")
      (gs/expect-item! (verify/log w) :link-realize "19: the parent's realizer realizes the link")
      (gs/expect-item! (verify/log child) :link-demand "19: the child's reader demands the link again")
      (gs/expect-item! (verify/log child) :link-realize "19: the child's new realizer realizes it")
      (gs/expect-agrees! acc "19")
      (prn (dump! (str dir "log-sample-19-parent.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-19-child.edn") (verify/log child)))
      (prn :divergences @acc))))

;; 20: a stream read by a task in each world: appends after the fork go to the world that makes
;; them; each world closes its stream and its reader ends.
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/stream)
          _ (core/append! s :before)
          r (walk (core/position s))
          _ (core/value (core/signal 0) 200 nil)
          child (core/fork! w)
          cs (core/in-world child s)]
      (core/append! s :parent)
      (core/append! cs :child)
      (core/close! s)
      (core/close! cs)
      (let [vp (core/value r 2000 :timeout) vc (core/with-world child (core/value (core/in-world child r) 2000 :timeout))]
        (prn vp vc)
        (gs/expect! (= [[:parent] [:child]] [vp vc]) "20: each world's reader reads its own world's appends"))
      (doseq [[nm x] [["parent" w] ["child" child]]]
        (gs/expect-item! (verify/log x) :append (str "20: the " nm " appends"))
        (gs/expect-item! (verify/log x) :close (str "20: the " nm " closes its stream")))
      (gs/expect-agrees! acc "20")
      (prn (dump! (str dir "log-sample-20-parent.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-20-child.edn") (verify/log child)))
      (prn :divergences @acc))))

;; 21: a reader cancelled while the element it demanded is being realized (the realizer awaits a
;; deferred): the realization continues (it belongs to the root scope) and a later reader gets it.
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [d (core/deferred)
          xs (aseq [n 0] (when (< n 1) [(await d) (inc n)]))
          r1 (task (first (await xs)))
          _ (core/value (core/signal 0) 200 nil)]
      (core/cancel-task! r1)
      (core/deliver! d :v)
      (let [r2 (task (first (await xs)))
            v (core/value r2 2000 :timeout)]
        (prn v)
        (gs/expect! (= :v v) "21: a later reader gets the element"))
      (gs/expect-item! (verify/log w) :cancel "21: the first reader is cancelled")
      (gs/expect! (= 1 (count (gs/entries (verify/log w) :link-realize true))) "21: the realization continues once")
      (gs/expect-agrees! acc "21")
      (prn (dump! (str dir "log-sample-21.edn") (verify/log w)))
      (prn :divergences @acc))))

(shutdown-agents)
(System/exit 0)
