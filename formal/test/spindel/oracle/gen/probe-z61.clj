;; Engine probes for Z#61 (await-all fail-fast) and the group-await fast path, written by the formal
;; side to check the model against the engine (engine-v2 3600588); not numbered samples.
;;  1  a computation awaits `any` over two signals: the fast path stops at the first (the second's dep
;;     edge stays armed; no invalidation of the computation)
;;  2  a task awaits `all` over a task that fails later and a task parked on a deferred: the failure
;;     resumes the awaiter at once and the parked member task is cancelled (a loser)
;;  3  as 2 with the failed task already complete: the fast path completes the `all` at once
;;  4  a computation awaits `all` over a failed computation and two signals: the fast path stops at
;;     the failure (the signals' dep edges stay armed, unread)
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/probe-z61.clj
(ns probe-z61
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await spin track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))
(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn settle [] (Thread/sleep 60))

;; P1: a computation awaits any over two signals (both read at once): first fills, the second?
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s1 (core/signal 1) s2 (core/signal 2)
          c (spin (core/await-any [s1 s2]))]
      (let [v (core/value c 2000 :timeout)]
        (prn :p1 v)
        (gs/expect! (= 1 v) "z61-1: await-any takes the first signal"))
      (settle)
      (gs/expect-item! (verify/log w) #(and (= :await (first %)) (= :any (nth % 3 nil))) "z61-1: the computation awaits any")
      (gs/expect-agrees! acc "z61-1")
      (prn (dump! (str dir "log-probe-z61-1.edn") (verify/log w)))
      (prn :p1-div @acc))))

;; P2: a task awaits all over [failing task, long task]: fail-fast, the long task is a loser
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [d (core/deferred) e (core/deferred)
          t (task (let [a (task (do (await d) (throw (ex-info "boom" {}))))
                        b (task (await e))]
                    (try (core/await-all [a b]) (catch Exception x :failed))))]
      (settle)
      (core/deliver! d 1)
      (let [v (core/value t 2000 :timeout)]
        (prn :p2 v)
        (gs/expect! (= :failed v) "z61-2: the failure resumes the awaiter"))
      (settle)
      (gs/expect-item! (verify/log w) #(and (= :await (first %)) (= :all (nth % 3 nil))) "z61-2: the task awaits all")
      (gs/expect-item! (verify/log w) #(and (= :complete (first %)) (= 2 (nth % 2 nil))) "z61-2: the member task fails")
      (gs/expect-agrees! acc "z61-2")
      (prn (dump! (str dir "log-probe-z61-2.edn") (verify/log w)))
      (prn :p2-div @acc))))

;; P3: a task awaits all over [already-failed task, long task] (fast path)
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [e (core/deferred)
          t (task (let [a (task (throw (ex-info "boom" {})))
                        _ (try (await a) (catch Exception _ nil))
                        b (task (await e))]
                    (try (core/await-all [a b]) (catch Exception x :failed))))]
      (let [v (core/value t 2000 :timeout)]
        (prn :p3 v)
        (gs/expect! (= :failed v) "z61-3: the fast path fails the all at once"))
      (settle)
      (gs/expect-item! (verify/log w) #(and (= :await (first %)) (= :all (nth % 3 nil))) "z61-3: the task awaits all")
      (gs/expect-agrees! acc "z61-3")
      (prn (dump! (str dir "log-probe-z61-3.edn") (verify/log w)))
      (prn :p3-div @acc))))

;; P4: a computation awaits all over [signal, failing computation] (fast path in a computation)
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s1 (core/signal 1)
          f (spin (throw (ex-info "bad" {})))
          _ (try (core/value f 2000 :timeout) (catch Exception _ nil))
          s2 (core/signal 2)
          c (spin (try (core/await-all [f s1 s2]) (catch Exception x :failed)))]
      (let [v (core/value c 2000 :timeout)]
        (prn :p4 v)
        (gs/expect! (= :failed v) "z61-4: the fast path stops at the failure"))
      (settle)
      (gs/expect-item! (verify/log w) #(and (= :await (first %)) (= :all (nth % 3 nil))) "z61-4: the computation awaits all")
      (gs/expect-agrees! acc "z61-4")
      (prn (dump! (str dir "log-probe-z61-4.edn") (verify/log w)))
      (prn :p4-div @acc))))
