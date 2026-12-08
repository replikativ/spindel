;; Oracle samples 4 and 5, reconstructed from their logs (engine a28563d had no generator in
;; the repository). Same scenario and item sequence; regenerated for [:finally-leave r].
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/samples-legacy-4-5.clj
(ns samples-legacy-4-5
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await spin track take!]]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (verify/recording-edn l)) [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn settle [] (Thread/sleep 50))

;; 4: a task spawns a child that takes from a mailbox, awaits an observed-later computation and a
;; deferred together, then awaits the child inside a try/finally; the host observes the
;; computation, writes its signal, delivers the deferred and posts to the mailbox. Then a task
;; parked inside try/finally on its own deferred is cancelled, and the observer is withdrawn.
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 2)
          c (spin (* 2 (iv/get-new (track s))))
          d (core/deferred)
          mb (core/mailbox)
          t (task (let [k (task (take! mb))]
                    (core/await-all [c d])
                    (try (await k) (finally nil))))]
      (settle)
      (let [unobserve (core/observe! c (fn [_ _]))]
        (core/write! s 3)
        (settle)
        (core/deliver! d :d)
        (settle)
        (core/post! mb :m)
        (let [v (core/value t 2000 :timeout)]
          (prn :sample-4 v)
          (gs/expect! (= :m v) "4: the task returns the child's take"))
        (let [t2 (task (let [e (core/deferred)] (try (await e) (finally nil))))]
          (settle)
          (core/cancel-task! t2)
          (settle)
          (unobserve)))
      (Thread/sleep 50)
      (gs/expect-item! (verify/log w) :take "4: the child takes from the mailbox")
      (gs/expect-item! (verify/log w) #(and (= :await (first %)) (= :all (nth % 3 nil))) "4: the task awaits the computation and the deferred together")
      (gs/expect-item! (verify/log w) :cancel "4: the parked task is cancelled")
      (gs/expect-item! (verify/log w) :finalizer-enter "4: its finally clause runs on the cancellation")
      (gs/expect-item! (verify/log w) :unobserve "4: the observer is withdrawn")
      (gs/expect-agrees! acc "4")
      (prn (dump! (str dir "log-sample-4.edn") (verify/log w)))
      (prn :divergences @acc))))

;; 5: a task makes a signal and a mailbox and returns them; a computation tracks the signal;
;; a second task opens a scope with two children awaiting a deferred, detaches one to the root,
;; awaits a third child and returns the detached one; the scope's close cancels the other.
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [d (core/deferred)
          [sig mb] (core/value (task [(core/signal 5) (core/mailbox)]) 2000 :timeout)
          c (spin (iv/get-new (track sig)))
          u (core/observe! c (fn [_ _]))
          _ (settle)
          _ (core/write! sig 6)
          _ (core/post! mb :late)
          t2 (task (core/with-scope
                     (task (await d))
                     (let [b (task (await d))]
                       (impl/detach-to! b (impl/root-scope (core/current-world)))
                       (await (task :x))
                       b)))
          b (core/value t2 2000 :timeout)]
      (core/deliver! d :d)
      (let [v (core/value b 2000 :timeout)]
        (prn :sample-5 v)
        (gs/expect! (= :d v) "5: the detached child survives the scope's close"))
      (u)
      (Thread/sleep 50)
      (gs/expect-item! (verify/log w) :detach "5: a child is detached to the root")
      (gs/expect-item! (verify/log w) :close-scope "5: the scope closes")
      (gs/expect-agrees! acc "5")
      (prn (dump! (str dir "log-sample-5.edn") (verify/log w)))
      (prn :divergences @acc))))

(shutdown-agents)
(System/exit 0)
