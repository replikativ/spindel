;; Oracle samples 4 and 5, reconstructed from their logs (engine a28563d had no generator in
;; the repository). Same scenario and item sequence; regenerated for [:finally-leave r].
;; From the repository root: clojure -M:bench -i formal/test/spindel/oracle/gen/samples-legacy-4-5.clj
(ns samples-legacy-4-5
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await spin track take!]]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l] (spit path (with-out-str (clojure.pprint/pprint l))) [path (count l) (frequencies (map (comp first :item) l))])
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
        (prn :sample-4 (core/value t 2000 :timeout))
        (let [t2 (task (let [e (core/deferred)] (try (await e) (finally nil))))]
          (settle)
          (core/cancel-task! t2)
          (settle)
          (unobserve)))
      (Thread/sleep 50)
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
      (prn :sample-5 (core/value b 2000 :timeout))
      (u)
      (Thread/sleep 50)
      (prn (dump! (str dir "log-sample-5.edn") (verify/log w)))
      (prn :divergences @acc))))

(shutdown-agents)
(System/exit 0)
