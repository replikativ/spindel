;; Command decision samples (spindel 0.2 API cut, §4.4): refused commands with their reasons in both replay
;; classes, and the stamped handle evidence.
;;
;; Worlds :root, :left = (fork! root), :right = (fork! root) after left created `sl`.
;; In :root:
;;   deliver! twice            the second refused :final (model-checked)
;;   close! twice, append!     refused :closed (model-checked: a closed stream)
;;   release-permit! at max    refused :over-release (Q9, model-checked)
;;   a pending handle bound to a signal, then deliver!   refused :kind (model-checked)
;;   deliver! queued, then release! of its handle        refused-local :released-handle
;;   write! whose handle is released just after the probe's snapshot (forced inside the item): committed, its
;;     probe stamp below the flip's
;;   deliver! on a handle whose creation is still queued, run by the gate holder: refused-local :unbound :pending
;; In :right: a body writes `sl` (left's row, never inherited): refused-local :lineage.
;;
;; Output: log-sample-commands.edn, {:spec {world {:log :kind :from :at :engine-id}} :handle-events [...]}.
;; From the worktree root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-commands.clj
(ns samples-commands
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task spin]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [clojure.pprint]))

(def path "formal/test/spindel/oracle/log-sample-commands.edn")
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- held
  "Holds `w`'s gate while `(submit)` enqueues `n` items from other threads, then drains."
  [w n submit]
  (let [lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [r (try (let [r (submit)] (assert (wait-until #(= n (queued w)))) r)
                 (finally (hs/unlock! lk)))]
      (#'impl/process! w)
      (mapv #(if (future? %) (deref % 2000 ::timeout) %) r))))

(defn- fork-at [log n]
  (nth (keep-indexed (fn [i e] (when (= :fork-host (first (:item e))) i)) log) n))

(let [acc (atom [])
      r (vworld acc)
      out (atom {})]
  (core/with-world r
    (let [d (core/deferred) st (core/stream) sem (core/semaphore 1) s (core/signal 0)
          d2 (core/deferred) keep2 (core/in-world r d2)
          keep-s (core/in-world r s)
          left (core/fork! r)
          sl (core/signal left 0)
          right (core/fork! r)]
      (swap! out assoc
             :final [(core/deliver! d 1) (core/deliver! d 2)]
             :closed [(core/close! st) (core/close! st) (core/append! st 1)]
             :over-release (core/release-permit! sem)
             :kind (held r 2 #(let [h (deref (future (core/signal r 0)))] [(future (core/deliver! h 1))]))
             :released-handle (held r 1 #(let [f (future (core/deliver! d2 1))]
                                           (assert (wait-until (fn [] (= 1 (queued r)))))
                                           (core/release! d2)
                                           [f])))
      (let [orig @#'impl/closed?
            armed (atom true)]
        (with-redefs-fn {#'impl/closed? (fn [x]
                                          (when (and @armed (= (rw/g x rw/ID) (rw/g (impl/row-of keep-s) rw/ID)))
                                            (reset! armed false)
                                            @(future (core/release! keep-s)))
                                          (orig x))}
          #(swap! out assoc :after-snapshot (core/write! keep-s 1))))
      (let [lk (rw/g r rw/W-LOCK)]
        (hs/lock! lk)
        (try (let [h (deref (future (core/signal r 0)))]
               (assert (= 1 (queued r)))
               (swap! out assoc :unbound (core/deliver! h 1)))
             (finally (hs/unlock! lk)))
        (#'impl/process! r))
      (swap! out assoc :lineage (core/value (core/with-world right (task (core/write! sl 1))) 2000 ::timeout))
      (core/value (core/signal 0) 200 nil)
      (Thread/sleep 100)
      (let [rl (verify/log r)
            spec {:root {:log rl :kind :root :engine-id (core/world-id r)}
                  :left {:log (verify/log left) :kind :fork-host :from :root :at (fork-at rl 0) :engine-id (core/world-id left)}
                  :right {:log (verify/log right) :kind :fork-host :from :root :at (fork-at rl 1) :engine-id (core/world-id right)}}]
        (spit path (with-out-str (clojure.pprint/pprint {:spec spec :handle-events (verify/handle-events r)})))
        (prn :outcomes @out)
        (prn :divergences @acc)
        (prn :refused (for [[k {:keys [log]}] spec, e log :when (false? (:accepted e))] [k (:item e) (:reason e)]))
        (core/release-world! left) (core/release-world! right)))))
(shutdown-agents)
(System/exit 0)
