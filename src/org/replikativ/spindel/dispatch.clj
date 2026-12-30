(ns org.replikativ.spindel.dispatch
  "Optional JVM scheduling across groups of worlds. An account is one
   place in the rotation, independent of the number of worlds sharing it."
  (:require [org.replikativ.spindel.impl.host :as host]
            [replikativ.logging :as log])
  (:import [java.io Closeable]
           [java.util.concurrent CountDownLatch Executor RejectedExecutionException]
           [java.util.concurrent.atomic AtomicReference]))

(set! *warn-on-reflection* true)

(defprotocol ^:no-doc Accounts
  (account [dispatcher]
    "A new Executor. Share the same instance across a group of worlds
     using :executor. Forks inherit it. A second call creates a separate
     account, so keep allocation under host control."))

;; Only active accounts appear in ring. Each owns one FIFO line.
(def ^:private empty-q {:ring clojure.lang.PersistentQueue/EMPTY :lines {}})

(defn- admit [{:keys [lines] :as q} a x]
  (cond-> (update-in q [:lines a] (fnil conj clojure.lang.PersistentQueue/EMPTY) x)
    (not (contains? lines a)) (update :ring conj a)))

(defn- select-one [{:keys [ring lines]}]
  (when-let [a (peek ring)]
    (let [line (lines a) left (pop line) others (pop ring)]
      [(peek line)
       (if (seq left)
         {:ring (conj others a) :lines (assoc lines a left)}
         {:ring others :lines (dissoc lines a)})])))

(defn- start! [backend ^Runnable r]
  ;; One submission can be outside the rotation awaiting worker entry.
  ;; Waiting for return here could deadlock a synchronous cross-world call.
  (let [entered (CountDownLatch. 1)
        work (fn [] (.countDown entered) (.run r))]
    (loop [reported? false]
      (when-let [failure (try (host/execute-surely! backend work) nil (catch Throwable t t))]
        ;; Neither the executor nor its fallback claimed this accepted item.
        (when-not reported?
          (try (log/error ::launch-failed {:error failure}) (catch Throwable _)))
        (try (Thread/sleep 100) (catch InterruptedException _))
        (recur true)))
    (loop []
      (when-not (try (.await entered) true (catch InterruptedException _ false))
        (recur)))))

(defn- open-dispatcher [backend]
  (let [lock (Object.)
        state (volatile! empty-q)
        closed? (volatile! false)
        take-next (fn []
                    (locking lock
                      (loop []
                        (if-let [[ticket remaining] (select-one @state)]
                          (do (vreset! state remaining)
                              ;; A persistent queue can retain a popped prefix.
                              (.getAndSet ^AtomicReference ticket nil))
                          (when-not @closed?
                            (try (.wait lock) (catch InterruptedException _))
                            (recur))))))]
    (-> (Thread/ofPlatform) (.inheritInheritableThreadLocals false)
        (.name "spindel-dispatch") (.daemon true)
        (.start (fn [] (loop []
                         (when-let [r (take-next)]
                           (start! backend r)
                           (recur))))))
    (reify
      Accounts
      (account [_]
        (let [a (Object.)]
          (reify Executor
            (execute [_ r]
              (java.util.Objects/requireNonNull r)
              (locking lock
                (when @closed? (throw (RejectedExecutionException. "Dispatcher closed")))
                (vreset! state (admit @state a (AtomicReference. r)))
                (.notify lock))))))
      Closeable
      (close [_]
        (locking lock
          (vreset! closed? true)
          (.notify lock))))))

(defn dispatcher
  "Start one daemon launcher. It selects submissions FIFO within an
   account and round-robin across nonempty accounts. Workers run on
   Spindel's default executor. This orders worker entry, not user code,
   CPU shares or work inside a world. Inline turns bypass the executor.
   Default offloads and op starts share the account with drainers.

   Keep the dispatcher open until all its worlds have completed. Close
   stops admission and lets queued work drain asynchronously. It neither
   joins nor cancels worlds. As for any executor, admission needs a host
   limit on producers and progress assumes workers can start (H2)."
  ^Closeable []
  (open-dispatcher (host/executor)))
