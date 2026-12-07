;; §4.3 routers (PR 10(b)): oracle log samples of `pub`/`sub`, replayed strictly in oracle_test `router-samples`.
;;
;; :eof     a router over a stream: two subs, routed elements, the source's end (the worker's T12 runs the
;;          obligation, trigger (a)), a late sub (an alias of T), then the release
;; :scope   a body makes a router and a sub, then leaves its scope by a throw: T16 runs the obligation with the
;;          reply still pending (trigger (c), `:cancelled`; the reply gets an alias of T)
;; :release a running router at T21: the wind-down runs its obligation in phase :release (trigger (b))
;; :fork    a fork of a world with a running router: each world serves its own copy; the child subscribes
;;          and appends, then both are released (supply on each world's own items)
;; :unborn  B3's trace: a fork-local task owns a running router with a pending reply, a savepoint is taken, an
;;          instance of it is released unborn (E4): T28 at its first gate entry, the obligation owed and dropped
;;          (no supply, no alias)
;; :activate the same trace, activated: the owed obligation runs on the activation's `[:resource-fire]` entry,
;;          `:cancelled` in phase :live, before the fire
;; :cancel-unborn  an ordinary task owns a running router with a pending reply and parks; a separate task takes a
;;          savepoint; the host cancels the owner's handle rebound into the unborn instance (T14 reaches the worker:
;;          the obligation is owed), then the instance is discarded (E4: dropped, no supply)
;; :cancel-activate the same, activated: the owed obligation runs on the activation's `[:resource-fire]` entry
;; :cancel-refused the router in the task that takes the savepoint, its rebound handle cancelled before activation:
;;          the activation is refused (`:missing`), the obligation stays owed, the discard drops it
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-router.clj
;; Output: log-sample-router.edn, {:samples {name {:spec {world {:log :kind :from :at :engine-id}}}}}.
(ns samples-router
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.pubsub :as ps]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.testing.verify :as verify]
            [clojure.pprint]))

(def path "formal/test/spindel/oracle/log-sample-router.edn")
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- settle [] (Thread/sleep 150))
(defn- drain [pos] (core/value (as/into [] pos) 3000 ::timeout))
(defn- fork-at [log n] (nth (keep-indexed (fn [i e] (when (= :fork-host (first (:item e))) i)) log) n))
(def ^:private fmt verify/proj-format)   ; each world's header carries the projection format
(defn- root-spec [w] {:root {:log (verify/log w) :kind :root :engine-id (core/world-id w) :proj-format fmt}})

(def acc (atom []))
(def out (atom {}))

;; :eof
(let [w (vworld acc)]
  (core/with-world w
    (let [bus (core/stream)
          p (ps/pub (core/position bus) :t)
          a (core/value (ps/sub p :a) 3000 ::timeout)
          b (core/value (ps/sub p :b) 3000 ::timeout)]
      (core/append! bus {:t :a :x 1})
      (core/append! bus {:t :b :x 2})
      (core/append! bus {:t :c :x 3})
      (core/close! bus)
      (prn :eof (drain a) (drain b) (drain (core/value (ps/sub p :late) 3000 ::timeout)))))
  (settle)
  (core/release-world! w)
  (settle)
  (swap! out assoc :eof {:spec (root-spec w)}))

;; :scope
(let [w (vworld acc)]
  (core/with-world w
    (let [bus (core/stream)
          box (atom nil)
          t (task (try (core/with-scope
                         (let [p (ps/pub (core/position bus) :t)]
                           (reset! box (ps/sub p :a))
                           (throw (ex-info "leave" {}))))
                       (catch Exception _ :left)))]
      (prn :scope (core/value t 3000 ::timeout)
           (try (drain (core/value @box 3000 ::timeout)) (catch Exception e (:type (ex-data e)))))))
  (settle)
  (core/release-world! w)
  (settle)
  (swap! out assoc :scope {:spec (root-spec w)}))

;; :release
(let [w (vworld acc)]
  (core/with-world w
    (let [bus (core/stream)
          p (ps/pub (core/position bus) :t)
          a (core/value (ps/sub p :a) 3000 ::timeout)]
      (core/append! bus {:t :a})
      (settle)
      (core/release-world! w)
      (settle)
      (prn :release (try (drain a) (catch Exception e (:type (ex-data e)))))))
  (swap! out assoc :release {:spec (root-spec w)}))

;; :fork
(let [w (vworld acc)
      {:keys [bus p]} (core/with-world w
                        (let [bus (core/stream) p (ps/pub (core/position bus) :t)]
                          (core/value (ps/sub p :a) 3000 ::timeout)
                          {:bus bus :p p}))
      _ (settle)
      child (core/fork! w)]
  (core/with-world child
    (let [cbus (core/in-world child bus)
          s (core/value (ps/sub p :b) 3000 ::timeout)]
      (core/append! cbus {:t :b :x 1})
      (core/close! cbus)
      (prn :fork-child (drain s))))
  (core/with-world w (core/append! bus {:t :a :x 0}))
  (settle)
  (core/release-world! child)
  (core/release-world! w)
  (settle)
  (let [rl (verify/log w)]
    (swap! out assoc :fork {:spec {:root {:log rl :kind :root :engine-id (core/world-id w) :proj-format fmt}
                                   :child {:log (verify/log child) :kind :fork-host :from :root :at (fork-at rl 0)
                                           :engine-id (core/world-id child) :proj-format fmt}}})))

;; :unborn and :activate (B3's trace)
(defn- arm-at [log] (last (keep-indexed (fn [i e] (when (= [:arm :savepoint] [(first (:item e)) (nth (:item e) 2 nil)]) i)) log)))
(defn- unborn-instance
  "A world whose fork-local task owns a running router with a pending reply, a savepoint taken there, and an
  instance of it: [w i]."
  []
  (let [w (vworld acc) pubs (atom [])
        bus (core/with-world w (core/stream))
        holder (promise)
        _ (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        _ (core/with-world w (engine/task-with {:fork-local? true}
                                               (let [p (ps/pub (core/position bus) :t)] (deliver holder p) (await (core/deferred)))))
        p (deref holder 5000 nil)
        latch (promise) held (promise)
        holder-f (future (with-held-gate [w] (deliver held true) @latch :ok))]
    @held
    (core/with-world w (ps/sub p :a))
    (core/with-world w (task (core/savepoint :s nil)))
    (deliver latch true) @holder-f
    (loop [n 0] (when (and (empty? @pubs) (< n 300)) (Thread/sleep 10) (recur (inc n))))
    [w (core/instantiate (first @pubs))]))
(defn- instance-spec [w i]
  (let [rl (verify/log w)]
    {:root {:log rl :kind :root :engine-id (core/world-id w) :proj-format fmt}
     :inst {:log (verify/log i) :kind :instance :from :root :at (arm-at rl) :engine-id (core/world-id i) :proj-format fmt}}))

(let [[w i] (unborn-instance)]
  (core/release-world! i)
  (settle)
  (core/release-world! w)
  (settle)
  (prn :unborn (mapv (comp first :item) (verify/log i)))
  (swap! out assoc :unborn {:spec (instance-spec w i)}))

(let [[w i] (unborn-instance)]
  (core/host-call! i (fn [] nil))
  (core/activate! i 1)
  (settle)
  (core/release-world! i)
  (core/release-world! w)
  (settle)
  (prn :activate (mapv (comp first :item) (verify/log i)))
  (swap! out assoc :activate {:spec (instance-spec w i)}))

;; :cancel-unborn and :cancel-activate (a host T14 in the unborn instance)
(defn- parked-owner-instance
  "A world whose ordinary task owns a running router with a pending reply and parks, a savepoint taken in a
  separate task, an instance of it, and the owner's handle rebound into the instance: [w i t]."
  []
  (let [w (vworld acc) pubs (atom [])
        bus (core/with-world w (core/stream))
        holder (promise)
        _ (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        t (core/with-world w (task (let [p (ps/pub (core/position bus) :t)] (deliver holder p) (await (core/deferred)))))
        p (deref holder 5000 nil)
        latch (promise) held (promise)
        holder-f (future (with-held-gate [w] (deliver held true) @latch :ok))]
    @held
    (core/with-world w (ps/sub p :a))
    (core/with-world w (task (core/savepoint :s nil)))
    (deliver latch true) @holder-f
    (loop [n 0] (when (and (empty? @pubs) (< n 300)) (Thread/sleep 10) (recur (inc n))))
    (let [i (core/instantiate (first @pubs))]
      [w i (core/in-world i t)])))

(let [[w i t] (parked-owner-instance)]
  (core/cancel-task! t)
  (settle)
  (core/release-world! i)
  (settle)
  (core/release-world! w)
  (settle)
  (prn :cancel-unborn (mapv (comp first :item) (verify/log i)))
  (swap! out assoc :cancel-unborn {:spec (instance-spec w i)}))

(let [[w i t] (parked-owner-instance)]
  (core/cancel-task! t)
  (settle)
  (core/activate! i 1)
  (settle)
  (core/release-world! i)
  (core/release-world! w)
  (settle)
  (prn :cancel-activate (mapv (comp first :item) (verify/log i)))
  (swap! out assoc :cancel-activate {:spec (instance-spec w i)}))

;; :cancel-refused (the reviewer's trace): the router is created in the task that takes the savepoint; its handle
;; rebound into the instance is cancelled before activation (the obligation owed, the savepoint no longer armed), so
;; the activation is refused (:missing) and the instance stays unborn; the discard drops the obligation
(let [w (vworld acc) pubs (atom [])
      bus (core/with-world w (core/stream))
      holder (promise)
      _ (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
      t (core/with-world w (task (let [p (ps/pub (core/position bus) :t)] (deliver holder p) (core/savepoint :s nil))))
      _ (deref holder 5000 nil)
      _ (loop [n 0] (when (and (empty? @pubs) (< n 300)) (Thread/sleep 10) (recur (inc n))))
      i (core/instantiate (first @pubs))]
  (core/cancel-task! (core/in-world i t))
  (settle)
  (prn :cancel-refused-activate (core/activate! i 1))
  (settle)
  (core/release-world! i)
  (settle)
  (core/release-world! w)
  (settle)
  (prn :cancel-refused (mapv (juxt (comp first :item) :accepted) (verify/log i)))
  (swap! out assoc :cancel-refused {:spec (instance-spec w i)}))

(spit path (with-out-str (clojure.pprint/pprint {:samples @out})))
(prn :router-samples (into {} (for [[k {:keys [spec]}] @out]
                                [k (into {} (for [[wk {:keys [log]}] spec]
                                              [wk (frequencies (keep #(let [h (first (:item %))] (when (#{:router-create :router-create-top :router-sub :router-serve :router-stage} h) h)) log))]))]))
     :divergences @acc)
(shutdown-agents)
