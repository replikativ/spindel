;; §4.3 routers (PR 10(b)): oracle log samples of `pub`/`sub`, replayed strictly in oracle_test `router-samples`.
;;
;; :eof     a router over a stream: two subs, routed elements, the source's end (the worker's T12 runs the
;;          obligation, trigger (a)), a late sub (an alias of T), then the release
;; :scope   a body makes a router and a sub, then leaves its scope by a throw: T16 runs the obligation with the
;;          reply still pending (trigger (c), `:cancelled`; the reply gets an alias of T)
;; :release a running router at T21: the wind-down runs its obligation in phase :release (trigger (b))
;; :fork    a fork of a world with a running router: each world serves its own copy; the child subscribes
;;          and appends, then both are released (supply on each world's own items)
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-router.clj
;; Output: log-sample-router.edn, {:samples {name {:spec {world {:log :kind :from :at :engine-id}}}}}.
(ns samples-router
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.pubsub :as ps]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.testing.verify :as verify]
            [clojure.pprint]))

(def path "formal/test/spindel/oracle/log-sample-router.edn")
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- settle [] (Thread/sleep 150))
(defn- drain [pos] (core/value (as/into [] pos) 3000 ::timeout))
(defn- fork-at [log n] (nth (keep-indexed (fn [i e] (when (= :fork-host (first (:item e))) i)) log) n))
(defn- root-spec [w] {:root {:log (verify/log w) :kind :root :engine-id (core/world-id w)}})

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
    (swap! out assoc :fork {:spec {:root {:log rl :kind :root :engine-id (core/world-id w)}
                                   :child {:log (verify/log child) :kind :fork-host :from :root :at (fork-at rl 0)
                                           :engine-id (core/world-id child)}}})))

(spit path (with-out-str (clojure.pprint/pprint {:samples @out})))
(prn :router-samples (into {} (for [[k {:keys [spec]}] @out]
                                [k (into {} (for [[wk {:keys [log]}] spec]
                                              [wk (frequencies (keep #(let [h (first (:item %))] (when (#{:router-create :router-create-top :router-sub :router-serve :router-stage} h) h)) log))]))]))
     :divergences @acc)
(shutdown-agents)
