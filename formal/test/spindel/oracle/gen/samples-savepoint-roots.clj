;; §3.1 roots 5 and 6 (formal/savepoint-roots, docs/readings.md R3.1-3): oracle log samples 88-91.
;;
;; 88  the fidelity fixture "fork observes first": C, K and T form a cycle held only by K's pending publication
;;     (root 6); a host fork's first item observes C, which the fork collected before it (§8.1 F6); the parent
;;     observes C again and resumes the publication.
;; 89  the fidelity fixture "instance epoch": the second savepoint-cycle shape (K2 parks at once, K1 after `g`);
;;     an instance of K1's publication creates a signal and is released unborn; the parent resumes K1. K2's
;;     publication is still pending when the driver releases the root (T21's wind-down cancels K2's parked run).
;; 90  the fidelity fixture "release with a pending publication": the cycle is observed, then the root is released
;;     while K's publication is pending (T21's wind-down cancels K's parked run, root 6 empties; spindel#405).
;; 91  T28 and the derived world's collection: C awaits a fork-local task L and creates K, whose task T awaits C;
;;     K parks at a savepoint, C is let go (root 6 holds the cycle). A host fork's first entry runs
;;     `[:retire-local]` (L gets ::forked) and collects what only the parent's publication held.
;;
;; 88-90 run the reduced programs of the generated oracle's fixtures (seeds 20261206/20261205/20261207, program 0)
;; through the driver (since spindel#405 it disposes of no publication before the final release), against engine-v2
;; e98a3a1d. 91 is hand-written.
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test" "formal/test"]}' -M \
;;     -i formal/test/spindel/oracle/gen/samples-savepoint-roots.clj
;; Logs: log-sample-N-<world>.edn, and log-sample-N-family.edn ({world {:kind :from :at}}); registered in
;; oracle_test.clj (`savepoint-root-specs`).
(ns samples-savepoint-roots
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task task-with spin await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.generated.driver :as driver]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l true))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn- world-name [k] (if (keyword? k) (name k) (str "w" k)))

(defn- finish! [n family]
  (doseq [[k {:keys [log]}] family]
    (prn (dump! (str dir "log-sample-" n "-" (world-name k) ".edn") log)))
  (spit (str dir "log-sample-" n "-family.edn")
        (with-out-str (clojure.pprint/pprint (into (sorted-map-by #(compare (str %1) (str %2)))
                                                   (map (fn [[k v]] [(world-name k) (select-keys v [:kind :from :at])]))
                                                   family)))))

;; 88-90: the reduced fixture programs
(def instr (fn [[id world op args needs]] {:id id :world world :op op :args args :needs needs}))
(def programs
  {88 [[0 :root :savepoint-cycle [] #{}] [1 :root :observe [0] #{0}] [2 :root :fence [] #{1}]
       [3 :root :publication [0] #{0 2}] [4 :root :unobserve [1] #{1 3}] [5 :root :fence [] #{4}]
       [6 :root :fork [] #{5}] [7 6 :observe [0] #{6}] [8 6 :fence [] #{7 6}]
       [9 :root :observe [0] #{0 8}] [10 :root :resume [3 3] #{3 9}]]
   89 [[15 :root :deferred [] #{}] [16 :root :savepoint-cycle2 [15] #{15}] [17 :root :observe [16] #{16}]
       [18 :root :fence [] #{17}] [19 :root :unobserve [17] #{17 18}] [20 :root :deliver [15 29] #{15 19}]
       [21 :root :fence [] #{20}] [22 :root :publication [16] #{21 16}] [23 :root :instantiate [22] #{22}]
       [24 23 :signal [0] #{23}] [25 23 :release-world [] #{24 23}] [26 :root :observe [16] #{25 16}]
       [27 :root :resume [22 40] #{22 26}] [28 :root :read [16 #{[:ok [:k1 40]]}] #{27 16}]
       [29 :root :unobserve [26] #{28 26}]]
   90 [[0 :root :savepoint-cycle [] #{}] [1 :root :observe [0] #{0}]]})

;; the event each reduced program exists for, on its family's logs
(def scenario
  {88 (fn [fam] (gs/expect-item! (:log (fam :root)) :fork-host "88: a host fork")
        (gs/expect-item! (:log (fam 6)) :observe "88: the fork's first item observes C")
        (gs/expect-item! (:log (fam :root)) :resource-fire "88: the parent resumes the publication"))
   89 (fn [fam] (gs/expect-item! (:log (fam 23)) :create-source-top "89: the instance creates a signal")
        (gs/expect-no-item! (:log (fam 23)) :resource-fire "89: the instance is released unborn")
        (gs/expect-item! (:log (fam :root)) :resource-fire "89: the parent resumes K1"))
   90 (fn [fam] (gs/expect-item! (:log (fam :root)) #(and (= :arm (first %)) (= :savepoint (nth % 2 nil))) "90: K's publication")
        (gs/expect-no-item! (:log (fam :root)) :resource-fire "90: released while the publication is pending")
        (gs/expect-item! (:log (fam :root)) :release-world "90: the root is released"))})

(doseq [[n p] (sort programs)]
  (let [run (driver/run-program {:instructions (mapv instr p)}
                                {:inline? true :budget 64 :choices []}
                                (+ (System/nanoTime) 60000000000))]
    (prn :sample n :failures (mapv #(select-keys % [:kind :event :world]) (:failures run)))
    (gs/expect! (empty? (:failures run)) (str n ": the driver run has no failure") {:failures (:failures run)})
    ((scenario n) (:family run))
    (finish! n (:family run))))

;; 91: T28 and the derived world's collection
(defn- in [w g] (core/with-world w (g)))
(defn- settle [] (Thread/sleep 80))
(defn- vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

(let [acc (atom [])
      w (vworld acc)
      pub (promise)]
  (core/install-handlers! w {:sp (fn [p] (deliver pub p))})
  (let [d (in w #(core/deferred))
        s (in w #(core/signal 0))
        lt (in w #(task-with {:fork-local? true} (await d)))
        self (atom nil)
        c (in w #(spin (let [k (task (let [_t (task (await @self))]
                                       [:k (core/savepoint :sp 0)]))]
                         (let [a (await lt) b (await k)] [a b]))))
        _ (reset! self c)
        stop (in w #(core/observe! c (fn [_ _])))]
    (settle)
    (stop)
    (settle)
    (reset! self nil)
    (let [child (core/fork! w)]
      (core/write! (core/in-world child s) 1)
      (settle)
      (core/release-world! child)
      (core/release-world! w)
      (settle)
      (let [root-log (verify/log w)
            at (first (keep-indexed (fn [i e] (when (= :fork-host (first (:item e))) i)) root-log))]
        (prn :sample 91 :pending (some? (deref pub 10 nil)) :divergences @acc)
        (gs/expect! (realized? pub) "91: K's publication is pending")
        (gs/expect! at "91: a host fork")
        (gs/expect! (= :retire-local (first (:item (first (verify/log child))))) "91: the fork's first entry runs T28")
        (gs/expect-agrees! acc "91")
        (finish! 91 {:root {:kind :root :log root-log}
                     :child {:kind :fork-host :from :root :at at :log (verify/log child)}})))))

(shutdown-agents)
