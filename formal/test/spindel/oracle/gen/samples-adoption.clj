;; Adoption follows the model (phase-d design §1.2 R2/R3): oracle log samples 68-74.
;;
;; 68  w: two interrupted reruns that do not re-create. Run 1 spawns two tasks; runs 2 and 3 do not, and park on
;;     an empty mailbox (a wait edge: no baseline). The second cut replaces the adoption basis with the empty
;;     suffix: the task nothing else retains is cancelled in that dispatch item (Rule R); the one another
;;     computation awaits keeps running.
;; 69  w: a kind mismatch then a rerun. Body sources share site -1: run 1 creates a signal (ord 0) and a mailbox
;;     (ord 1); run 2 creates only the mailbox, at ord 0, which rejects the signal (T1: same kind) and is a new
;;     source; the signal stays in the adoption basis until the run's T12. Run 3 readopts the mailbox. The runs
;;     complete (no await after the re-entry site: an awaited deferred there leaves an engine baseline the model
;;     does not have, a separate divergence).
;; 70  w: a task with changed captures and a sequence with a changed initial state: the spawn and the link
;;     creation are fresh rows; the predecessors stay in the adoption basis (no cancel in the spawn's item) until
;;     the run's T12 (its complete item) cancels the task and releases both.
;; 71  w: the cut keeps baselines only for edges that have one (`bases-of` over `has-base`: tracks, awaits of
;;     signals and cells, delivered awaits re-armed with their result). Run 1 awaits a computation (delivered),
;;     tracks a signal and awaits a deferred (pending) after its re-entry site; run 2 does none of it and parks on a
;;     mailbox take (a wait edge). The dispatch item keeps the baselines of the signal and the computation only.
;; 72  w: demotion of parked computations that never completed and have a handle (§3.3): observe, then unobserve.
;;     x awaits a deferred: its run retires at the cancel, the epoch does not step, the validity fails (the
;;     edge never consumed a version). z tracks a signal and parks on a mailbox take: its validity is the
;;     consumed track. (A run kept in cleanup is left out: the engine keeps C.run on the idle computation,
;;     the model clears it, a separate divergence.)
;; 73  w: an idle computation keeps no run (§3.4); a run of it in cleanup keeps it as a tombstone (§3.2). y awaits
;;     a deferred inside a `finally`: observe, unobserve, the demotion leaves C.run none while the run is in
;;     cleanup. h parks on an offload that acknowledges its cancellation late: observe, unobserve (its run stays
;;     in cleanup), observe again while the cleanup is pending (a fresh run starts), then the offloads return.
;; 74  w: every cleanup run keeps its computation (the model's `cleanup-base`: a run's stored rows hold R.of). y
;;     parks on a late-acknowledging offload: observe, unobserve (run 1 in cleanup), observe, unobserve (run 2
;;     in cleanup too), its last handle goes; run 2's cleanup ends first, then run 1's. y stays until both retired.
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/oracle/gen/samples-adoption.clj
;; Generated logs are registered in oracle_test.clj (`adoption-specs`).
(ns samples-adoption
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin task track await aseq take! offload]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- in [w g] (core/with-world w (g)))
(defn- ins [w tag & [accepted?]] (mapv :item (gs/entries (verify/log w) tag (if (nil? accepted?) true accepted?))))

(defn finish! [n w acc]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)) "the world completes")
  (prn (dump! (str dir "log-sample-" n "-w.edn") (verify/log w)))
  (prn :sample n :divergences @acc))

;; 68
(let [acc (atom []) w (vworld acc) held (atom nil)
      [s c o] (in w #(let [s (core/signal 0)
                           mb (core/mailbox)
                           c (spin (let [v (iv/get-new (track s))]
                                     (when (zero? v)
                                       (task (take! mb))
                                       (reset! held (task (take! mb))))
                                     (take! mb)))]
                       (core/observe! c (fn [_ _]))
                       [s c (spin (await @held))]))]
  (core/observe! o (fn [_ _]))
  (core/write! s 1)
  (core/write! s 2)
  (gs/expect! (and (= 2 (count (ins w :spawn))) (= 2 (count (ins w :dispatch)))) "68: run 1 spawns two tasks, two reruns do not re-create")
  (gs/expect-agrees! acc "68")
  (finish! 68 w acc))

;; 69
(let [acc (atom []) w (vworld acc)
      [s c] (in w #(let [s (core/signal 0)]
                     [s (spin (let [v (iv/get-new (track s))
                                    a (when (zero? v) (core/signal 0))
                                    m (core/mailbox)]
                                v))]))]
  (core/observe! c (fn [_ _]))
  (core/write! s 1)
  (core/write! s 2)
  (let [ms (mapv peek (filter #(= :mailbox (nth % 2)) (ins w :create-source)))]
    (gs/expect! (and (= 3 (count ms)) (not= (ms 0) (ms 1)) (= (ms 1) (ms 2)))
                "69: run 2's mailbox rejects the signal (a new source), run 3 readopts it"))
  (gs/expect! (= 3 (count (ins w :complete))) "69: the runs complete")
  (gs/expect-agrees! acc "69")
  (finish! 69 w acc))

;; 70
(let [acc (atom []) w (vworld acc)
      [s c] (in w #(let [s (core/signal 0)
                         never (core/deferred)]
                     [s (spin (let [v (iv/get-new (track s))
                                    k (task (await never) v)
                                    xs (aseq [n v] [n (inc n)])]
                                v))]))]
  (core/observe! c (fn [_ _]))
  (core/write! s 1)
  (let [ks (mapv #(nth % 3) (ins w :spawn)) ls (mapv peek (ins w :create-link))]
    (gs/expect! (and (= 2 (count ks)) (apply distinct? ks) (= 2 (count ls)) (apply distinct? ls))
                "70: the changed spawn and link creation are fresh rows"))
  (gs/expect-agrees! acc "70")
  (finish! 70 w acc))

;; 71
(let [acc (atom []) w (vworld acc)
      s (in w #(let [s (core/signal 0)
                     t (core/signal 0)
                     d (core/deferred)
                     mb (core/mailbox)
                     y (spin (iv/get-new (track t)))
                     c (spin (let [v (iv/get-new (track s))]
                               (when (zero? v)
                                 (await y)
                                 (iv/get-new (track t))
                                 (await d))
                               (take! mb)))]
                 (core/observe! c (fn [_ _]))
                 s))]
  (core/write! s 1)
  (let [is (mapv :item (verify/log w))
        d (first (keep-indexed (fn [i x] (when (= :dispatch (first x)) i)) is))]
    (gs/expect! (and d (some #(= :take (first %)) (drop d is))) "71: the rerun parks on a mailbox take (a wait edge)"))
  (gs/expect-agrees! acc "71")
  (finish! 71 w acc))

;; 72
(let [acc (atom []) w (vworld acc)
      [x z] (in w #(let [d (core/deferred)
                         t (core/signal 0)
                         mb (core/mailbox)]
                     [(spin (await d))
                      (spin (iv/get-new (track t)) (take! mb))]))]
  (doseq [c [x z]] ((core/observe! c (fn [_ _]))))
  (gs/expect! (= 2 (count (ins w :unobserve))) "72: both parked computations are demoted")
  (gs/expect-agrees! acc "72")
  (finish! 72 w acc)
  (prn :kept (every? some? [x z])))

;; 73
(defn- hold-until [started p]
  (fn []
    (deliver started true)
    (while (not (realized? p)) (try (Thread/sleep 1) (catch InterruptedException _)))
    :held))
(let [acc (atom []) w (vworld acc)
      started (promise) hold (promise) seen (promise)
      [y h] (in w #(let [d (core/deferred)]
                     [(spin (try (await d) (finally nil)))
                      (spin (offload (hold-until started hold)))]))]
  ((core/observe! y (fn [_ _])))
  (let [u (core/observe! h (fn [_ _]))]
    (deref started 2000 nil)
    (u))
  (core/observe! h (fn [v _] (deliver seen v)))
  (Thread/sleep 50)
  (deliver hold true)
  (assert (= :held (deref seen 2000 :timeout)) "the fresh run completes")
  (Thread/sleep 50)
  (gs/expect-item! (verify/log w) :finalize "73: y's demoted run runs its finally in cleanup")
  (gs/expect-item! (verify/log w) :resource-fire "73: h's first offload returns after its run was cancelled" false)
  (gs/expect-agrees! acc "73")
  (finish! 73 w acc)
  (prn :kept (every? some? [y h])))

;; 74
(let [acc (atom []) w (vworld acc)
      [s1 h1 s2 h2] (repeatedly 4 promise)
      pairs (atom [[s1 h1] [s2 h2]])
      pick! (fn [] (let [[s h] (first @pairs)] (swap! pairs rest) (hold-until s h)))
      y (in w #(spin (offload (pick!))))]
  (let [u (core/observe! y (fn [_ _]))] (deref s1 2000 nil) (u))
  (let [u (core/observe! y (fn [_ _]))] (deref s2 2000 nil) (u))
  (core/release! y)
  (deliver h2 true)
  (Thread/sleep 100)
  (deliver h1 true)
  (Thread/sleep 100)
  (gs/expect-item! (verify/log w) :handle-drop "74: y's last handle goes")
  (gs/expect! (= (reverse (mapv peek (ins w :arm))) (mapv second (ins w :resource-fire false)))
              "74: both runs end in cleanup, run 2's first")
  (gs/expect-agrees! acc "74")
  (finish! 74 w acc))
