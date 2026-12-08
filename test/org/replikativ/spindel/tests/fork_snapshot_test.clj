(ns org.replikativ.spindel.tests.fork-snapshot-test
  "Fork = snapshot (design note and addendum, 2026-12-03): everything a fork
   could see at its cut stays visible and usable there until it ends;
   handle collection reclaims only rows a world created itself; `release!`
   is handle-local; a `Ref` is not an allowance. The review's repros and
   probes (codex-1203), in production and the registry modes."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:private modes [{} {:verify-rows? true} {:verify? true}])

(defn- vworld [opts div]
  (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div)))))

(defn- released? [f]
  (boolean (= ::core/released (:type (ex-data (try (f) nil (catch clojure.lang.ExceptionInfo e e)))))))

(defn- gc-until [f]
  (loop [n 0]
    (when (and (< n 100) (not (f)))
      (System/gc) (Thread/sleep 20) (recur (inc n))))
  (f))

(defn- copied? [w id] (core/host-call! w #(contains? (rw/g w rw/W-FWD) id)))
(defn- row-id [w h] (core/host-call! w #(rw/g (engine/row-of h) rw/ID)))

(defn- capture-carrier
  "Runs `make` and returns [result action]: the collection action of the
   carrier registered on this thread meanwhile (nil when none was)."
  [make]
  (let [register hs/on-collect! actions (atom []) thread (Thread/currentThread)
        r (with-redefs [hs/on-collect!
                        (fn [x action]
                          (if (and (instance? org.replikativ.spindel.impl.engine.Carrier x)
                                   (identical? thread (Thread/currentThread)))
                            (swap! actions conj action)
                            (register x action)))]
            (make))]
    [r (last @actions)]))

;; ---------------------------------------------------------------------------
;; The #414 round-2 repros

(defn- lineage-setup [opts div]
  (let [root (vworld opts div)
        s (core/signal root 7)
        child (core/fork! root)
        a (core/in-world child s)
        slot (volatile! a)
        n (atom 0)
        seen (atom [])]
    (core/write! a 8)
    (let [id (row-id child a)
          c (core/with-world child
              (spin (swap! n inc)
                    (if-let [h @slot] (iv/get-new (track h)) :gone)))]
      ((core/observe! c (fn [v _] (swap! seen conj v))))
      (vreset! slot nil)
      (let [grandchild (core/fork! child)]
        {:root root :child child :grandchild grandchild :id id
         :alias (hs/weak (core/in-world grandchild s))
         :c (core/in-world grandchild c) :seen seen :n n}))))

(deftest fork-lineage-reuses-the-grandchilds-cut
  ;; r2 #5: the grandchild's transient alias dies; the grandchild keeps the
  ;; child's write at its cut and reuses the cache, with no copy of its own
  ;; before the relink
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            {:keys [root grandchild id alias c seen n]} (lineage-setup opts div)]
        (is (gc-until #(nil? (hs/deref-weak alias))))
        (Thread/sleep 50)
        (is (false? (copied? grandchild id)) "no grandchild copy before the relink")
        (is (= 8 (core/value c 3000 ::timeout)))
        (is (= 1 @n) "one run")
        (is (= [8] @seen))
        (is (empty? @div) (str (vec (take 2 @div))))
        (core/release-world! root)))))

(defn- transient-write [child s]
  (let [h (core/in-world child s)]
    (core/write! h 8)
    [(hs/weak h) (row-id child h)]))

(deftest fork-reacquire-keeps-the-fork-write
  ;; r2 should-fix: a fork alias writes and is collected; another alias from
  ;; the root's live handle writes again, and the cache tracks it once
  (doseq [opts [{} {:verify? true}]]
    (testing (pr-str opts)
      (let [findings (atom [])
            w (vworld opts findings)
            s (core/signal w 7)
            child (core/fork! w)
            [weak-h _] (transient-write child s)]
        (is (gc-until #(nil? (hs/deref-weak weak-h))))
        (let [h (core/in-world child s)
              counter (atom 0)
              seen (atom [])
              c (core/with-world child
                  (spin (swap! counter inc) (iv/get-new (track h))))
              observe #(core/observe! c (fn [v _] (swap! seen conj v)))]
          (core/write! h 9)
          ((observe))
          ((observe))
          (is (= [9 9] @seen))
          (is (= 1 @counter) "one run")
          (is (= 7 (core/value s 3000 ::timeout)) "the root is untouched")
          (is (= 9 (core/value h 3000 ::timeout)))
          (when (:verify? opts)
            (is (= 2 (count (filter #(= :write (first (:item %))) (verify/log child))))
                "both writes are journaled"))
          (is (empty? @findings) (str (vec (take 2 @findings)))))
        (core/release-world! w)))))

(deftest an-unused-alias-copies-nothing
  ;; r2 alias-copy: creating and collecting an alias never copies the row
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [root (core/world opts)
            source (core/signal root :value)
            child (core/fork! root)
            id (row-id root source)
            alias (hs/weak (core/in-world child source))]
        (is (gc-until #(nil? (hs/deref-weak alias))))
        (Thread/sleep 50)
        (is (false? (copied? child id)))
        (is (= :value (core/value (core/in-world child source))))
        (is (false? (copied? child id)) "a host read copies nothing either")
        (core/release-world! root)))))

;; ---------------------------------------------------------------------------
;; P1–P3

(defn- signal-with-ref [p]
  (let [[s action] (capture-carrier #(core/with-world p (core/signal :value)))]
    {:ref (core/world-ref s) :wrapper (hs/weak s) :action action}))

(deftest p1-a-ref-of-a-collected-wrapper-fails-at-its-first-operation
  ;; A4: once the only wrapper's carrier is collected, a ref's alias fails
  ;; ::released at its first operation, before and after the drop job
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            {:keys [ref wrapper action]} (with-redefs [hs/metadata-later! (fn [& _] nil)]
                                           ;; the drop job is held back below
                                           (signal-with-ref p))]
        (is (gc-until #(nil? (hs/deref-weak wrapper))))
        (is (some? action))
        (let [alias (core/resolve-ref p ref)]
          (is (released? #(core/value alias)) "before its drop job"))
        (verify/run-collection-action! action) ; the (late) collection action
        (Thread/sleep 50)
        (is (released? #(core/value (core/resolve-ref p ref))) "after it")
        (core/release-world! p)))))

(deftest p1-a-pinned-row-reacquires-from-a-ref
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            p (vworld opts div)
            s (core/with-world p (core/signal :value))
            ref (core/world-ref s)
            id (row-id p s)
            _ (core/pin! s)
            wrapper (hs/weak s)]
        (is (gc-until #(nil? (hs/deref-weak wrapper))))
        (Thread/sleep 50)
        (let [alias (core/resolve-ref p ref)]
          (is (= :value (core/value alias)))
          (core/write! alias :next)
          (is (= :next (core/value (core/resolve-ref p ref)))))
        (is (>= 1 (core/host-call! p #(rw/gl (engine/row-of (core/resolve-ref p ref)) rw/HANDLES)))
            "one generation at a time")
        (when (:verify? opts)
          (is (some #(= [:handle-new id] (:item %)) (verify/log p)) "the new generation is journaled"))
        (is (empty? @div) (str (vec (take 2 @div))))
        (core/release-world! p)))))

(deftest p2-release-is-handle-local
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            s (core/with-world p (core/signal 1))
            r (core/world-ref s)
            c (core/fork! p)
            b (core/in-world c s)]
        (core/release! s)
        (is (nil? (core/release! s)) "idempotent")
        (is (released? #(core/value s)) "the released object fails")
        (is (released? #(core/in-world c s)) "and cannot be rebound")
        (is (= 1 (core/value b)) "the fork's alias works")
        (is (= 1 (core/value (core/resolve-ref c r))) "so does a ref in the fork")
        (core/write! b 2)
        (is (= 2 (core/value b)))
        (core/release-world! c)
        (core/release-world! p)))))

(deftest p3-a-read-copies-nothing-a-track-links
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            s (core/with-world p (core/signal 1))
            c (core/fork! p)
            id (row-id p s)
            a (core/in-world c s)]
        (is (= 1 (core/value a)))
        (is (false? (copied? c id)) "a host read")
        (is (= :x (core/with-world c (core/value (spin (track a) :x)))))
        (is (true? (copied? c id)) "a track links an edge: a write")
        (core/release-world! c)
        (core/release-world! p)))))

;; ---------------------------------------------------------------------------
;; Review blocking 1: the cut keeps untouched debtors

(deftest b1-an-untouched-weak-debtor-stays-for-the-forks
  ;; An idle computation in A tracked a signal read through a host slot.
  ;; Forks B and C never touch it; A clears the slot and drops the signal's
  ;; last alias. B and C still validate against their cut: no rerun.
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            a (vworld opts div)
            runs (atom 0)
            slot (volatile! nil)
            [c sw] (core/with-world a
                     (let [s (core/signal 7)]
                       (vreset! slot s)
                       [(spin (swap! runs inc) (if-let [h @slot] (iv/get-new (track h)) :gone))
                        (hs/weak s)]))]
        ((core/observe! c (fn [_ _])))
        (let [b (core/fork! a) cc (core/fork! a)
              cb (core/in-world b c) ccc (core/in-world cc c)]
          (vreset! slot nil)
          (is (gc-until #(nil? (hs/deref-weak sw))))
          (Thread/sleep 50)
          (is (= 7 (core/value cb 3000 ::timeout)))
          (is (= 7 (core/value ccc 3000 ::timeout)))
          (is (= 1 @runs) "neither fork reruns")
          (is (= :gone (core/value c 3000 ::timeout)) "the creating world reclaimed its row")
          (is (= 2 @runs))
          (is (empty? @div) (str (vec (take 2 @div))))
          (doseq [w [b cc a]] (core/release-world! w)))))))

;; ---------------------------------------------------------------------------
;; Review blocking 2: T21 ends inherited admission, with detach and close

(deftest b2-release-closes-an-inherited-computations-sources-locally
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            a (vworld opts div)
            made (atom nil)
            c (core/with-world a
                (spin (let [s (core/signal :inner)] (reset! made s) (iv/get-new (track s)))))
            un (core/observe! c (fn [_ _]))
            b (core/fork! a)
            id (row-id a @made)]
        (is (= :inner (core/value (core/in-world b c))))
        (core/release-world! b)
        (is (true? (core/await-complete b 3000 ::timeout)))
        (is (= :inner (core/value @made)) "the creating world's source is untouched")
        (is (true? (core/host-call! a #(rw/g (engine/row-of @made) rw/X-OPEN))))
        (is (empty? @div) (str (vec (take 2 @div))))
        (when (:verify? opts)
          (is (nil? (hs/mget (rw/g b rw/W-REG) id)) "T21 removed the inherited source in the fork"))
        (un)
        (core/release-world! a)))))

;; ---------------------------------------------------------------------------
;; Review blocking 3: one generation protocol

(deftest b3-a-late-drop-job-does-not-end-a-successor
  ;; A pinned own signal's carrier is collected; before its job runs a ref
  ;; starts a new generation (the gate reconciles the old one first); the
  ;; late job then finds it applied and does nothing
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            p (vworld opts div)
            [{:keys [ref wrapper action]} _] [(with-redefs [hs/metadata-later! (fn [& _] nil)]
                                                (signal-with-ref p))]]
        (core/pin! (core/resolve-ref p ref))
        (is (gc-until #(nil? (hs/deref-weak wrapper))))
        (let [alias (core/resolve-ref p ref)
              handles #(core/host-call! p (fn [] (rw/gl (engine/row-of alias) rw/HANDLES)))]
          (is (= :value (core/value alias)))
          (is (= 1 (handles)))
          (verify/run-collection-action! action)
          (Thread/sleep 50)
          (is (= 1 (handles)) "the late job ended nothing")
          (core/write! alias :w)
          (is (= :w (core/value alias))))
        (is (empty? @div) (str (vec (take 2 @div))))
        (core/release-world! p)))))

(deftest b3-every-joined-alias-must-be-released
  ;; A2: a generation ends when the shared carrier is collected or every
  ;; alias that joined it was released
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            s (core/with-world p (core/signal 1))
            r (core/world-ref s)
            a2 (core/resolve-ref p r)
            id (row-id p s)
            row (core/host-call! p #(engine/row-of s))]
        (core/release! s)
        (is (= 1 (core/value a2)) "a co-alias keeps the generation")
        (is (= 1 (aget ^objects row rw/HANDLES)))
        (core/release! a2)
        (is (true? (aget ^objects row rw/REMOVED)) "the last release ends it; Rule R removes the row")
        (is (released? #(core/value (core/resolve-ref p r))))
        (when (:verify? opts) (is (some #(= [:handle-drop id] (:item %)) (verify/log p))))
        (core/release-world! p)))))

(deftest b3-a-body-in-a-fork-releases-a-parent-object
  ;; the object is invalid at once; the spend is accounted in its own
  ;; world, through that world's ingress; the fork keeps its inherited row
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            s (core/with-world p (core/signal 1))
            row (core/host-call! p #(engine/row-of s))
            c (core/fork! p)
            b (core/in-world c s)]
        (is (= :done (core/with-world c (core/value (spin (core/release! s) :done)))))
        (is (released? #(core/value s)))
        (is (zero? (core/host-call! p #(aget ^objects row rw/HANDLES))) "the parent dropped its generation")
        (is (true? (aget ^objects row rw/REMOVED)))
        (is (= 1 (core/value b)) "the fork keeps its inherited row")
        (core/release-world! c)
        (core/release-world! p)))))

(deftest b3-a-queued-operation-rechecks-the-released-object
  ;; a write admitted before `release!` acts after it: its item refuses it
  ;; (the host item fails ::released, reported), and the row is unchanged
  (let [p (core/world)
        s (core/with-world p (core/signal 1))
        r (core/world-ref s)
        gate (promise)]
    (core/pin! s)
    ;; a host item holds the gate until `gate` is delivered
    (future (core/host-call! p (fn [] (deref gate 2000 nil))))
    (Thread/sleep 50)
    (binding [*err* (java.io.StringWriter.)]
      (core/write! s 2)                    ; admitted: queued behind the gate
      (core/release! s)
      (deliver gate true)
      (is (= 1 (core/value (core/resolve-ref p r))) "the queued write did not act"))
    (core/release-world! p)))

;; ---------------------------------------------------------------------------
;; Review blocking 4: stream positions

(deftest b4-a-released-position-does-not-disable-the-stream
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            w (vworld opts div)
            st (core/with-world w (core/stream))
            p1 (core/position st)
            p2 (core/position st)
            f (core/fork! w)
            fst (core/in-world f st)]
        (is (not (identical? p1 p2)) "each position is its own object")
        (core/release! p1)
        (core/append! st :a)
        (is (= :a (first (core/value p2))) "a sibling reader's position is unaffected")
        (let [[_ nxt] (core/value p2)
              [_ nxt2] (core/value p2)]
          (is (not (identical? nxt nxt2)) "each delivery is its own object")
          (core/release! nxt)
          (core/append! st :b)
          (is (= :b (first (core/value nxt2)))))
        ;; the fork appends through its copy of the stream after the release
        (let [fp (core/position fst)]
          (core/append! fst :fa)
          (is (= :fa (first (core/value fp))) "the fork's chain works"))
        (core/close! st)
        (is (empty? @div) (str (vec (take 2 @div))))
        (core/release-world! f)
        (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Should-fix: merge settlement and finish

(deftest sf3-a-watch-cannot-strand-half-a-merge
  (let [p (core/world)
        a (core/with-world p (core/signal 1))
        b (core/with-world p (core/signal 1))
        c (core/fork! p {:mergeable? true})]
    (core/write! (core/in-world c a) 2)
    (core/write! (core/in-world c b) 2)
    (add-watch a :release-b (fn [& _] (core/release! b)))
    (core/seal! c)
    (is (true? (core/merge! p c)))
    (is (= 2 (core/value a)))
    (is (released? #(core/value b)))
    (core/release-world! p)))

(deftest sf2-finish-relinquishes-the-lineage
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [p (core/world opts)
            s (core/with-world p (core/signal 1))
            c (core/fork! p)]
        (core/write! (core/in-world c s) 2)
        (is (seq (rw/g c rw/W-FWD)))
        (core/release-world! c)
        (is (true? (core/await-complete c 3000 ::timeout)))
        (is (true? (rw/g c rw/W-FINISHED)))
        (is (empty? (rw/g c rw/W-FWD)) "its copies go")
        (is (every? #(= 2 (count %)) (rw/g c rw/W-LINEAGE)) "no map or token is kept")
        (core/release-world! p)))))

(deftest a-fork-reads-its-cut-after-its-source-world-is-collected
  (doseq [opts modes]
    (testing (pr-str opts)
      (let [div (atom [])
            owner (vworld opts div)]
        (try
          (let [{:keys [child ref id source-weak handle-weak token-weak]}
                ;; Return no strong reference to the source world or its handle.
                ((fn []
                   (let [source (core/fork! owner)
                         h (core/signal source :at-cut)
                         ref (core/world-ref h)
                         id (row-id source h)
                         child (core/fork! source {:owner owner})
                         close-report (promise)]
                     (core/write! h :later)
                     (is (= :later (core/value h 3000 ::timeout)))
                     (core/observe-close! (core/close-world! owner source)
                                          #(deliver close-report %))
                     (is (= [] (deref close-report 3000 ::timeout)) "source physically closed")
                     {:child child :ref ref :id id
                      :source-weak (hs/weak source) :handle-weak (hs/weak h)
                      :token-weak (hs/weak (nth (first (rw/g child rw/W-LINEAGE)) 3))})))]
            (try
              (is (gc-until #(and (nil? (hs/deref-weak source-weak))
                                  (nil? (hs/deref-weak handle-weak))))
                  (str "source world collected: " (nil? (hs/deref-weak source-weak))
                       ", original handle collected: " (nil? (hs/deref-weak handle-weak))))
              (is (not (copied? child id)) "child still has no local copy")
              (let [h (core/resolve-ref child ref)]
                (is (= :at-cut (core/value h 3000 ::timeout)))
                (is (not (copied? child id)) "the first read did not copy")
                (core/write! h :child)
                (is (= :child (core/value h 3000 ::timeout)))
                (is (copied? child id)))
              (finally (core/release-world! child)))
            (is (true? (core/await-complete child 3000 ::timeout)))
            (is (true? (rw/g child rw/W-FINISHED)))
            (is (empty? (rw/g child rw/W-FWD)))
            (is (gc-until #(nil? (hs/deref-weak token-weak))) "finished child relinquished its token")
            (is (empty? @div) (str (vec (take 2 @div)))))
          (finally (core/release-world! owner)))))))
