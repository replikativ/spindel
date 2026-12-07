(ns org.replikativ.spindel.tests.multi-world-boundary-test
  "Witnesses for three multi-world defects found by the independent review
   of engine-v2 df238a2f (2026-12-03). Each test states the intended
   behaviour and fails on that head; they are ^:gap (excluded from the
   suite) until their fixes landed; all of them now run in the suite.

   1. World isolation: world and row IDs are unique only within a family.
      `merge!` compares the parent's numeric ID, and a watch registered
      through a handle of another world is keyed by the row's numeric ID.
   2. Gate order: `merge!` blocks on the child's gate while holding the
      parent's (lineage order); `transfer!` blocks on the moved child's gate
      while holding its old owner's (ownership order). A transfer to a
      newer world makes the two orders opposite. Independently, a host
      operation from a callback runs another world's queued items in a
      nested turn, so a queued merge item can block while its thread holds
      an unrelated gate.
   3. Fork reclamation: pruning a dead token cell re-lists every surviving
      version of each listed row, including versions already listed, so
      the registrations of one row double with each release."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await-op]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify])
  (:import [java.util.concurrent CyclicBarrier TimeUnit TimeoutException]
           [java.util.concurrent.locks ReentrantLock]
           [java.lang.management ManagementFactory]))

(defn- row [h] (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0))

(defn- refusal [f]
  (try (f) :accepted
       (catch clojure.lang.ExceptionInfo e (or (:reason (ex-data e)) :refused))))

;; ---------------------------------------------------------------------------
;; 1. World isolation

(deftest merge-into-an-unrelated-root-is-refused
  ;; two unrelated roots both have world ID 1; the child of `p` records
  ;; parent ID 1, so `u` passed the parent check, wrote `p`'s row under
  ;; `u`'s gate (restamping it with `u`'s epoch) and ran `p`'s observer
  ;; on the thread processing `u`
  (let [p (core/world) u (core/world)
        seen (atom [])]
    (core/with-world p
      (let [s (core/signal 1)
            r (row s)
            _ (core/observe! s (fn [v _] (swap! seen conj [v (identical? (core/processing-world) u)])))
            child (core/fork! p {:mergeable? true})]
        (is (= (core/world-id p) (core/world-id u)) "the fixture: colliding world ids")
        (core/write! (core/in-world child s) 10)
        (core/seal! child)
        (is (= :lineage (refusal #(core/merge! u child))) "u is not the child's parent")
        (is (= 1 (core/value s 1000 ::timeout)) "p's signal is unchanged")
        (is (not (identical? (rw/stamp r) (aget ^objects u rw/W-EPOCH))) "u did not take p's row")
        (is (not-any? second @seen) "no callback of p ran under u's gate")
        (is (true? (core/merge! p child)) "the real parent still merges")
        (is (= 10 (core/value s 1000 ::timeout)))))))

(defmacro ^:private in-body
  "The outcome of `form` evaluated in a task body of world `w`."
  [w form]
  `(core/with-world ~w
     (core/value (task (try ~form :accepted
                            (catch clojure.lang.ExceptionInfo e#
                              (or (:reason (ex-data e#)) :refused))))
                 3000 ::timeout)))

(deftest a-watch-through-a-foreign-handle-is-refused
  (testing "another family: the watch was keyed by a colliding row id"
    (let [a (core/world) b (core/world)
          seen (atom [])
          sa (core/with-world a (core/signal :a0))
          sb (core/with-world b (core/signal :b0))]
      (is (= (aget ^objects (row sa) rw/ID) (aget ^objects (row sb) rw/ID)) "the fixture: colliding row ids")
      (is (= :lineage (in-body b (add-watch sa ::k (fn [_ _ o n] (swap! seen conj [o n]))))))
      (core/write! sb :b1)
      (core/write! sa :a1)
      (Thread/sleep 100)
      (is (empty? @seen) "b's own signal is not delivered to a watch on a's handle")))
  (testing "the same family, a row the world did not inherit"
    (let [r (core/world)
          left (core/fork! r)
          s (core/with-world left (core/signal 0))
          right (core/fork! r)]
      (is (false? (core/value (core/with-world right (task (core/write! s 1))) 3000 ::timeout))
          "control: writes check lineage (a command refused in its item, §4.4)")
      (is (= :lineage (in-body right (add-watch s ::k (fn [& _])))))
      (is (= :lineage (in-body right (remove-watch s ::k)))))))

;; ---------------------------------------------------------------------------
;; 2. Gate order

(defn- daemon [f]
  (let [p (promise)
        t (Thread. ^Runnable (fn [] (deliver p (try (f) (catch Throwable e e)))))]
    (.setDaemon t true)
    (.start t)
    [t p]))

(deftest merge-and-transfer-acquire-gates-in-one-order
  ;; x is a root-owned fork of r; y is a mergeable fork of x, owned by r.
  ;; Moving x to y is a valid transfer (y is not x and x does not own y).
  ;; Then merge!(x, y) holds x's gate and blocks on y's, while
  ;; transfer!(x, r) (old owner y) holds y's gate and blocks on x's. A
  ;; barrier in front of every blocking or trying acquisition of one of the two
  ;; gates made while holding the other one forces the interleaving; once
  ;; only one party arrives (an ordered implementation), the barrier times
  ;; out and lets it go.
  (let [r (core/world)
        x (core/fork! r)
        y (core/fork! x {:owner r :mergeable? true})]
    (is (true? (core/transfer! x y)) "the fixture: x is owned by its own child")
    (let [gx (aget ^objects x rw/W-LOCK)
          gy (aget ^objects y rw/W-LOCK)
          barrier (CyclicBarrier. 2)
          armed (atom true)
          arrive! (fn [lk]
                    ;; only a second-gate acquisition: the thread already holds the other gate
                    (when (and @armed
                               (or (and (identical? lk gx) (.isHeldByCurrentThread ^ReentrantLock gy))
                                   (and (identical? lk gy) (.isHeldByCurrentThread ^ReentrantLock gx))))
                      (try (.await barrier 2 TimeUnit/SECONDS)
                           (catch TimeoutException _ nil)
                           (catch java.util.concurrent.BrokenBarrierException _ nil))))
          lock! hs/lock!
          try-lock! hs/try-lock!]
      (with-redefs [hs/lock! (fn [lk] (arrive! lk) (lock! lk))
                    hs/try-lock! (fn [lk] (arrive! lk) (try-lock! lk))]
        (let [[ta merged] (daemon #(core/merge! x y))
              [tb moved] (daemon #(core/transfer! x r))
              m (deref merged 6000 ::stuck)
              t (deref moved 6000 ::stuck)
              dl (set (some-> (.findDeadlockedThreads (ManagementFactory/getThreadMXBean)) seq))]
          (reset! armed false)
          (is (not= ::stuck m) "merge! returned")
          (is (not= ::stuck t) "transfer! returned")
          (is (not (or (dl (.getId ^Thread ta)) (dl (.getId ^Thread tb))))
              (str "JVM-detected deadlock; x's gate " [(.isLocked ^ReentrantLock gx) (.hasQueuedThreads ^ReentrantLock gx)]
                   ", y's gate " [(.isLocked ^ReentrantLock gy) (.hasQueuedThreads ^ReentrantLock gy)])))))))

(defn- queue-behind-held-gate!
  "Starts `f` (a host-call! client of `w`) while this thread holds w's gate,
   so the caller enqueues its item and waits; then releases the gate without
   a handoff. The item stays queued until the next turn of `w`: the state an
   asynchronous drainer leaves while it has not started yet. The nested turns
   below drain it."
  [w f]
  (with-held-gate [w :strand]
    (let [r (daemon f)]
      (loop [n 0]
        (when (and (hs/mpsc-empty? (aget ^objects w rw/W-INGRESS)) (< n 400))
          (Thread/sleep 5) (recur (inc n))))
      r)))

(deftest merges-in-nested-turns-acquire-gates-in-one-order
  ;; Without any transfer, across two unrelated families. A host operation
  ;; from a callback of y runs p's queued items inline on y's thread (a
  ;; nested turn), and so does a callback of c for q. The queued merge!(p, c)
  ;; then blocks on c's gate while its thread holds y's, and merge!(q, y)
  ;; blocks on y's while its thread holds c's.
  (let [p (core/world) q (core/world)
        c (core/fork! p {:mergeable? true})
        y (core/fork! q {:mergeable? true})
        sp (core/with-world p (core/signal 0))
        sq (core/with-world q (core/signal 0))
        sc (core/with-world c (core/signal 0))
        sy (core/with-world y (core/signal 0))
        gc (aget ^objects c rw/W-LOCK)
        gy (aget ^objects y rw/W-LOCK)
        barrier (CyclicBarrier. 2)
        armed (atom true)
        arrive! (fn [lk]
                  (when (and @armed (or (identical? lk gc) (identical? lk gy)))
                    (try (.await barrier 2 TimeUnit/SECONDS)
                         (catch TimeoutException _ nil)
                         (catch java.util.concurrent.BrokenBarrierException _ nil))))
        lock! hs/lock!
        try-lock! hs/try-lock!]
    (core/observe! sy (fn [v _] (when (= v 1) (core/write! sp 1))))
    (core/observe! sc (fn [v _] (when (= v 1) (core/write! sq 1))))
    (let [[_ merged-p] (queue-behind-held-gate! p #(core/merge! p c))
          [_ merged-q] (queue-behind-held-gate! q #(core/merge! q y))]
      (with-redefs [hs/lock! (fn [lk] (arrive! lk) (lock! lk))
                    hs/try-lock! (fn [lk]
                                   ;; only the multi-gate acquisitions, not the turns' own entries
                                   (when (or (.isHeldByCurrentThread ^ReentrantLock gy)
                                             (.isHeldByCurrentThread ^ReentrantLock gc))
                                     (arrive! lk))
                                   (try-lock! lk))]
        (let [[ta wy] (daemon #(core/write! sy 1))
              [tb wc] (daemon #(core/write! sc 1))
              a (deref wy 6000 ::stuck)
              b (deref wc 6000 ::stuck)
              dl (set (some-> (.findDeadlockedThreads (ManagementFactory/getThreadMXBean)) seq))]
          (reset! armed false)
          (is (not= ::stuck a) "the write in y returned")
          (is (not= ::stuck b) "the write in c returned")
          (is (not (or (dl (.getId ^Thread ta)) (dl (.getId ^Thread tb)))) "JVM-detected deadlock")
          (is (not= ::stuck (deref merged-p 6000 ::stuck)) "merge!(p, c) returned")
          (is (not= ::stuck (deref merged-q 6000 ::stuck)) "merge!(q, y) returned"))))))

;; ---------------------------------------------------------------------------
;; 3. Fork reclamation registrations

(defn- cells
  "Under w's gate: [ordinal state listed-rows] of every token cell w lists."
  [w]
  (core/host-call! w #(let [l (aget ^objects w rw/W-TOKENS)]
                        (vec (for [i (range (if l (.size ^java.util.ArrayList l) 0))
                                   :let [^objects c (.get ^java.util.ArrayList l (int i))]]
                               [(aget c 0) (aget c 1) (let [m (aget c 2)] (cond (nil? m) [] (instance? java.util.Map m) (hs/mkeys m) :else (vec m)))])))))

(defn- wait-cells [w n]
  (loop [k 0]
    (let [cs (cells w)]
      (if (or (<= (count cs) n) (> k 400)) cs (do (Thread/sleep 5) (recur (inc k)))))))

(defn- occurrences [cs r]
  (mapv (fn [[_ _ rows]] (count (filter #(identical? % r) rows))) cs))

(deftest overlapping-snapshots-keep-one-registration-per-version
  ;; production world (no verify registry): nine sibling snapshots of
  ;; successive values of one signal, released oldest first
  (let [w (core/world)]
    (core/with-world w
      (let [x (core/signal 0)
            r (row x)
            forks (vec (for [i (range 9)] (let [f (core/fork! w)] (core/write! x (inc i)) f)))
            before (occurrences (cells w) r)
            trace (vec (for [i (range 7)]
                         (do (core/release-world! (forks i))
                             (core/await-complete (forks i) 2000 ::timeout)
                             (occurrences (wait-cells w (- 9 (inc i))) r))))]
        (is (= [1 1 1 1 1 1 1 1 1] before) "control: one registration per snapshot before any release")
        (is (every? #(every? #{1} %) trace)
            (str "each surviving cell lists the row once; per release: " trace))
        (is (= [7 8] (mapv #(core/value (core/in-world % x)) (subvec forks 7))) "the snapshots read their values")
        (run! core/release-world! (subvec forks 7))))))

(deftest the-physical-index-is-bounded-by-the-live-versions
  ;; Σ over the owner's cells of the rows listed is at most Σ over rows of
  ;; their saved versions (each version is listed on one cell, each cell
  ;; lists a row once), after every release in a shuffled order and with
  ;; several rows written between forks
  (let [w (core/world)
        rnd (java.util.Random. 42)]
    (core/with-world w
      (let [xs (vec (repeatedly 4 #(core/signal 0)))
            rows (mapv row xs)
            n 12
            forks (vec (for [i (range n)]
                         (let [f (core/fork! w)]
                           (doseq [k (range 4) :when (zero? (mod i (inc k)))] (core/write! (xs k) i))
                           f)))
            order (let [l (java.util.ArrayList. ^java.util.Collection (range (- n 1)))]
                    (java.util.Collections/shuffle l rnd) (vec l))
            violations (atom [])]
        (doseq [[j i] (map-indexed vector order)]
          (core/release-world! (forks i))
          (core/await-complete (forks i) 2000 ::timeout)
          (let [cs (wait-cells w (- n (inc j)))
                listed (reduce + (map (fn [[_ _ rs]] (count rs)) cs))
                dup (some (fn [[_ _ rs]] (not= (count rs) (count (set (map #(System/identityHashCode %) rs))))) cs)
                vs (core/host-call! w #(reduce + (map (fn [r] (count (rw/versions r))) (distinct (mapcat (fn [[_ _ rs]] rs) cs)))))]
            (when (or dup (> listed vs)) (swap! violations conj {:released (inc j) :listed listed :versions vs :duplicates? (boolean dup)}))))
        (is (empty? @violations) (str "index larger than its versions: " (take 3 @violations)))
        (core/release-world! (forks (- n 1)))
        (core/await-complete (forks (- n 1)) 2000 ::timeout)
        (is (empty? (wait-cells w 0)) "every cell went")
        (is (every? #(empty? (rw/versions %)) rows) "no version is left once every snapshot ended")))))

(defn- eventually [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(deftest a-version-survives-no-successor-race
  ;; Two siblings forked with no write between them share versions [0 1],
  ;; listed on the newer cell. The older sibling ends while the newer cell
  ;; is being pruned, after the prune has decided to keep a version and
  ;; before it picks the cell to hand it to (forced: the hook ends it at the
  ;; successor lookup). The older cell's prune is then only queued, so it
  ;; must receive the versions and reclaim them; before, a version stayed
  ;; with no cell listing it.
  (let [w (core/world)]
    (core/with-world w
      (let [x (core/signal 0)
            r (row x)
            f1 (core/fork! w)
            _f2 (core/fork! w)
            f2 _f2
            _ (core/write! x 1)
            [c0 c1] (core/host-call! w #(vec (aget ^objects w rw/W-TOKENS)))
            listed (core/host-call! w #(nth (first (filter (fn [[o]] (= 1 o)) (cells w))) 2))
            armed (atom true)
            lookup (some #(ns-resolve 'org.replikativ.spindel.impl.engine %) ['successor-cell 'newest-live-cell])
            orig @lookup]
        (is (= [0 1] (occurrences (cells w) r)) "the shared version is listed on the newer cell")
        (is (some #(identical? % r) listed))
        (with-redefs-fn {lookup
                         (fn [& args]
                           (when (and (compare-and-set! armed true false) (= :live (aget ^objects c0 1)))
                             ;; f1 finishes now: what finish-token! does
                             (aset ^objects c0 1 :dead)
                             (#'engine/cell-ended! c0))
                           (apply orig args))}
          (fn []
            (core/release-world! f2)
            (core/await-complete f2 2000 ::timeout)
            (is (eventually #(empty? (cells w))) "both cells are pruned")))
        (is (false? @armed) "the race was forced")
        (is (every? #(empty? (rw/versions %)) listed) "every version the cells listed is reclaimed")
        (is (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census w))))
        ;; f1 counts as finished from here on (its token ended): never entered again
        (hs/fence! f1)
        (hs/fence! c1)))))

(deftest sixty-four-snapshots-keep-the-index-bounded
  ;; production world: 64 sibling snapshots of successive values, released
  ;; oldest first; the census counter bounds the index at every step
  (let [w (core/world)]
    (core/with-world w
      (let [x (core/signal 0)
            n 64
            forks (vec (for [i (range n)] (let [f (core/fork! w)] (core/write! x (inc i)) f)))
            t0 (System/nanoTime)
            steps (vec (for [i (range (- n 2))]
                         (do (core/release-world! (forks i))
                             (core/await-complete (forks i) 2000 ::timeout)
                             (wait-cells w (- n (inc i)))
                             (:token-index (diag/census w)))))
            ms (/ (- (System/nanoTime) t0) 1e6)]
        (is (every? #(<= (:listed %) (:versions %)) steps) (str "index above its versions: " (first (remove #(<= (:listed %) (:versions %)) steps))))
        (is (<= (:listed (peek steps)) 4) "two snapshots left: at most one entry per row and snapshot")
        (is (< ms 10000) (str "62 releases took " ms " ms"))
        (is (= [62 63] (mapv #(core/value (core/in-world % x)) (subvec forks (- n 2)))))
        (run! core/release-world! (subvec forks (- n 2)))
        (is (eventually #(= 0 (:cells (:token-index (diag/census w))))) "every cell went")
        (is (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census w))))))))

(deftest token-registration-is-idempotent
  ;; §8.1 token end, F5 (B4): a cell lists a row at most once however often it
  ;; is made responsible for it, and a cell that ends twice (its fork's
  ;; finish, then the collection action of its token) is pruned once
  (let [w (core/world)]
    (core/with-world w
      (let [x (core/signal 0)
            r (row x)
            f (core/fork! w)
            _ (core/write! x 1)
            [c] (core/host-call! w #(vec (aget ^objects w rw/W-TOKENS)))
            index (:token-index (diag/census w))]
        (is (= [1] (occurrences (cells w) r)) "the write saved one version, listed on f's cell")
        (is (= (:listed index) (:versions index)) "one entry per saved version")
        (core/host-call! w #(do (#'engine/list-row! c r) (#'engine/list-row! c r)))
        (is (= [1] (occurrences (cells w) r)) "listed again, still once")
        (is (= index (:token-index (diag/census w))) "the index unchanged")
        (core/release-world! f)
        (core/await-complete f 2000 ::timeout)
        (is (eventually #(empty? (cells w))) "the finish pruned the cell")
        ;; the collection action of the token, after the finish: what register-token! installs
        (aset ^objects c 1 :dead)
        (#'engine/cell-ended! c)
        (is (eventually #(= :pruned (aget ^objects c 1))) "the second end pruned again")
        (is (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census w))) "and changed nothing")
        (is (empty? (rw/versions r)))
        (is (= 1 (core/value x 1000 ::timeout)))))))

(deftest a-foreign-detach-is-refused-for-its-lineage-only
  ;; Q10, §8.1: detach names a scope of the task's own world. B's task K is
  ;; running and owned by its parent's run scope, so a detach to B's root
  ;; scope is accepted (the control below); a detach to A's root scope, whose
  ;; ID is B's root scope's, is refused for its lineage alone: one refused
  ;; item of B, neither world changes. The journal names the scope by its ID
  ;; only, so this host test is the evidence that the target was foreign
  (let [a (core/world {:verify? true})
        b (core/world {:verify? true})
        gate (core/with-world b (core/deferred))
        inner (promise)]
    (try
      (core/with-world b (task (deliver inner (task (core/await gate))) (core/await gate)))
      (let [k (deref inner 2000 ::timeout)
            kid (aget ^objects (row k) rw/ID)
            root-id #(aget ^objects (engine/root-scope %) rw/ID)
            settle #(core/host-call! % (fn [] nil))
            owner #(get-in (verify/projection b) [:tasks kid :owner])
            _ (do (settle a) (settle b))
            before-a (verify/projection a)
            before-b (verify/projection b)
            n (count (verify/log b))
            parent-scope (owner)]
        (is (core/handle? k) "the fixture: a running task")
        (is (= (root-id a) (root-id b)) "the fixture: the two root scopes share their ID")
        (is (not= (root-id b) parent-scope) "the fixture: K is owned by its parent's run scope")
        (engine/detach-to! k (engine/root-scope a))
        (settle b)
        (is (= [{:item [:detach kid (root-id a)] :accepted false}]
               (mapv #(select-keys % [:item :accepted]) (subvec (verify/log b) n)))
            "one refused item of B")
        (is (= before-b (verify/projection b)) "B unchanged")
        (is (= before-a (verify/projection a)) "A unchanged")
        (let [m (count (verify/log b))]
          (engine/detach-to! k (engine/root-scope b))
          (settle b)
          (is (= [{:item [:detach kid (root-id b)] :accepted true}]
                 (mapv #(select-keys % [:item :accepted]) (subvec (verify/log b) m)))
              "the control: the same detach to B's own root scope is accepted")
          (is (= (root-id b) (owner)) "K is now owned by B's root scope")))
      (finally
        (core/deliver! gate 1)
        (core/release-world! a)
        (core/release-world! b)))))

;; ---------------------------------------------------------------------------
;; B3: merge admission

(deftest a-merged-child-takes-no-change-between-decision-and-close
  ;; Force an unseal and a write of the child at the merge's close request,
  ;; after the decision and the adoption. Before, merge! had let go of the
  ;; child's gate after the decision: the write committed and merge! still
  ;; returned true with the older value adopted. Now the gate is held through
  ;; the close request, and a world with a close requested refuses the unseal.
  (let [p (core/world)]
    (core/with-world p
      (let [s (core/signal 1)
            child (core/fork! p {:mergeable? true})
            cs (core/in-world child s)
            gp (aget ^objects p rw/W-LOCK)
            interloper (atom nil)
            request-close! @#'engine/request-close!]
        (core/write! cs 10)
        (core/seal! child)
        (let [m (with-redefs-fn
                  {#'engine/request-close!
                   (fn [target origin]
                     (when (and (identical? target child) (.isHeldByCurrentThread ^ReentrantLock gp)
                                (nil? @interloper))
                       (let [[_ r] (daemon #(try (core/unseal! child) (core/write! cs 99) :written
                                                 (catch clojure.lang.ExceptionInfo e
                                                   (if (= ::core/released (:type (ex-data e))) :refused (throw e)))))]
                         (reset! interloper r)
                         ;; give it the time to commit, if it can
                         (deref r 300 nil)))
                     (request-close! target origin))}
                  #(core/merge! p child))]
          (is (true? m))
          (is (some? @interloper) "the interleaving was forced")
          (is (= :refused (deref @interloper 2000 ::stuck)) "no unseal or write of the child after the merge decided")
          (is (= 10 (core/value s 1000 ::timeout)) "the parent adopted the child's final value"))))))

(deftest a-merge-into-a-released-parent-is-refused
  ;; in a host item of p: release-world!(p) requests the close (T21 is
  ;; queued), then merge!(p, c) runs on the held-gate path. The child is
  ;; owned by the family root, so p's release does not close it.
  (let [r (core/world)
        p (core/fork! r)]
    (core/with-world p
      (let [s (core/signal 1)
            c (core/fork! p {:mergeable? true :owner r})]
        (core/write! (core/in-world c s) 10)
        (core/seal! c)
        (is (false? (core/host-call! p #(do (core/release-world! p) (core/merge! p c)))))
        (is (not (core/released? c)) "the child was not closed")
        (is (= 10 (core/value (core/in-world c s) 1000 ::timeout)) "the child keeps its change")))))

;; ---------------------------------------------------------------------------
;; T21 finish reservation: an item admitted before a release always runs
;; before the world finishes, and decides under the ordinary T21 rules

(defn- finished? [w] (boolean (aget ^objects w (int rw/W-FINISHED))))
(defn- finish-deferred? [w]
  (not (zero? (bit-and (hs/submit-word (aget ^objects w (int rw/W-SUBMITTING))) hs/sub-want))))
(defn- within-5s [p] (let [t (+ (System/nanoTime) 5000000000)]
                       (loop [] (cond (p) true (< (System/nanoTime) t) (do (Thread/sleep 1) (recur)) :else false))))
(defn- row-id [h] (aget ^objects (row h) (int rw/ID)))

(defn- release-after-admission
  "Runs `(f)` with world `c` released on another thread right after `c`'s
   next host admission passed (admission and enqueue are separate steps):
   the release's turn tried to finish `c` and deferred it for the
   submission. Then `c` finishes once the item ran."
  [c f]
  (let [admit @#'engine/admit-world!
        armed (atom true)
        v (with-redefs [engine/admit-world!
                        (fn [w]
                          (admit w)
                          (when (and (identical? w c) (compare-and-set! armed true false))
                            @(future (core/release-world! c))
                            (is (within-5s #(finish-deferred? c)) "the finish waits for the admitted item")
                            (is (not (finished? c)))))]
            (f))]
    (is (not @armed) "the race was forced")
    (is (within-5s #(finished? c)) "the world finishes after the item")
    v))

(defn- refused-entries [w op]
  (filterv #(and (= op (first (:item %))) (false? (:accepted %))) (verify/log w)))

(deftest a-write-admitted-before-a-release-is-refused-in-its-item
  ;; T21/H2: the write passed admission before the release; it runs before
  ;; the world finishes and is refused in its item (a refused journal
  ;; entry, no state change), never resolved through relinquished lineage
  (doseq [inline? [true false]]
    (testing (if inline? "inline: the caller runs the item" "queued: the drainer runs the item")
      (let [r (core/world {:verify? true :inline? inline?})
            s (core/with-world r (core/signal 0))
            c (core/fork! r {:owner r})
            hc (core/in-world c s)]
        ;; the command's status (§4.4): refused during the call when the
        ;; caller ran the item, undecided (nil) when another drainer did
        (is (= (if inline? false nil) (release-after-admission c #(core/write! hc 1))))
        (is (= [[:write (row-id s)]] (mapv #(vec (take 2 (:item %))) (refused-entries c :write))))
        (is (= 0 (core/value s 1000 ::timeout)))))))

(deftest a-handle-drop-admitted-before-a-release-is-refused-in-its-item
  ;; T19 by hand: the last alias of an own row spends its generation, and
  ;; its :handle-drop passed admission before the release; T21 revoked the
  ;; count meanwhile, so the item is a refused :handle-drop entry
  (let [r (core/world {:verify? true})
        c (core/fork! r {:owner r})
        h (core/with-world c (core/signal 0))]
    (release-after-admission c #(core/release! h))
    (is (= [[:handle-drop (row-id h)]] (mapv :item (refused-entries c :handle-drop))))))

(deftest replies-and-release-callbacks-of-items-admitted-before-a-release
  (testing "swap-world!: the update runs and the caller gets its reply"
    (let [r (core/world {:inline? false})
          c (core/fork! r {:owner r})]
      (is (= {:k 1} (release-after-admission c #(deref (future (core/swap-world! c assoc :k 1)) 5000 ::timeout))))))
  (testing "two-world item: the caller gets its reply"
    (let [r (core/world {:inline? false})
          a (core/fork! r {:owner r})
          b (core/fork! r {:owner r})]
      ;; a decided reply: moved, refused, or the release refusal
      (let [v (release-after-admission a #(deref (future (try (core/transfer! b a)
                                                              (catch clojure.lang.ExceptionInfo e (ex-data e))))
                                                 5000 ::timeout))]
        (is (or (boolean? v) (= ::core/released (:type v))) (str v)))))
  (doseq [[op subscribe] [[:observe! core/observe!] [:value-async core/value-async]]]
    (testing (str (name op) ": the callback receives the release")
      (let [r (core/world {:inline? false})
            s (core/with-world r (core/signal 0))
            c (core/fork! r {:owner r})
            p (promise)]
        (release-after-admission c #(subscribe (core/in-world c s) (fn [v err?] (deliver p [v err?]))))
        (let [[v err?] (deref p 5000 [::timeout])]
          (is (true? err?))
          (is (= ::core/released (:type (ex-data v))) (str v)))))))

(defn- reservations [w]
  (bit-and (hs/submit-word (aget ^objects w (int rw/W-SUBMITTING))) hs/sub-count))

(defn- held-executor []
  (let [q (java.util.concurrent.LinkedBlockingQueue.)]
    {:q q
     :ex (reify java.util.concurrent.Executor (execute [_ r] (.add q r)))
     :run! #(loop [] (when-let [t (.poll q)] (.run ^Runnable t) (recur)))}))

(deftest a-finish-reopened-for-queued-work-keeps-its-retry
  ;; The finisher F (the release's turn) checks the queue (empty), then a
  ;; reserved submitter S queues its item and leaves, then F closes the
  ;; word. A submitter R arriving now is refused; F finds S's item and
  ;; reopens. R (a bare host item: T21 released the world's handles)
  ;; must leave no count behind: a count it adds and takes back
  ;; later would consume the retry the next turn's deferred finish waits
  ;; for, and the world would never finish (SF2).
  (let [r (core/world)
        s (core/with-world r (core/signal 0))
        c (core/fork! r {:owner r})
        hc (core/in-world c s)
        admit @#'engine/admit-world!
        close hs/submit-close!
        leave hs/submit-leave!
        s-thread (atom nil) s-admitted (promise) go-s (promise)
        r-thread (atom nil) r-at-undo (promise) go-r (promise)
        r-call (atom nil) s-call (atom nil)
        close-armed (atom true)]
    (with-redefs [engine/admit-world!
                  (fn [w]
                    (admit w)
                    (when (and (identical? w c) (identical? @s-thread (Thread/currentThread)))
                      (deliver s-admitted true)
                      (deref go-s 5000 nil)))
                  hs/submit-leave!
                  (fn [a]
                    (when (identical? @r-thread (Thread/currentThread))
                      (deliver r-at-undo true)
                      (deref go-r 5000 nil))
                    (leave a))
                  hs/submit-close!
                  (fn [a]
                    (if (and (identical? a (aget ^objects c (int rw/W-SUBMITTING)))
                             (compare-and-set! close-armed true false))
                      (do (deliver go-s true)        ; S queues its item and leaves
                          (deref @s-call 5000 nil)
                          (let [closed (close a)]
                            (reset! r-call (future (reset! r-thread (Thread/currentThread))
                                                   (try (engine/host! c (fn [] :ran)) :accepted
                                                        (catch clojure.lang.ExceptionInfo e
                                                          (if (= ::core/released (:type (ex-data e))) :released e)))))
                            ;; R refused, or (entering a closed word) about to take its count back
                            (within-5s #(or (realized? r-at-undo) (future-done? @r-call)))
                            closed))
                      (close a)))]
      (reset! s-call (future (reset! s-thread (Thread/currentThread)) (core/write! hc 1)))
      (is (deref s-admitted 5000 false) "S passed admission")
      (core/release-world! c)
      ;; the write's status (§4.4): never committed (refused in its item)
      (is (contains? #{false nil} (deref @s-call 5000 ::timeout)))
      (do
        (is (not @close-armed) "the close was forced")
        ;; the next turn drains S's item and tries again
        (when (realized? r-at-undo)
          (within-5s #(or (finished? c) (finish-deferred? c)))
          (deliver go-r true))
        (is (= :released (deref @r-call 5000 ::timeout)))
        (is (within-5s #(finished? c)) "the world finishes")
        (is (zero? (reservations c)))))))

(deftest an-unbound-handle-of-a-released-world-gets-the-release-outcome
  ;; H2: release-world!, a signal and a value-async and a write on its
  ;; (unbound) handle are all submitted before T21 runs. T21 refuses the
  ;; creation (the handle never binds) and completes the world; the
  ;; value-async item then receives :released and the write is refused in
  ;; its item (a refused journal entry with no row), never a :lineage throw
  ;; isolated in the drainer.
  (let [{:keys [ex run!]} (held-executor)
        w (core/world {:inline? false :executor ex :verify? true})
        _ (core/release-world! w)
        h (core/with-world w (core/signal 0))
        p (promise)]
    (core/value-async h (fn [v err?] (deliver p [v err?])))
    (core/write! h 5)
    (within-5s #(do (run!) (realized? p)))
    (let [[v err?] (deref p 0 [::timeout])]
      (is (true? err?))
      (is (= ::core/released (:type (ex-data v))) (str v)))
    (is (= [[:write nil]] (mapv #(vec (take 2 (:item %))) (refused-entries w :write))))
    (is (= 1 (count (refused-entries w :create-source-top))))))

(deftest a-failed-enqueue-leaves-no-reservation-or-gate-behind
  (let [add hs/mpsc-add!
        fail-next (atom false)
        fault (ex-info "enqueue fault" {::fault true})
        faulty (fn [q x] (if (compare-and-set! fail-next true false) (throw fault) (add q x)))
        fault? (fn [f] (try (f) :ok (catch clojure.lang.ExceptionInfo e (if (::fault (ex-data e)) :fault e))))]
    (testing "queued (no inline turns): the reservation is ended"
      (let [r (core/world)
            s (core/with-world r (core/signal 0))]
        (with-redefs [hs/mpsc-add! faulty]
          (reset! fail-next true)
          (is (= :fault (fault? #(core/without-inline-turns (fn [] (core/write! s 1)))))))
        (is (zero? (reservations r)))))
    (testing "fast path with queued work: the gate is released"
      (let [r (core/world)
            s (core/with-world r (core/signal 0))
            lk (aget ^objects r (int rw/W-LOCK))]
        ;; a queued item makes the gate holder queue behind it
        (add (aget ^objects r (int rw/W-INGRESS)) (fn [] nil))
        (with-redefs [hs/mpsc-add! faulty]
          (reset! fail-next true)
          (is (= :fault (fault? #(core/write! s 1)))))
        (is (not (.isLocked ^java.util.concurrent.locks.ReentrantLock lk)) "the gate is not stranded")
        (is (zero? (reservations r)))
        (is (= 2 (deref (future (core/write! s 2) (core/value s 1000 ::timeout)) 5000 ::timeout)))))
    (testing "a two-world item queued again after the outer gate: the reply settles"
      (let [{:keys [ex run!]} (held-executor)
            root (core/world {:executor ex})
            a (core/fork! root {:owner root})
            b (core/fork! root {:owner root})
            x (core/world)
            xs (core/with-world x (core/signal 0))
            ;; the merge's item waits in a's ingress (its drainer held)
            call (future (core/without-inline-turns
                          #(fault? (fn [] (core/merge! a b)))))]
        (within-5s #(not (hs/mpsc-empty? (aget ^objects a (int rw/W-INGRESS)))))
        ;; a callback of x enters a: the merge's item is reached nested
        ;; and queued again after x's gate, where the enqueue fails
        (core/observe! xs (fn [v _]
                            (when (= 1 v)
                              (engine/host! a (fn [] (reset! fail-next true) nil)))))
        (with-redefs [hs/mpsc-add! (fn [q y]
                                     (if (and (identical? q (aget ^objects a (int rw/W-INGRESS)))
                                              (compare-and-set! fail-next true false))
                                       (throw fault)
                                       (add q y)))]
          (core/write! xs 1))
        (is (= :fault (deref call 5000 ::timeout)) "the caller gets the enqueue's throw")
        (is (zero? (reservations a)))
        (run!)))))

(deftest a-deferred-finish-of-a-send-target-is-handed-off-after-the-gate
  ;; send-world! from a callback of A to B: B is released meanwhile and its
  ;; finish deferred for the send. The send's last reservation schedules
  ;; B's turn through A's after-gate work, as the send itself is, never
  ;; while A's gate is held.
  (let [{:keys [q ex run!]} (held-executor)
        b (core/world {:inline? false :executor ex})
        a (core/world)
        as (core/with-world a (core/signal 0))
        add hs/mpsc-add!
        armed (atom false)
        deferred (atom nil)
        in-gate (promise)]
    (core/observe! as (fn [v _]
                        (when (= 1 v)
                          ;; paused after its release check, before its enqueue
                          (reset! armed true)
                          (with-redefs [hs/mpsc-add!
                                        (fn [q y]
                                          (when (and (identical? q (aget ^objects b (int rw/W-INGRESS)))
                                                     (compare-and-set! armed true false))
                                            @(future (core/release-world! b) (run!))
                                            (reset! deferred (within-5s #(finish-deferred? b))))
                                          (add q y))]
                            (core/send-world! b (fn [] nil)))
                          (deliver in-gate (.size ^java.util.concurrent.LinkedBlockingQueue q)))))
    (core/write! as 1)
    (is (not @armed) "the race was forced")
    (is (true? @deferred) "B's finish waited for the send")
    (is (= 0 (deref in-gate 5000 ::timeout)) "nothing handed off while A's gate is held")
    (is (pos? (.size ^java.util.concurrent.LinkedBlockingQueue q)) "handed off after it")
    (run!)
    (is (within-5s #(finished? b)))))

(deftest a-retry-left-by-a-throwing-inline-item-is-handed-off-before-its-after-gate-work
  ;; A bare host! passes admission and pauses; its world is released on
  ;; another thread, the finish deferred for it, and the world completes.
  ;; The host! then takes the gate (ending its reservation, the last), its
  ;; item registers a completion callback and throws, so no turn ends after
  ;; it. The gate's exit hands the retry off before it runs the callback,
  ;; which blocks: the world finishes meanwhile.
  (let [r (core/world)
        c (core/fork! r {:owner r})
        admit @#'engine/admit-world!
        sub (atom nil) admitted (promise) go (promise)
        cb-running (promise) block (promise)]
    (with-redefs [engine/admit-world!
                  (fn [w]
                    (admit w)
                    (when (and (identical? w c) (identical? @sub (Thread/currentThread)))
                      (deliver admitted true)
                      (deref go 5000 nil)))]
      (let [call (future (reset! sub (Thread/currentThread))
                         (try (engine/host! c (fn []
                                                (core/on-complete c (fn [] (deliver cb-running true) (deref block 10000 nil)))
                                                (throw (ex-info "item" {::item true}))))
                              (catch clojure.lang.ExceptionInfo e (if (::item (ex-data e)) :threw e))))]
        (is (deref admitted 5000 false))
        @(future (core/release-world! c))
        (is (within-5s #(finish-deferred? c)) "the finish waits for the host!")
        (is (within-5s #(core/complete? c)))
        (deliver go true)
        (is (deref cb-running 5000 false) "the completion callback runs, and blocks, after the gate")
        (is (within-5s #(finished? c)) "the world finishes while the callback blocks")
        (deliver block true)
        (is (= :threw (deref call 5000 ::timeout)))))))

(deftest a-due-retry-survives-a-failed-queue-operation
  ;; A host! reserves and pauses before its release check; its world is
  ;; released and the finish deferred for it. Resumed, the release check
  ;; refuses it and it leaves last. The retry stays due in the word, which
  ;; the scheduler sees as work: one failing queue operation (injected) does
  ;; not lose it.
  (let [r (core/world)
        c (core/fork! r {:owner r})
        admit @#'engine/admit-world!
        add hs/mpsc-add!
        sub (atom nil) entered (promise) go (promise)
        fault-armed (atom false)]
    (with-redefs [engine/admit-world!
                  (fn [w]
                    (when (and (identical? w c) (identical? @sub (Thread/currentThread)))
                      (deliver entered true)
                      (deref go 5000 nil))
                    (admit w))
                  hs/mpsc-add!
                  (fn [q x]
                    (when (and (identical? q (aget ^objects c (int rw/W-INGRESS))) (compare-and-set! fault-armed true false))
                      (throw (ex-info "enqueue fault" {::fault true})))
                    (add q x))]
      (let [call (future (reset! sub (Thread/currentThread))
                         (try (engine/host! c (fn [] :ran)) :accepted
                              (catch clojure.lang.ExceptionInfo e
                                (cond (= ::core/released (:type (ex-data e))) :released (::fault (ex-data e)) :fault :else e))))]
        (is (deref entered 5000 false))
        @(future (core/release-world! c))
        (is (within-5s #(finish-deferred? c)) "the finish waits for the host!")
        (reset! fault-armed true)
        (deliver go true)
        (is (= :released (deref call 5000 ::timeout)))
        (reset! fault-armed false)
        (is (within-5s #(finished? c)) "the world finishes")))))

(deftest value-async-on-a-discarded-unborn-instance-gets-the-release
  ;; H2: an unactivated instance is released (discarded) while a
  ;; value-async on an inherited handle is queued behind the release: the
  ;; instance stays unborn, but the read receives :released
  (let [{:keys [ex run!]} (held-executor)
        w (core/world {:inline? false :executor ex})
        pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (core/with-world w
      (let [x (core/signal 1)
            _ (core/task (core/savepoint :s nil))]
        (is (within-5s #(do (run!) (seq @pubs))))
        (let [i (core/instantiate (first @pubs))
              hx (core/in-world i x)
              p (promise)]
          (run!)
          (core/release-world! i)
          (core/value-async hx (fn [v err?] (deliver p [v err?])))
          (is (within-5s #(do (run!) (realized? p))))
          (let [[v err?] (deref p 0 [::timeout])]
            (is (true? err?))
            (is (= ::core/released (:type (ex-data v))) (str (ex-data v))))
          (core/abandon! (first @pubs))
          (run!))))))

(defn- closed-operation
  "A world close operation whose report is out: observing it from inside a
   gate queues the user callback after that gate at once."
  []
  (let [w (core/world)
        op (core/close-world! w (core/fork! w))
        closed (promise)]
    (core/observe-close! op (fn [_] (deliver closed true)))
    (is (deref closed 5000 false) "the close completed")
    op))

(deftest a-retry-handoff-runs-before-the-callbacks-after-the-gate
  ;; An inline item of A queues a user callback that parks after A's gate,
  ;; then sends to an unrelated B: the send pauses before its enqueue while
  ;; B is released on another thread and its finish deferred for the send.
  ;; Resumed, the send leaves the last reservation: B's retry handoff is
  ;; engine work after A's gate, before A's callback, so B finishes while
  ;; that callback parks.
  (let [op (closed-operation)
        a (core/world)
        b (core/world {:inline? false})
        add hs/mpsc-add!
        armed (atom false) deferred (atom nil)
        parked (promise) unpark (promise)
        call (future
               (engine/host! a (fn []
                                 (core/observe-close! op (fn [_] (deliver parked true) (deref unpark 10000 nil)))
                                 (reset! armed true)
                                 (with-redefs [hs/mpsc-add!
                                               (fn [q y]
                                                 (when (and (identical? q (aget ^objects b (int rw/W-INGRESS)))
                                                            (compare-and-set! armed true false))
                                                   @(future (core/release-world! b))
                                                   (reset! deferred (within-5s #(finish-deferred? b))))
                                                 (add q y))]
                                   (core/send-world! b (fn [] nil)))
                                 :sent)))]
    (is (deref parked 5000 false) "A's callback runs, and parks, after the gate")
    (is (not @armed) "the race was forced")
    (is (true? @deferred) "B's finish waited for the send")
    (is (within-5s #(finished? b)) "B finishes while A's callback parks")
    (deliver unpark true)
    (is (= :sent (deref call 5000 ::timeout)))))

(deftest a-requeue-runs-before-the-callback-that-waits-for-its-reply
  ;; A merge! of forks of P waits in the first fork's ingress (P's drainer
  ;; held). An inline item of A queues a user callback that waits for the
  ;; merge's reply after A's gate, then enters the fork (a nested host!),
  ;; which takes the merge's item and queues it again after A's gate. That
  ;; requeue is engine work: it runs before the callback, so the fork's
  ;; drainer replies while the callback waits.
  (let [op (closed-operation)
        {:keys [ex run!]} (held-executor)
        p (core/world {:executor ex})
        c1 (core/fork! p {:owner p})
        c2 (core/fork! p {:owner p})
        a (core/world)
        merge-call (future (core/without-inline-turns
                            #(try (core/merge! c1 c2) :merged
                                  (catch Exception e e))))
        reply (promise) nested (promise)]
    (is (within-5s #(not (hs/mpsc-empty? (aget ^objects c1 (int rw/W-INGRESS))))) "the merge's item waits")
    (let [call (future (engine/host! a (fn []
                                         (core/observe-close! op (fn [_] (deliver reply (deref merge-call 3000 ::timeout))))
                                         (engine/host! c1 (fn [] nil))
                                         (deliver nested (hs/mpsc-empty? (aget ^objects c1 (int rw/W-INGRESS))))
                                         :entered)))]
      ;; c1's drainer is held until the nested entry took the merge's item
      (is (true? (deref nested 5000 false)) "the nested entry took the merge's item")
      (is (within-5s #(do (run!) (realized? reply))) "the callback received a reply")
      (is (= :merged (deref reply 0 ::none)) "the merge replied while the callback waited")
      (is (= :entered (deref call 5000 ::timeout)))
      (run!))))

(deftest a-closed-child-acknowledges-its-owner-before-the-callbacks-after-the-gate
  ;; C is a fork owned by P. An inline item of C queues a user callback
  ;; after C's gate that releases P and waits for P's completion, then
  ;; releases C. C's terminal publication and its acknowledgement of P are
  ;; engine work after C's gate, before that callback: P, waiting for C's
  ;; token, completes while the callback waits.
  (let [op (closed-operation)
        p (core/world)
        c (core/fork! p {:owner p})
        waited (promise)
        call (future (engine/host! c (fn []
                                       (core/observe-close! op (fn [_]
                                                                 (core/release-world! p)
                                                                 (deliver waited (core/await-complete p 3000 ::timeout))))
                                       (core/release-world! c)
                                       :released)))]
    (is (= :released (deref call 10000 ::timeout)))
    (is (true? (deref waited 10000 ::none)) "P completed while the callback waited")
    (is (within-5s #(core/complete? c)))))

(deftest an-engine-host-wait-is-delivered-before-the-callbacks-after-the-gate
  ;; A user completion callback of W that parks is registered before a
  ;; blocking await-complete of W. When W completes both are after its
  ;; gate: the wait's delivery is engine work, so await-complete returns
  ;; while the callback parks.
  (let [w (core/world)
        parked (promise) unpark (promise)]
    (engine/host! w (fn [] (core/on-complete w (fn [] (deliver parked true) (deref unpark 10000 nil))) nil))
    (let [waiter (future (core/await-complete w 3000 ::timeout))]
      (is (within-5s #(= 2 (count (some-> (aget ^objects w (int rw/W-COMPLETE-SUBS)) deref)))) "both are registered")
      (let [release (future (core/release-world! w))]
        (is (deref parked 5000 false) "the callback parks")
        (is (true? (deref waiter 5000 ::none)) "await-complete returned while it parks")
        (deliver unpark true)
        (deref release 5000 nil)))))

(deftest a-finalizer-s-close-join-is-delivered-before-the-observers-after-the-gate
  ;; P owns C. A public observer of `close-world! P C` waits for P's
  ;; completion; a finalizer of P joins the same close (the built-in
  ;; adapter). C's close is held by a cleanup wait of its own until both
  ;; are registered and P is released. When C finishes, the join is engine
  ;; work: P's finalizer exits and P completes while the observer waits.
  (let [p (core/world)
        c (core/fork! p {:owner p})
        res (core/fork! c {:owner c})
        ack (atom nil)
        hold (engine/cleanup-operation c res (fn [ok _] (reset! ack ok) nil))
        _ (core/with-world c (task (try :waiting (finally (core/await-finalization hold)))))
        _ (is (within-5s #(some? @ack)) "C's close is held")
        op (core/close-world! p c)
        d (core/with-world p (core/deferred))
        subscribers #(count (:subscribers @(.-close-result ^org.replikativ.spindel.impl.engine.CleanupOperation op)))
        waited (promise)]
    (core/observe-close! op (fn [_] (deliver waited (core/await-complete p 3000 ::timeout))))
    (core/with-world p (task (try (core/await d) (finally (core/await-finalization op)))))
    (core/release-world! p)
    (is (within-5s #(= 2 (subscribers))) "the observer, then the finalizer's join")
    (@ack nil)
    (is (true? (deref waited 10000 ::none)) "P completed while the observer waited")))

(deftest await-complete-never-runs-other-work-s-actions
  ;; W is inline, its drainer held. A completion action of W waits for a
  ;; latch the waiter opens once await-complete returned; W's release is
  ;; queued (no inline turns). The waiter registers without inline turns:
  ;; it never wins W's gate to run the release and that action (which
  ;; would park it), the drainer does.
  (let [{:keys [ex run!]} (held-executor)
        w (core/world {:executor ex})
        latch (promise) action (promise)
        waiting (atom nil)]
    (engine/host! w (fn [] (core/on-complete w (fn [] (deliver action (deref latch 3000 ::timeout)))) nil))
    (core/without-inline-turns #(core/release-world! w))
    (let [waiter (future (reset! waiting (Thread/currentThread))
                         (let [r (core/await-complete w 5000 ::timeout)] (deliver latch true) r))]
      ;; blocked: on its reply, or (inline) inside the action
      (is (within-5s #(some-> ^Thread @waiting .getState #{Thread$State/WAITING Thread$State/TIMED_WAITING})))
      (is (within-5s #(do (run!) (realized? action))))
      (is (true? (deref action 0 ::none)) "the action ran after the waiter returned")
      (is (true? (deref waiter 5000 ::none))))))

(deftest a-published-completion-is-awaited-without-a-drain
  ;; A and B share a single-worker executor and B has completed. A
  ;; completion callback of A, running on that worker, awaits B: B's
  ;; completion is published, so the wait returns without an item or a
  ;; drain (which would need the worker the callback holds). A task of B
  ;; is joined the same way.
  (let [ex (java.util.concurrent.Executors/newSingleThreadExecutor)]
    (try
      (let [a (core/world {:executor ex :inline? false})
            b (core/world {:executor ex :inline? false})
            k (core/with-world b (task :done))
            out (promise)]
        (is (true? (core/await-joined k 5000 ::timeout)))
        (core/release-world! b)
        (is (true? (core/await-complete b 5000 ::timeout)) "B completed")
        (engine/host! a (fn [] (core/on-complete a (fn [] (deliver out [(core/await-complete b 2000 ::timeout)
                                                                        (core/await-joined k 2000 ::timeout)])))
                          nil))
        (core/release-world! a)
        (is (= [true true] (deref out 10000 ::none)) "both returned on the occupied worker"))
      (finally (.shutdownNow ex)))))

(deftest await-complete-returns-only-once-the-close-is-published
  ;; C's drainer pauses after it set C complete, still under C's gate, before
  ;; the terminal publication: await-complete does not return early. Once it
  ;; returns, observe-close! finds the published report.
  (let [p (core/world)
        c (core/fork! p {:owner p})
        orig @#'engine/complete-host-joins!
        paused (promise) go (promise)]
    (with-redefs [engine/complete-host-joins! (fn [w]
                                                (orig w)
                                                (when (identical? w c)
                                                  (deliver paused true)
                                                  (deref go 5000 nil)))]
      (let [op-f (future (core/close-world! p c))]
        (is (deref paused 5000 false) "the drainer paused after completion, before the publication")
        (is (not (core/complete? c)) "complete under the gate, not announced")
        (is (= ::early (deref (future (core/await-complete c 300 ::early)) 5000 ::hung))
            "not published: no early return")
        (deliver go true)
        (let [op (deref op-f 5000 nil)
              seen (promise)]
          (is (true? (core/await-complete c 5000 ::timeout)))
          (core/observe-close! op (fn [r] (deliver seen r)))
          (is (realized? seen) "the report is published once await-complete returned"))))))

(deftest completion-is-announced-only-after-the-publication
  ;; C's drainer completes C, unlocks, and pauses before its engine lane
  ;; publishes the close. Then a blocking await-complete registers (a
  ;; second drainer takes the item), and so does a public on-complete:
  ;; neither is announced before the publication; when they are, observing
  ;; the close (observe-close!'s subscription) finds the report at once.
  ;; complete? reads the same announcement.
  (let [p (core/world)
        c (core/fork! p {:owner p})
        orig @#'engine/publish-close-outcome!
        subscribe-close! @#'engine/subscribe-close!
        close-state #(:result (aget ^objects c (int rw/W-CLOSE)))
        reported? (fn [] (let [seen (promise)]
                           (subscribe-close! (close-state) (fn [r] (deliver seen r)))
                           (realized? seen)))
        paused (promise) go (promise)
        cb-saw (promise)]
    (with-redefs [engine/publish-close-outcome! (fn [state & more]
                                                  (when (identical? state (close-state))
                                                    (deliver paused true)
                                                    (deref go 5000 nil))
                                                  (apply orig state more))]
      (let [closing (future (core/close-world! p c))]
        (is (deref paused 5000 false) "the drainer unlocked C and paused before its engine lane")
        (is (not (core/complete? c)) "complete? is false until the publication")
        (engine/host! p (fn []
                          (core/on-complete c (fn [] (deliver cb-saw (reported?))))
                          nil))
        (let [waiter (future (let [r (core/await-complete c 5000 ::timeout)]
                               [r (reported?) (core/complete? c)]))]
          (is (= ::pending (deref waiter 500 ::pending))
              "a registered wait is not announced before the publication")
          (is (not (realized? cb-saw)) "nor a public completion callback")
          (is (not (core/complete? c)) "nor complete?")
          (deliver go true)
          (is (= [true true true] (deref waiter 5000 ::hung)) "announced with the report out")
          (is (true? (deref cb-saw 5000 ::none)) "the callback ran with the report out")
          (is (some? (deref closing 5000 nil))))))))

(deftest a-registration-after-the-announcement-takes-its-own-path
  ;; C's publisher has a public close observer pending. On the publisher's
  ;; thread, as soon as complete? turns true, another thread registers an
  ;; on-complete for C (through the free gate) before the publisher goes
  ;; on. The observer waits for that late callback: the registration saw
  ;; the announcement, so it is delivered after its own gate, never taken
  ;; by the publisher and queued behind the observer.
  (let [p (core/world)
        c (core/fork! p {:owner p})
        orig @#'engine/publish-close-outcome!
        subscribe-close! @#'engine/subscribe-close!
        orig-flag-set! hs/flag-set!
        close-state #(:result (aget ^objects c (int rw/W-CLOSE)))
        publisher (atom nil) hooked (atom false)
        late (promise) observer-saw (promise)
        register-late! (fn []
                         (when (and (identical? (Thread/currentThread) @publisher)
                                    (core/complete? c)
                                    (compare-and-set! hooked false true))
                           (let [f (future (engine/host! p (fn [] (core/on-complete c #(deliver late true)) nil)))]
                             ;; until the registration ran: delivered, or
                             ;; left in the pending list
                             (within-5s #(or (realized? late)
                                             (let [v @(aget ^objects c (int rw/W-COMPLETE-SUBS))]
                                               (and (vector? v) (seq v)))))
                             (deref f 5000 nil))))]
    (when-let [subs (aget ^objects c (int rw/W-COMPLETE-SUBS))]
      (add-watch subs ::late (fn [_ _ _ _] (register-late!))))
    (with-redefs [engine/publish-close-outcome! (fn [state & more]
                                                  (when (identical? state (close-state))
                                                    (reset! publisher (Thread/currentThread))
                                                    (subscribe-close! state (fn [_] (deliver observer-saw (deref late 2000 false)))))
                                                  (apply orig state more))
                  hs/flag-set! (fn [f v] (orig-flag-set! f v) (when v (register-late!)) nil)]
      (let [closing (future (core/close-world! p c))]
        (is (some? (deref closing 10000 nil)))
        (is (true? @hooked) "the late registration ran right after the announcement")
        (is (true? (deref observer-saw 10000 ::none)) "the observer saw the late callback delivered")
        (is (true? (deref late 5000 false)))))))

(deftest an-owner-s-completion-is-announced-after-its-owned-worlds
  ;; A owns a born child C. A is released on one thread; C's publisher
  ;; pauses right after it acknowledged A, while another drainer completes
  ;; A. A waiter of A that returns sees C complete: an owner's completion
  ;; is announced only after its owned worlds' (structured completion).
  (let [a (core/world)
        c (core/fork! a {:owner a})
        orig-publish @#'engine/publish-close-outcome!
        orig-kid-done @#'engine/kid-done!
        c-publisher (atom nil)
        paused (promise) go (promise)]
    (with-redefs [engine/publish-close-outcome! (fn [state report owner-token w]
                                                  (when (identical? w c) (reset! c-publisher (Thread/currentThread)))
                                                  (orig-publish state report owner-token w))
                  engine/kid-done! (fn [t reason async?]
                                     (let [r (orig-kid-done t reason async?)]
                                       (when (identical? (Thread/currentThread) @c-publisher)
                                         (reset! c-publisher nil)
                                         (deliver paused true)
                                         ;; held until the test releases it
                                         @go)
                                       r))]
      (try
        (let [releasing (future (core/release-world! a))
              waiter (future (let [r (core/await-complete a 30000 ::timeout)]
                               [r (core/complete? c)]))]
          (is (deref paused 30000 false) "C's publisher paused right after acknowledging A")
          (is (= [true true] (deref waiter 30000 ::hung)) "A announced: C is complete")
          (deliver go true)
          (deref releasing 30000 nil)
          (is (core/complete? c)))
        (finally (deliver go true))))))

(deftest a-callback-may-wait-for-engine-progress-on-a-blocked-submitter
  ;; The callback-threads contract (spec §5.0), allowed case: t1 is inside
  ;; a blocking value on A when t2's host item on A queues behind it; that
  ;; item's after-gate action runs on t1, which combined inline, and waits
  ;; there for engine progress: a host-call! reply of B, whose gate is held
  ;; until t1 waits for that reply, and the completion of D, released only
  ;; once the wait is registered. Both arrive, and t1's value returns.
  (let [a (core/world)
        b (core/world)
        d (core/world)
        s (core/with-world a (core/signal 1))
        op (closed-operation)
        b-held (promise) b-go (promise)
        orig-result @#'engine/debtor-result
        armed (atom false)
        t1 (promise)
        cb-result (promise)
        ;; one consistent snapshot: t1 parked in host-call!'s reply wait (the
        ;; promise deref host-call-for! makes), state and stack from one
        ;; ThreadInfo
        in-reply-wait? (fn []
                         (when-let [ti (.getThreadInfo (java.lang.management.ManagementFactory/getThreadMXBean)
                                                       (.getId ^Thread @t1) 64)]
                           (let [st (.getStackTrace ti)
                                 i (first (keep-indexed (fn [i ^StackTraceElement f]
                                                          (when (re-find #"host_call_for_BANG_" (.getClassName f)) i))
                                                        st))]
                             (and (#{Thread$State/WAITING Thread$State/TIMED_WAITING} (.getThreadState ti))
                                  i (pos? i)
                                  (= "clojure.core$deref" (.getClassName ^StackTraceElement (aget st (dec i))))))))]
    (try
      (future (engine/host! b (fn [] (deliver b-held true) @b-go nil)))
      (is (deref b-held 30000 false) "B's gate is held")
      (with-redefs [engine/debtor-result
                    (fn [x]
                      (when (compare-and-set! armed true false)
                        (future (engine/host! a (fn []
                                                  (core/observe-close!
                                                   op (fn [_]
                                                        (deliver cb-result
                                                                 [(identical? (Thread/currentThread) @t1)
                                                                  (core/host-call! b (fn [] :b-reply))
                                                                  (core/await-complete d 30000 ::timeout)])))
                                                  nil)))
                        (within-5s #(not (hs/mpsc-empty? (aget ^objects a (int rw/W-INGRESS))))))
                      (orig-result x))]
        (reset! armed true)
        (let [v (future (deliver t1 (Thread/currentThread)) (core/value s 30000 ::timeout))]
          (is (within-5s in-reply-wait?) "the action waits for B's reply on t1")
          (deliver b-go true)
          (is (within-5s #(seq @(aget ^objects d (int rw/W-COMPLETE-SUBS))))
              "the action's await-complete of D is registered")
          (core/release-world! d)
          (is (= 1 (deref v 30000 ::hung)) "t1's value returned")
          (is (= [true :b-reply true] (deref cb-result 30000 ::none))
              "the action ran on t1 and got its engine progress")))
      (finally (deliver b-go true)))))

(deftest a-registration-delivered-at-once-never-runs-under-a-gate
  ;; Spec §5.0: a registration whose event is past (on-joined of a task
  ;; whose world completed, observe-close! of a published report, on-cancel!
  ;; on a cancelled op) is delivered at registration: inside a gate as an
  ;; after-gate action of that gate, outside any gate synchronously. Every
  ;; gate release takes its batch, also a merge's second gate.
  (let [holding-gate? @#'engine/holding-gate?
        w (core/world)
        h (core/with-world w (task 1))
        _ (is (true? (core/await-joined h 30000 ::timeout)))
        _ (core/release-world! w)
        _ (is (true? (core/await-complete w 30000 ::timeout)))
        op (closed-operation)
        x (core/world)
        late (fn [register!]
               (let [in-item (promise) outside (atom nil)]
                 (engine/host! x (fn [] (register! #(deliver in-item (boolean (holding-gate?)))) nil))
                 (register! #(reset! outside (Thread/currentThread)))
                 [(deref in-item 30000 ::none) (identical? (Thread/currentThread) @outside)]))]
    (is (= [false true] (late #(core/on-joined h %))) "on-joined")
    (is (= [false true] (late (fn [cb] (core/observe-close! op (fn [_] (cb)))))) "observe-close!")
    (testing "observe-close! from an item of the child under a merge's second gate"
      ;; the parent's merge watch enters the child: the observer is in the
      ;; child's batch, taken at its gate's release and run by the merge's
      ;; caller after the parent's gate, before merge! returns
      (let [parent (core/world)
            s (core/with-world parent (core/signal :old))
            child (core/fork! parent {:mergeable? true})
            seen (promise) returned (atom false)]
        (core/write! (core/in-world child s) :new)
        (core/seal! child)
        (add-watch s ::merge
                   (fn [_ _ _ _]
                     (engine/host! child #(core/observe-close!
                                           op (fn [_] (deliver seen [(boolean (holding-gate?))
                                                                     (Thread/currentThread) @returned]))))))
        (is (true? (core/merge! parent child)))
        (reset! returned true)
        (is (= [false (Thread/currentThread) false] (deref seen 30000 ::none)))))
    (testing "on-cancel! on a cancelled op, from an item the start reached inline"
      ;; the hook throws and so does the op's *err*: its pending count ends
      (let [a (core/world) b (core/world)
            started (promise) go (promise) hook (promise)
            err (proxy [java.io.Writer] []
                  (write ([_] (throw (java.io.IOException. "closed")))
                    ([_ _ _] (throw (java.io.IOException. "closed"))))
                  (flush [] (throw (java.io.IOException. "closed")))
                  (close [] nil))
            t (binding [*err* err]
                (core/with-world a (task (await-op (fn [res _]
                                                     (deliver started true)
                                                     @go
                                                     (core/host-call! b (fn []
                                                                          (core/on-cancel! (fn []
                                                                                             (Thread/sleep 100)
                                                                                             (deliver hook (boolean (holding-gate?)))
                                                                                             (throw (ex-info "hook" {}))))
                                                                          nil))
                                                     (res :x))))))]
        (try
          (is (deref started 30000 false))
          (core/cancel-task! t)
          (deliver go true)
          (core/release-world! a)
          (is (true? (core/await-complete a 30000 ::timeout)))
          (is (realized? hook) "A's completion waited for the deferred hook")
          (is (false? (deref hook 30000 ::none)) "the hook ran after B's gate")
          (finally (deliver go true)))))
    (testing "a cancel hook whose submission is queued and then throws runs once"
      ;; the executor accepts the start, queues the first hook and throws
      ;; IllegalStateException, then accepts the second: each hook runs once
      ;; (the fallback or the queued run, never both) and the op joins
      (let [armed (atom true) queued-ran (promise)
            ex (reify java.util.concurrent.Executor
                 (execute [_ r]
                   (if (and (some #(re-find #"op_cancel" (.getClassName ^StackTraceElement %))
                                  (.getStackTrace (Thread/currentThread)))
                            (compare-and-set! armed true false))
                     (do (Thread/startVirtualThread
                          (fn [] (Thread/sleep 50) (try (.run ^Runnable r) (finally (deliver queued-ran true)))))
                         (throw (IllegalStateException. "queued, then threw")))
                     (Thread/startVirtualThread ^Runnable r))))
            a (core/world {:executor ex})
            runs [(atom 0) (atom 0)]
            started (promise) go (promise)
            t (core/with-world a (task (await-op (fn [res _]
                                                   (core/on-cancel! #(swap! (runs 0) inc))
                                                   (core/on-cancel! #(swap! (runs 1) inc))
                                                   (deliver started true)
                                                   @go
                                                   (res :x)))))]
        (try
          (is (deref started 30000 false))
          (core/cancel-task! t)
          (deliver go true)
          (core/release-world! a)
          (is (true? (core/await-complete a 30000 ::timeout)))
          (is (deref queued-ran 30000 false))
          (is (= [false 1 1] [@armed @(runs 0) @(runs 1)]))
          (finally (deliver go true)))))))

(deftest a-parking-action-never-holds-back-the-engine-lane
  ;; One unlock's after-gate batch, an action that parks first: every
  ;; engine-lane entry of the batch (an EngineAfter, a world's handoff) runs
  ;; while it parks; the actions keep their order. Also when the batch is
  ;; passed on to an enclosing gate (run under another world's gate).
  (let [run-after! @#'engine/run-after!]
    (doseq [forwarded? [false true]]
      (testing (if forwarded? "passed on to an enclosing gate" "after the gate")
        (let [a (core/world)
              w (core/world {:inline? false})
              order (atom [])
              parked (promise) unpark (promise) engine-ran (promise) drained (promise)
              cs (doto (java.util.ArrayList.)
                   (.add (fn [] (swap! order conj :a1) (deliver parked true) (deref unpark 10000 nil)))
                   (.add (org.replikativ.spindel.impl.engine.EngineAfter. #(deliver engine-ran true)))
                   (.add (fn [] (swap! order conj :a2)))
                   (.add w))
              _ (hs/mpsc-add! (aget ^objects w (int rw/W-INGRESS)) (fn [] (deliver drained true)))
              call (future (if forwarded?
                             (engine/host! a (fn [] (run-after! cs) :ok))
                             (do (run-after! cs) :ok)))]
          (is (deref parked 5000 false) "the action parks")
          (is (deref engine-ran 5000 false) "the EngineAfter entry ran")
          (is (deref drained 5000 false) "the world was handed off and drained")
          (is (= [:a1] @order))
          (deliver unpark true)
          (is (= :ok (deref call 5000 ::timeout)))
          (is (= [:a1 :a2] @order) "the actions in order"))))))

(deftest merge-watches-run-after-the-batch-and-child-close-request
  (let [parent (core/world)]
    (core/with-world parent
      (let [first-signal (core/signal :old-first)
            second-signal (core/signal :old-second)
            child (core/fork! parent {:mergeable? true})
            child-first (core/in-world child first-signal)
            child-second (core/in-world child second-signal)
            seen (atom [])]
        (core/write! child-first :new-first)
        (core/write! child-second :new-second)
        (core/seal! child)
        (add-watch first-signal ::first
                   (fn [_ _ old new]
                     (swap! seen conj
                            [old new (aget ^objects (engine/row-of second-signal) rw/X-VALUE)
                             (try
                               (engine/host! child #(do (core/unseal! child)
                                                        (core/write! child-first :late)
                                                        :written))
                               (catch clojure.lang.ExceptionInfo e
                                 (if (= ::core/released (:type (ex-data e))) :released e)))])))
        (add-watch second-signal ::second (fn [_ _ old new] (swap! seen conj [old new])))
        (is (true? (core/merge! parent child)))
        (is (= [[:old-first :new-first :new-second :released] [:old-second :new-second]] @seen))
        (is (true? (core/await-complete child 2000 ::timeout)))))))

;; ---------------------------------------------------------------------------
;; Randomized: merges, transfers and nested entries together

(deftest random-two-world-operations-never-deadlock
  (let [rnd (java.util.Random. 7)
        roots (vec (repeatedly 2 core/world))
        sigs (mapv #(core/with-world % (core/signal 0)) roots)
        ;; per family: root-owned forks to transfer, one signal each
        forks (vec (for [r roots] (vec (repeatedly 4 #(core/fork! r)))))
        fsigs (vec (for [[i fs] (map-indexed vector forks)] (mapv #(core/in-world % (sigs i)) fs)))
        failures (atom [])
        ok? (fn [e] (and (instance? clojure.lang.ExceptionInfo e)
                         (contains? #{::core/released ::core/sealed ::core/invalid} (:type (ex-data e)))))
        guarded (fn [f] (try (f) (catch Throwable e (when-not (ok? e) (swap! failures conj e)))))]
    ;; nested entries: a callback of each fork of the first family writes into
    ;; a fork of the second (one direction: no write ping-pong between them)
    (doseq [j (range 4)]
      (let [target ((fsigs 1) j)]
        (core/observe! ((fsigs 0) j) (fn [v _] (guarded #(core/write! target v))))))
    (let [workers (vec (for [t (range 4)]
                         (let [seed (.nextLong rnd)]
                           (daemon
                            (fn []
                              (let [r (java.util.Random. seed)]
                                (dotimes [k 150]
                                  (let [i (.nextInt r 2) a (.nextInt r 4) b (.nextInt r 4)
                                        fa ((forks i) a) fb ((forks i) b)]
                                    (case (.nextInt r 4)
                                      0 (guarded #(core/write! ((fsigs i) a) (+ (* 1000 t) k)))
                                      1 (guarded #(core/transfer! fa fb))
                                      2 (guarded #(core/transfer! fa (roots i)))
                                      3 (guarded #(let [c (core/fork! fa {:mergeable? true :owner (roots i)})]
                                                    (core/write! (core/in-world c ((fsigs i) a)) k)
                                                    (core/seal! c)
                                                    (core/merge! fa c))))))
                                :done))))))
          results (mapv (fn [[_ p]] (deref p 60000 ::stuck)) workers)
          dl (.findDeadlockedThreads (ManagementFactory/getThreadMXBean))]
      (is (every? #{:done} results) (str "workers: " results))
      (is (nil? dl) "no JVM-detected deadlock")
      (is (empty? @failures) (str "unexpected failures: " (take 3 @failures)))
      (run! core/release-world! roots))))

(deftest code-under-both-gates-of-a-merge-only-tries-a-gate
  ;; A watch fired by merge!(p, c)'s write runs while its thread holds p's
  ;; and c's gates. A merge!(p, x) there (x between p and c in the gate
  ;; order) must not wait for x's gate: a concurrent transfer of c away from
  ;; its owner x holds x (first in its order) and waits for c.
  (let [r (core/world)
        p (core/fork! r)
        s (core/with-world p (core/signal 1))
        x (core/fork! p {:mergeable? true})
        c (core/fork! p {:mergeable? true :owner x})
        gc (aget ^objects c rw/W-LOCK)
        t2 (promise)
        inner (promise)
        queued (promise)]
    (core/write! (core/in-world c s) 10)
    (core/seal! c)
    (add-watch s ::w (fn [_ _ _ n]
                       (when (= n 10)
                         (daemon #(deliver t2 (try (core/transfer! c r) (catch Throwable e e))))
                         (loop [k 0]
                           (when (and (not (.hasQueuedThreads ^ReentrantLock gc)) (< k 400))
                             (Thread/sleep 5) (recur (inc k))))
                         (deliver queued (.hasQueuedThreads ^ReentrantLock gc))
                         (deliver inner (try (core/merge! p x) (catch Throwable e e))))))
    (let [[_ outer] (daemon #(core/merge! p c))
          m (deref outer 6000 ::stuck)
          dl (.findDeadlockedThreads (ManagementFactory/getThreadMXBean))]
      (is (true? (deref queued 100 false)) "the fixture: the transfer holds x and waits for c")
      (is (true? m) "the outer merge returned")
      (is (false? (deref inner 2000 ::stuck)) "the merge under both gates refused: x's gate was held")
      (is (boolean? (deref t2 6000 ::stuck)) "the transfer returned")
      (is (nil? dl) "no JVM-detected deadlock"))
    (remove-watch s ::w)))

(deftest releasing-many-forks-prunes-in-near-linear-time
  ;; each released fork's cell leaves the owner's index without a scan of
  ;; all cells (review of #415: N=4000 took two minutes)
  (let [run (fn [n]
              (let [w (core/world)
                    _ (core/with-world w (core/signal 0))
                    forks (vec (for [_ (range n)] (core/fork! w)))
                    t0 (System/nanoTime)]
                (run! core/release-world! forks)
                (loop [k 0]
                  (when (and (pos? (:cells (:token-index (diag/census w)))) (< k 6000))
                    (Thread/sleep 5) (recur (inc k))))
                [(:cells (:token-index (diag/census w))) (/ (- (System/nanoTime) t0) 1e6)]))]
    (run 300)
    (let [[left ms] (run 2000)]
      (is (zero? left) "every cell was pruned")
      (is (< ms 10000) (str "2000 releases took " (long ms) " ms")))))
