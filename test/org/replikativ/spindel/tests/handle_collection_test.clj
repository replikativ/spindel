(ns org.replikativ.spindel.tests.handle-collection-test
  "Actual Cleaner-action injection, independent of host GC timing. Target
   aliases are lifecycle injections and are never used after their callback.
   Fork = snapshot: a generation's carrier (shared by the aliases that
   joined it in the row's creating world) has the collection action; an
   alias of an inherited row registers none."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn- carrier-world [c]
  (hs/deref-weak (aget ^objects (.-gen ^org.replikativ.spindel.impl.engine.Carrier c) 1)))

(defn- capture-handle
  "Makes a handle in `w`, capturing the collection action of the carrier it
   joined (nil when it registered none: an inherited row's alias)."
  [w make-handle]
  (let [register hs/on-collect! actions (atom []) thread (Thread/currentThread)
        h (with-redefs [hs/on-collect!
                        (fn [x action]
                          (if (and (instance? org.replikativ.spindel.impl.engine.Carrier x)
                                   (identical? w (carrier-world x))
                                   (identical? thread (Thread/currentThread)))
                            (swap! actions conj [(hs/weak x) action])
                            (register x action)))]
            (make-handle))]
    (assert (<= (count @actions) 1))
    [h (second (first @actions))]))

(defn- raw-row [w id] (hs/mget (aget ^objects w rw/W-REG) id))
(defn- row-id [h]
  (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0) rw/ID))
(defn- snapshot [^objects row]
  (when row
    {:id (aget row rw/ID) :type (aget row rw/TYPE)
     :handles (aget row rw/HANDLES) :refs (aget row rw/REFS)
     :epoch (System/identityHashCode (aget row (dec (alength row))))
     :idle (when (= rw/T-COMP (aget row rw/TYPE)) (aget row rw/C-IDLE))}))
(defn- checkpoint! [w]
  (core/assoc-in-world! w [:collection-checkpoint] true))
(defn- make-handle [w kind]
  (core/with-world w
    (case kind
      :comp (spin :kept)
      :task (task :kept)
      :deferred (let [d (core/deferred)] (core/deliver! d :kept) d))))

(deftest collection-drops-only-the-owning-worlds-canonical-row
  (doseq [kind [:comp :task :deferred]
          origin [:child :parent]
          [copy-parent? copy-child?] [[false false] [false true] [true false] [true true]]]
    (testing (str [kind origin copy-parent? copy-child?])
      (let [divergences (atom [])
            p (core/world {:verify? true :hook (verify/checking-hook divergences)})
            [h parent-action] (if (= origin :parent)
                                (capture-handle p #(make-handle p kind))
                                [(make-handle p kind) nil])
            _ (is (= :kept (core/value h)))
            id (row-id h) basis (raw-row p id)
            c (core/fork! p) sibling (core/fork! p)
            [ch child-action] (if (= origin :child)
                                (capture-handle c #(core/in-world c h))
                                [(core/in-world c h) nil])
            sh (core/in-world sibling h)
            target (if (= origin :child) c p)
            protected (if (= origin :child) [p sibling] [c sibling])
            action (or parent-action child-action)]
        (try
          (when copy-parent? (is (= :kept (core/value h))))
          (when copy-child? (is (= :kept (core/value ch))))
          (when (and copy-parent? copy-child?) (is (= :kept (core/value sh))))
          ;; MVCC: the owner keeps its row in place; a fork copies an
          ;; inherited row only to change it (SF4): a read of a task or a
          ;; deferred copies nothing, the demand on an idle computation
          ;; validates it (a write)
          (is (identical? basis (raw-row p id)) "the owner's row is the identity")
          (is (= (and (= kind :comp) copy-child?) (contains? (aget ^objects c rw/W-FWD) id)))
          (is (= (and (= kind :comp) copy-parent? copy-child?) (contains? (aget ^objects sibling rw/W-FWD) id)))
          (is (= 1 (:handles (snapshot (raw-row target id)))))
          (is (zero? (:refs (snapshot (raw-row target id)))))
          (if (= origin :child)
            ;; fork = snapshot: the fork's alias of an inherited row carries no
            ;; allowance, so its collection has nothing to drop
            (do (is (nil? action) "an inherited row's alias registers no action")
                (is (some? (raw-row c id)) "the inherited row stays in the fork"))
            (let [before (mapv #(snapshot (raw-row % id)) protected)
                  rows-before (mapv #(raw-row % id) protected)]
              (verify/run-collection-action! action)
              ;; Inline, free gate: the actual host ingress committed synchronously.
              (is (nil? (raw-row target id)) "the dropped, unreferenced row retires")
              (is (= before (mapv #(snapshot (raw-row % id)) protected)))
              (is (every? true? (map identical? rows-before (map #(raw-row % id) protected))))
              (doseq [w protected] (checkpoint! w))
              (is (empty? @divergences) (str @divergences))
              (let [log-size (count (aget ^objects target rw/W-LOG))]
                (verify/run-collection-action! action)
                (is (= log-size (count (aget ^objects target rw/W-LOG))) "drop is idempotent"))))
          ;; Only unaffected handles are used after the injected event.
          (doseq [kept (if (= origin :child) [h sh] [ch sh])]
            (is (= :kept (core/value kept)))
            (hs/fence! kept))
          (finally
            (hs/fence! [h ch sh])
            (doseq [w [c sibling p]] (core/release-world! w))))))))

(deftest collection-preserves-a-row-with-an-engine-reason
  (doseq [kind [:comp :task :deferred]]
    (testing kind
      (let [divergences (atom [])
            p (core/world {:verify? true :hook (verify/checking-hook divergences)})
            h (make-handle p kind) _ (core/value h)
            id (row-id h) c (core/fork! p)
            [target action] (capture-handle c #(core/in-world c h))
            ;; The pin has its own tooling alias; the injected target is never
            ;; used again. This tests allowance retirement, not alias accounting.
            pin-handle (core/in-world c h)]
        (try
          (core/pin! pin-handle)
          (let [before (snapshot (raw-row c id)) parent-before (snapshot (raw-row p id))]
            (is (= [1 1] [(:handles before) (:refs before)]))
            (is (nil? action) "the fork's alias of an inherited row registers no action")
            (is (= parent-before (snapshot (raw-row p id))))
            (is (empty? @divergences) (str @divergences)))
          (core/unpin! pin-handle)
          (is (some? (raw-row c id)) "fork = snapshot: the inherited row stays after the unpin")
          (is (= :kept (core/value h)))
          (is (= :kept (core/value pin-handle)))
          (finally
            (hs/fence! [h target pin-handle])
            (core/release-world! c)
            (core/release-world! p)))))))

(deftest stale-collection-does-not-register-a-retired-row
  (let [p (core/world {:verify? true}) h (make-handle p :comp)
        _ (core/value h) id (row-id h) c (core/fork! p)
        [target action] (capture-handle c #(core/in-world c h))
        other (core/in-world c h)]
    (try
      (core/release! other)
      ;; A3: the released object fails; the inherited row stays (fork = snapshot)
      (is (= ::core/released (:type (ex-data (try (core/value other) nil (catch Exception e e))))))
      (is (some? (raw-row c id)))
      (is (nil? action) "no action for an inherited row's alias")
      (is (= :kept (core/value (core/in-world c h))))
      (is (empty? (verify/violations c)))
      (finally
        (hs/fence! [h target other])
        (core/release-world! c)
        (core/release-world! p)))))

(deftest collection-after-world-release-preserves-host-rejection
  (let [w (core/world {:verify? true})
        [target action] (capture-handle w #(make-handle w :comp))]
    (core/release-world! w)
    (let [registered (set (hs/mkeys (aget ^objects w rw/W-REG)))]
      (is (true? (try (verify/run-collection-action! action) false
                      (catch clojure.lang.ExceptionInfo e (= ::core/released (:type (ex-data e)))))))
      (is (= registered (set (hs/mkeys (aget ^objects w rw/W-REG))))))
    (is (nil? (verify/run-collection-action! action)) "the original dropped flag makes a repeated notification inert")
    (hs/fence! target)))

(deftest collection-between-forked-offload-result-and-parent-commit
  ;; The same in-world/value bridge used by port.parallel-test, with one
  ;; fixed ordering. The target alias is not used after the injected event.
  (let [divergences (atom [])
        p (core/world {:verify? true :hook (verify/checking-hook divergences)})
        model (core/with-world p (spin (* 5 6)))
        id (row-id model) c (core/fork! p) sibling (core/fork! p)
        sh (core/in-world sibling model)
        prepared (promise) finish (promise) result (promise) sibling-settled (promise)
        [work sibling-work]
        (core/with-world p
          (let [child-work (comb/blocking
                            #(let [[target action] (capture-handle c (fn [] (core/in-world c model)))
                                   value (core/value target)]
                               (deliver prepared action)
                               (deref finish 5000 ::timeout)
                               (hs/fence! target)
                               value))
                sibling-work (comb/blocking #(core/value sh))]
            [(comb/parallel child-work sibling-work) sibling-work]))]
    (try
      (core/value-async sibling-work #(deliver sibling-settled [%1 %2]))
      (core/value-async work #(deliver result [%1 %2]))
      (let [action (deref prepared 2000 ::timeout)]
        (is (not= ::timeout action))
        (is (= [30 false] (deref sibling-settled 2000 ::timeout)))
        ;; The sibling's offload has published in the parent. Process one host
        ;; barrier so no world being inspected still has a slice in flight.
        (core/host-call! p (fn [] nil))
        ;; the fork's alias of the inherited model registered no action, and
        ;; the fork keeps its row (fork = snapshot)
        (is (nil? action))
        (is (not (identical? (raw-row p id) (raw-row c id))))
        (is (= 1 (:handles (snapshot (raw-row c id)))))
        (checkpoint! p)
        (checkpoint! sibling)
        (is (empty? @divergences) (str @divergences)))
      (deliver finish true)
      (is (= [[30 30] false] (deref result 2000 ::timeout)))
      (is (= 30 (core/value model)))
      (is (= 30 (core/value sh)))
      (finally
        (deliver finish true)
        (hs/fence! [model sh work])
        (doseq [w [c sibling p]] (core/release-world! w))))))

(defn- closed-world-and-cleaner []
  (let [w (core/world {:verify? true})
        [h action] (capture-handle w #(core/with-world w (core/deferred)))]
    ;; A retained row would reach the world through its delivered value.
    (core/deliver! h w)
    (core/release-world! w)
    (is (true? (core/await-complete w 3000 false)))
    [(hs/weak w) action]))

(deftest a-registered-cleaner-allows-a-closed-world-to-collect
  (let [[world action] (closed-world-and-cleaner)]
    (dotimes [_ 100]
      (when (hs/deref-weak world)
        (System/gc)
        (Thread/sleep 20)))
    (is (nil? (hs/deref-weak world)))
    (is (nil? (verify/run-collection-action! action)))))

(deftest a-body-tracking-a-released-handle-links-no-removed-row
  ;; Review codex-1203 core #8, the handle side: T19 by hand drops the
  ;; signal's last allowance and Rule R removes it (no handle, no
  ;; reference), but a body still closes over the handle object. Rule R
  ;; marks the removed row in every mode, and a handle operation refuses it
  ;; (::released): the run fails instead of linking a dep edge to it.
  (doseq [opts [{} {:verify? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))
            seen (atom [])]
        (core/with-world w
          (let [s (core/signal 7)
                _ (core/release! s)          ; T19: Rule R removes s
                c (spin (core/track s) :read)]
            (core/observe! c (fn [v err?] (swap! seen conj [v err?])))
            (is (= 1 (count @seen)) "the run settles")
            (is (true? (second (first @seen))) "the read through a released handle fails")
            (is (= ::core/released (:type (ex-data (ffirst @seen)))))
            (is (= ::core/released (:type (ex-data (try (core/write! s 8) nil (catch Exception e e)))))
                "so does a host write")
            ;; A3: a released handle object fails even while its row lives
            ;; on (another reason retains it); another alias still works
            (let [s2 (core/signal 1)
                  r2 (core/world-ref s2)
                  c2 (spin (iv/get-new (core/track s2)))
                  seen2 (atom [])]
              (core/observe! c2 (fn [v _] (swap! seen2 conj v)))
              (core/release! s2)
              (is (= ::core/released (:type (ex-data (try (core/write! s2 2) nil (catch Exception e e)))))
                  "the released object refuses the write")
              (core/write! (core/resolve-ref w r2) 3)
              (is (= [1 3] @seen2) "the tracked signal lives on"))
            (is (empty? @div) (str "divergences: " (vec (take 2 @div))))))
        (core/release-world! w)))))

(defn- transient-alias-write!
  "A fork's own `in-world` alias of `s` writes it and is dropped: returns a
   weak reference to it and the fork's row. Its own frame, so no stack slot
   keeps the alias."
  [child s v]
  (let [a (core/in-world child s)]
    (core/write! a v)
    [(hs/weak a) (core/host-call! child #(engine/row-of a))]))

(deftest a-collected-fork-alias-leaves-the-lineage-handle-resolvable
  ;; The #414 probe, decided by fork = snapshot: a fork's `in-world` alias
  ;; of the root's signal writes it and is collected. The alias carried no
  ;; allowance (the row is inherited), so nothing is dropped: the fork keeps
  ;; the row and its write until it ends, and a second `in-world` from the
  ;; root's live handle resolves it.
  (doseq [opts [{} {:verify? true} {:verify-rows? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))
            s (core/with-world w (core/signal 7))
            child (core/fork! w)
            [wa row] (transient-alias-write! child s 8)]
        (loop [n 0]
          (when (and (< n 100) (some? (hs/deref-weak wa)))
            (System/gc) (Thread/sleep 20) (recur (inc n))))
        (is (nil? (hs/deref-weak wa)) "the alias was collected")
        (Thread/sleep 50)                       ; a capsule's drop job, had one been queued
        (is (= 1 (core/host-call! child #(aget ^objects row rw/HANDLES))) "the inherited allowance stays")
        (let [b (core/in-world child s)]
          (is (= 8 (core/value b 3000 ::timeout)) "the fork's write is kept")
          (core/write! b 9)
          (is (= 90 (core/with-world child
                      (core/value (spin (* 10 (iv/get-new (core/track b)))) 3000 ::timeout)))))
        (is (= 7 (core/value s 3000 ::timeout)) "the root is untouched")
        (is (empty? @div) (str "divergences: " (vec (take 2 @div))))
        (core/release-world! child)
        (core/release-world! w)))))
