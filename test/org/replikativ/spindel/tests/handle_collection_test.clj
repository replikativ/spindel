(ns org.replikativ.spindel.tests.handle-collection-test
  "Actual Cleaner-action injection, independent of host GC timing. Target
   aliases are lifecycle injections and are never used after their callback."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn- capture-handle [w make-handle]
  (let [register hs/on-collect! actions (atom []) thread (Thread/currentThread)
        h (with-redefs [hs/on-collect!
                        (fn [x action]
                          (if (and (instance? org.replikativ.spindel.core.Handle x)
                                   (identical? w (core/anchor-world x))
                                   (identical? thread (Thread/currentThread)))
                            (swap! actions conj [(hs/weak x) action])
                            (register x action)))]
            (make-handle))
        matches (filter #(identical? h (hs/deref-weak (first %))) @actions)]
    (assert (= 1 (count matches) (count @actions)))
    [h (second (first matches))]))

(defn- raw-row [w id] (hs/mget (aget ^objects w rw/W-REG) id))
(defn- row-id [h]
  (aget ^objects (aget ^objects (.-cell ^org.replikativ.spindel.core.Handle h) 0) rw/ID))
(defn- snapshot [^objects row]
  (when row
    {:id (aget row rw/ID) :type (aget row rw/TYPE)
     :handles (aget row rw/HANDLES) :refs (aget row rw/REFS)
     :epoch (System/identityHashCode (aget row (dec (alength row))))
     :idle (when (= rw/T-COMP (aget row rw/TYPE)) (aget row rw/C-IDLE))}))
(defn- checkpoint! [w]
  (core/assoc-in-world! w [:collection-checkpoint] true))
(defn- make-handle [w kind]
  (binding [core/*world* w]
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
          ;; MVCC: the owner keeps its row in place; a fork copies what it
          ;; touches into its own map, and observation alone copies nothing.
          (is (identical? basis (raw-row p id)) "the owner's row is the identity")
          (is (= copy-child? (contains? (aget ^objects c rw/W-FWD) id)))
          (is (= (and copy-parent? copy-child?) (contains? (aget ^objects sibling rw/W-FWD) id)))
          (is (= 1 (:handles (snapshot (raw-row target id)))))
          (is (zero? (:refs (snapshot (raw-row target id)))))
          (let [before (mapv #(snapshot (raw-row % id)) protected)
                rows-before (mapv #(raw-row % id) protected)]
            (action)
            ;; Inline, free gate: the actual host ingress committed synchronously.
            (is (nil? (raw-row target id)) "the dropped, unreferenced row retires")
            (is (= before (mapv #(snapshot (raw-row % id)) protected)))
            (is (every? true? (map identical? rows-before (map #(raw-row % id) protected))))
            (doseq [w protected] (checkpoint! w))
            (is (empty? @divergences) (str @divergences))
            (let [log-size (count (aget ^objects target rw/W-LOG))]
              (action)
              (is (= log-size (count (aget ^objects target rw/W-LOG))) "drop is idempotent")))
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
            (action)
            (is (= [0 1] ((juxt :handles :refs) (snapshot (raw-row c id)))))
            (is (= parent-before (snapshot (raw-row p id))))
            (is (empty? @divergences) (str @divergences))
            (let [log-size (count (aget ^objects c rw/W-LOG))]
              (action)
              (is (= log-size (count (aget ^objects c rw/W-LOG))))))
          (core/unpin! pin-handle)
          (is (nil? (raw-row c id)))
          (is (= :kept (core/value h)))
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
      (is (nil? (raw-row c id)))
      (let [parent-before (snapshot (raw-row p id))]
        (action)
        (is (nil? (raw-row c id)))
        (is (= parent-before (snapshot (raw-row p id))))
        (is (empty? (verify/violations c))))
      (finally
        (hs/fence! [h target other])
        (core/release-world! c)
        (core/release-world! p)))))

(deftest collection-after-world-release-preserves-host-rejection
  (let [w (core/world {:verify? true})
        [target action] (capture-handle w #(make-handle w :comp))]
    (core/release-world! w)
    (let [registered (set (hs/mkeys (aget ^objects w rw/W-REG)))]
      (is (true? (try (action) false
                      (catch clojure.lang.ExceptionInfo e (:spindel/released (ex-data e))))))
      (is (= registered (set (hs/mkeys (aget ^objects w rw/W-REG))))))
    (is (nil? (action)) "the original dropped flag makes a repeated notification inert")
    (hs/fence! target)))

(deftest collection-between-forked-offload-result-and-parent-commit
  ;; The same in-world/value bridge used by port.parallel-test, with one
  ;; fixed ordering. The target alias is not used after the injected event.
  (let [divergences (atom [])
        p (core/world {:verify? true :hook (verify/checking-hook divergences)})
        model (binding [core/*world* p] (spin (* 5 6)))
        id (row-id model) c (core/fork! p) sibling (core/fork! p)
        sh (core/in-world sibling model)
        prepared (promise) finish (promise) result (promise) sibling-settled (promise)
        [work sibling-work]
        (binding [core/*world* p]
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
      (let [action (deref prepared 2000 nil)]
        (is (some? action))
        (is (= [30 false] (deref sibling-settled 2000 ::timeout)))
        ;; The sibling's offload has published in the parent. Process one host
        ;; barrier so no world being inspected still has a slice in flight.
        (core/host-call! p (fn [] nil))
        (when action
          (is (not (identical? (raw-row p id) (raw-row c id))))
          (is (= 1 (:handles (snapshot (raw-row c id)))))
          (let [before (mapv #(snapshot (raw-row % id)) [p sibling])]
            (action)
            (is (nil? (raw-row c id)))
            (is (= before (mapv #(snapshot (raw-row % id)) [p sibling])))
            (checkpoint! p)
            (checkpoint! sibling)
            (is (empty? @divergences) (str @divergences)))))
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
        [h action] (capture-handle w #(binding [core/*world* w] (core/deferred)))]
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
    (is (nil? (action)))))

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
        (binding [core/*world* w]
          (let [s (core/signal 7)
                _ (core/release! s)          ; T19: Rule R removes s
                c (spin (core/track s) :read)]
            (core/observe! c (fn [v err?] (swap! seen conj [v err?])))
            (is (= 1 (count @seen)) "the run settles")
            (is (true? (second (first @seen))) "the read through a released handle fails")
            (is (:spindel/released (ex-data (ffirst @seen))))
            (is (:spindel/released (ex-data (try (core/write! s 8) nil (catch Exception e e))))
                "so does a host write")
            ;; a released handle whose row is still alive (another reason
            ;; retains it) works as before
            (let [s2 (core/signal 1)
                  c2 (spin (iv/get-new (core/track s2)))
                  seen2 (atom [])]
              (core/observe! c2 (fn [v _] (swap! seen2 conj v)))
              (core/release! s2)
              (core/write! s2 2)
              (is (= [1 2] @seen2) "the tracked signal lives on"))
            (is (empty? @div) (str "divergences: " (vec (take 2 @div))))))
        (core/release-world! w)))))

(defn- transient-alias-write!
  "A fork's own `in-world` alias of `s` writes it and is dropped: returns a
   weak reference to it and the fork's row. Its own frame, so no stack slot
   keeps the alias."
  [child s v]
  (let [a (core/in-world child s)]
    (core/write! a v)
    [(hs/weak a) (core/host-call! child #(core/row-of a))]))

(deftest ^:gap a-collected-fork-alias-leaves-the-lineage-handle-resolvable
  ;; The #414 probe (awaiting a decision: it reverses tested semantics). A
  ;; fork's `in-world` alias of the root's signal writes it and is collected.
  ;; Today its collection drops the allowance the fork inherited for the
  ;; handle (the alias is the fork's incarnation of it), Rule R removes the
  ;; fork's row, and a second `in-world` from the root's live handle is
  ;; refused (::released). Wanted: a live handle anywhere in the lineage
  ;; stays resolvable, with the fork's write kept. Run on demand (`-i :gap`).
  (doseq [opts [{} {:verify? true} {:verify-rows? true}]]
    (testing (pr-str opts)
      (let [div (atom [])
            w (core/world (cond-> opts (:verify? opts) (assoc :hook (verify/checking-hook div))))
            s (binding [core/*world* w] (core/signal 7))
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
          (is (= 90 (binding [core/*world* child]
                      (core/value (spin (* 10 (iv/get-new (core/track b)))) 3000 ::timeout)))))
        (is (= 7 (core/value s 3000 ::timeout)) "the root is untouched")
        (is (empty? @div) (str "divergences: " (vec (take 2 @div))))
        (core/release-world! child)
        (core/release-world! w)))))
