(ns org.replikativ.spindel.tests.completion-test
  "C1 world completion (c1-cancellation-joins-design.md W1-W2, R1-R2): a
   world is complete when it is released, every run has retired (also runs
   whose host work ignores interruption) and every world it owns is complete
   or was collected."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.testing.modes :as modes]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(use-fixtures :each modes/both-modes)

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- stubborn
  "Host work that ignores interruption until `stop` is delivered."
  [stop started]
  (fn []
    (deliver started true)
    (loop [] (when-not (realized? stop) (try (Thread/sleep 5) (catch InterruptedException _)) (recur)))
    :stopped))

(deftest an-idle-world-completes-at-release
  (checked
   (let [w (vworld)]
     (core/with-world w
       (is (= 3 (core/value (task (+ 1 2)) 2000 ::timeout))))
     (is (not (core/complete? w)))
     (core/release-world! w)
     (is (true? (core/await-complete w 2000 ::timeout)))
     (is (core/complete? w)))))

(deftest completion-waits-for-host-work-that-ignores-interruption
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [t (task (core/offload (stubborn stop started)))]
         (deref started 2000 nil)
         (core/release-world! w)
         (is (thrown? Exception (core/value t 2000 ::timeout)) "settlement is prompt (::released)")
         (is (= ::timeout (core/await-complete w 100 ::timeout)) "the offload still runs")
         (deliver stop true)
         (is (true? (core/await-complete w 2000 ::timeout)) "complete once it has returned"))))))

(deftest a-root-computation-in-cleanup-keeps-the-world-incomplete
  ;; its run is not under the root scope's tasks (review 4A)
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [c (spin (core/offload (stubborn stop started)))
             u (core/observe! c (fn [_ _]))]
         (deref started 2000 nil)
         (core/release-world! w)
         (is (= ::timeout (core/await-complete w 100 ::timeout)))
         (deliver stop true)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest an-owner-completes-after-its-forks
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [s (core/signal 0)
             child (core/fork! w)]
         (core/with-world child (task (core/offload (stubborn stop started))))
         (deref started 2000 nil)
         (core/release-world! w)           ; F2: releases the child (root-owned, weakly)
         (is (= ::timeout (core/await-complete w 100 ::timeout)) "the child's offload still runs")
         (is (not (core/complete? child)))
         (deliver stop true)
         (is (true? (core/await-complete child 2000 ::timeout)))
         (is (true? (core/await-complete w 2000 ::timeout)) "then the owner"))))))

(deftest a-fork-effect-child-is-an-obligation-of-its-owner
  (checked
   (let [w (vworld) stop (promise) started (promise) kid (promise)]
     (core/with-world w
       (let [gate (core/deferred)
             t (task (let [[side child] (core/fork)]
                       (if (= side :child)
                         (core/offload (stubborn stop started))
                         (do (deliver kid child) (await gate) :parent))))]
         (deref kid 2000 nil)
         (deref started 2000 nil)
         (core/deliver! gate :go)
         (is (= :parent (core/value t 2000 ::timeout)))   ; its run scope closes: the child is released
         (core/release-world! w)
         (is (= ::timeout (core/await-complete w 100 ::timeout)))
         (deliver stop true)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(defn- stuck-fork!
  "A host fork with a run parked on a deferred nobody else can deliver (as in
   lifecycle-test)."
  [w]
  (let [c (core/fork! w)
        d (core/deferred c)]
    (core/with-world c (task (await d)))
    c))

(deftest a-collected-child-ends-its-obligation
  ;; a weakly held host fork dropped by the host is collected without being
  ;; released (Z#58): that ends its owner's obligation (R2)
  (let [w (core/world)
        probe (java.lang.ref.WeakReference. (stuck-fork! w))]
    ;; no local may hold the referent while collecting (an `and` on `.get` would)
    (is (loop [n 0] (cond (nil? (.get probe)) true (> n 40) false
                          :else (do (System/gc) (Thread/sleep 25) (recur (inc n)))))
        "the dropped stuck host fork is collected")
    (Thread/sleep 50)
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest an-unborn-instance-discarded-is-complete
  (let [w (core/world) pubs (atom {})]
    (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
    (core/with-world w
      (task (core/savepoint :choose :b))
      (is (wait-until #(get @pubs :b)))
      (let [i (core/instantiate (get @pubs :b))]
        (core/release-world! i)
        (is (true? (core/await-complete i 2000 ::timeout)) "nothing in it ever ran")
        (core/abandon! (get @pubs :b))))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest a-fork-of-an-unentered-fork-is-released-first
  (testing "an operation that its source only holds dormant acknowledges once"
    (let [w (core/world)
          _ (core/with-world w (core/task (core/await-op (fn [_ _]))))
          child (core/fork! w)
          grandchild (core/fork! child)]
      (core/release-world! grandchild)
      (is (true? (core/await-complete grandchild 2000 ::timeout)))
      (core/release-world! child)
      (is (true? (core/await-complete child 2000 ::timeout))))))

(deftest a-fork-discharges-an-inherited-cancelling-resource
  ;; R1: the parent's cancelled offload acknowledges only in the parent; the
  ;; child has no counterpart and must not wait for it
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [t (task (core/offload (stubborn stop started)))]
         (deref started 2000 nil)
         (core/cancel-task! t)               ; cancelling: waits for the physical return
         (let [child (core/fork! w)]
           (core/release-world! child)
           (is (true? (core/await-complete child 2000 ::timeout)) "discharged in the child")
           (core/release-world! w)
           (is (= ::timeout (core/await-complete w 100 ::timeout)) "the parent still waits")
           (deliver stop true)
           (is (true? (core/await-complete w 2000 ::timeout)))))))))

(deftest subscriptions
  (let [w (core/world) calls (atom [])]
    (let [withdraw (core/on-complete w #(swap! calls conj :withdrawn))]
      (core/on-complete w #(swap! calls conj :a))
      (withdraw)
      (core/release-world! w)
      (is (true? (core/await-complete w 2000 ::timeout)))
      (is (wait-until #(= [:a] @calls)) "a withdrawn subscription never runs")
      (core/on-complete w #(swap! calls conj :late))
      (is (wait-until #(= [:a :late] @calls)) "a subscription after completion runs at once"))))

(deftest a-fork-starts-with-its-own-ledger
  (checked
   (let [w (vworld) calls (atom 0)]
     (core/with-world w
       (core/on-complete w #(swap! calls inc))
       (core/signal 0)
       (let [child (core/fork! w)]
         (core/release-world! child)
         (is (true? (core/await-complete child 2000 ::timeout)))
         (Thread/sleep 50)
         (is (zero? @calls) "the parent's subscription is not inherited")
         (is (not (core/complete? w)))
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout)))
         (is (wait-until #(= 1 @calls))))))))

(deftest cancellation-reaches-explicit-subscopes-at-once
  ;; R4: the parent's host work waits for a task inside its explicit scope to
  ;; stop; before, that task was cancelled only at the parent's retirement,
  ;; which waits for the host work (a cycle)
  (checked
   (let [w (vworld) child-done (promise) waiting (promise)]
     (core/with-world w
       (let [t (task (core/with-scope
                       (task (try (await (core/deferred)) (finally (deliver child-done :stopped))))
                       (core/offload (fn [] (deliver waiting true) (deref child-done 3000 :late)))))]
         (deref waiting 2000 nil)
         (core/cancel-task! t)
         (is (= :stopped (deref child-done 1000 ::slow)) "the scoped child is cancelled with the request")
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest finalizers-are-synchronous
  ;; W4: a suspending effect in a finally clause fails, on normal and on
  ;; cancellation entry; a settled await does not suspend and is allowed
  (checked
   (let [w (vworld) seen (atom [])]
     (core/with-world w
       (let [d (core/deferred)
             done (core/deferred)
             _ (core/deliver! done :ready)
             t1 (task (try :body
                           (finally (try (await done)
                                         (catch Exception e (swap! seen conj [:settled (:reason (ex-data e))])))
                                    (try (await d)
                                         (catch Exception e (swap! seen conj [:normal (:reason (ex-data e))]))))))
             _ (is (= :body (core/value t1 2000 ::timeout)))
             started (promise)
             t2 (task (try (deliver started true) (await d)
                           (finally (try (core/sleep 10)
                                         (catch Exception e (swap! seen conj [:cancel (:reason (ex-data e))]))))))]
         (deref started 2000 nil)
         (core/cancel-task! t2)
         (is (wait-until #(= 3 (count @seen))))
         (is (= #{[:settled :finalizer] [:normal :finalizer] [:cancel :finalizer]} (set @seen)))
         ;; the depth is restored: the body after a finally may suspend again
         (let [t3 (task (try 1 (finally nil)) (core/sleep 1) :after)]
           (is (= :after (core/value t3 2000 ::timeout))))))
     (core/release-world! w))))

(deftest idle-is-a-snapshot-not-completion
  (let [w (core/world) stop (promise) started (promise)]
    (core/with-world w
      (let [parked (task (await (core/deferred)))]
        (is (wait-until #(core/idle? w)) "a task parked on a deferred leaves the world idle")
        (let [t (task (core/offload (stubborn stop started)))]
          (deref started 2000 nil)
          (is (not (core/idle? w)) "an outstanding offload is not idle")
          (core/cancel-task! t)
          (is (not (core/idle? w)) "nor a cancelling one that ignores interruption")
          (deliver stop true)
          (is (wait-until #(core/idle? w))))))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest a-ready-await-in-a-cancellation-finalizer-is-refused-explicitly
  ;; review finding 4: never a silently dropped continuation
  (let [w (core/world) seen (atom [])]
    (core/with-world w
      (let [ready (core/deferred) _ (core/deliver! ready :r) started (promise)
            t (task (try (deliver started true) (await (core/deferred))
                         (finally (swap! seen conj :entered)
                                  (try (await ready)
                                       (catch Exception e (swap! seen conj (:reason (ex-data e)))))
                                  (swap! seen conj :rest))))]
        (deref started 2000 nil)
        (core/cancel-task! t)
        (is (wait-until #(= [:entered :finalizer :rest] @seen)))))
    (core/release-world! w)))

(deftest a-child-callback-may-wait-for-its-owner
  ;; review finding 5: the owner's acknowledgement precedes the child's
  ;; subscribers
  (let [w (core/world) result (promise)]
    (core/with-world w (core/signal 0))
    (let [child (core/fork! w)]
      (core/on-complete child #(future (deliver result (core/await-complete w 2000 ::timeout))))
      (core/release-world! w)
      (is (true? (deref result 3000 ::slow))))))

(deftest a-child-completed-before-its-acceptance-is-acknowledged
  ;; review finding 2: ownership by another world queued behind its busy gate
  (let [src (core/world) _ (core/with-world src (core/signal 0))
        owner (core/fork! src) hold (promise) holding (promise)]
    (future (core/host-call! owner (fn [] (deliver holding true) (deref hold 5000 nil) nil)))
    (deref holding 2000 nil)
    (let [child (core/fork! src {:owner owner})]
      (core/release-world! child)
      (is (true? (core/await-complete child 2000 ::timeout)))
      (deliver hold true)
      (Thread/sleep 50)
      (core/release-world! owner)
      (is (true? (core/await-complete owner 2000 ::timeout))))))

(deftest a-cleanup-slice-after-release-adds-no-root
  ;; ansatz C1 stage B: a finalizer running after T21 may write, deliver,
  ;; post, release and close (Z#40), but an observe, pin or host wait from
  ;; there would be a new root, and the computation it demands could start
  ;; after the world completed
  (checked
   (let [w (vworld) seen (atom []) runs (atom 0)]
     (core/with-world w
       (let [s (core/signal 0)
             c2 (spin (swap! runs inc) (* 10 (iv/get-new (track s))))
             attempt (fn [label f] (try (f) [label :accepted]
                                        (catch Exception e [label (if (= ::core/released (:type (ex-data e))) :released e)])))
             c (spin (try (await (core/deferred))
                          (finally
                            (swap! seen conj (attempt :observe #(core/observe! c2 (fn [_ _]))))
                            (swap! seen conj (attempt :pin #(core/pin! c2)))
                            ;; §4.3: the calling thread observes the release during the
                            ;; call: it throws, as observe! does, and no callback runs
                            (swap! seen conj (attempt :value-async #(core/value-async c2 (fn [v _] (swap! seen conj [:callback v])))))
                            (swap! seen conj (attempt :write #(core/write! s 5))))))
             _ (core/observe! c (fn [_ _]))]
         (core/value (core/signal 0) 200 nil)
         (core/release-world! w)
         (is (true? (core/await-complete w 2000 ::timeout)))
         (is (wait-until #(= 4 (count @seen))))
         (is (= #{[:observe :released] [:pin :released] [:value-async :released] [:write :accepted]} (set @seen)))
         (is (zero? @runs) "the computation never ran"))))))

(deftest a-root-queued-before-release-is-revoked-not-thrown
  ;; Z#68: an observe or pin admitted before T21 but processed after it, in a
  ;; turn another thread drains, is revoked as T21 revokes roots (callback
  ;; ::released, pin dropped); the refusal never reaches the draining thread
  ;; (foerster SMC: release-world! threw an observer's refusal)
  (doseq [op [:observe :pin]]
    (checked
     (let [w (vworld)
           s (core/with-world w (core/signal 1))
           got (promise)
           queued (promise)]
       ;; the turn after the release is this thread's: it is the drainer
       (is (nil? (try (with-held-gate [w :turn]
                        (deliver queued (future (case op
                                                  :observe (core/observe! s (fn [v err?] (deliver got [(= ::core/released (:type (ex-data v))) err?])))
                                                  :pin (core/pin! s))))
                        (is (wait-until #(not (hs/mpsc-empty? (aget ^objects w rw/W-INGRESS)))) "admitted and queued behind the gate")
                        (core/release-world! w))  ; T21 first, under the held gate
                      nil
                      (catch Throwable t t)))
           (str op ": the drainer gets no refusal"))
       (do (deref @queued 2000 ::timeout)
           (when (= op :observe)
             (is (= [true true] (deref got 2000 ::timeout)) "the observer receives ::released"))
           (is (not-any? #(#{:observe :pin} (first (:item %))) (verify/log w)) "no root item")
           (is (true? (core/await-complete w 2000 ::timeout))))))))

;; T21/Z#68: an observe or pin admitted before T21 and processed after it by
;; its caller's own thread, in a turn (behind another queued item), still
;; reaches its caller: the refusal is thrown to it, not to the turn, where
;; it was isolated and lost (foerster: a savepoint session's end watch was
;; dropped, and a cancelled inference never joined)
(deftest a-root-refused-in-its-callers-own-turn-reaches-the-caller
  (doseq [op [:observe :pin]]
    (checked
     (let [w (vworld)
           s (core/with-world w (core/signal 1))
           got (promise)
           admit @#'engine/admit-world!
           armed (atom true)
           outcome (with-redefs-fn
                     {#'engine/admit-world!
                      (fn [x]
                        (admit x)
                        ;; admitted: now T21 commits, and another item is
                        ;; queued ahead of this one, so the caller's thread
                        ;; enqueues its item and processes it in a turn
                        (when (and (identical? x w) (compare-and-set! armed true false))
                          (core/release-world! w)
                          ;; another thread may hold the gate (a handoff
                          ;; under load): wait for the release's commit
                          (is (wait-until #(core/released? w)))
                          (hs/mpsc-add! (aget ^objects w rw/W-INGRESS) (fn [] nil))))}
                     #(try (case op
                             :observe (core/observe! s (fn [v err?] (deliver got [(= ::core/released (:type (ex-data v))) err?])))
                             :pin (core/pin! s))
                           :returned
                           (catch clojure.lang.ExceptionInfo e
                             (if (= ::core/released (:type (ex-data e))) :released (throw e)))))]
       (is (false? @armed) "the interleaving was injected")
       (is (= :released outcome) (str op ": the caller receives the refusal"))
       (when (= op :observe)
         (is (= ::none (deref got 200 ::none)) "and no callback besides"))
       (is (not-any? #(#{:observe :pin} (first (:item %))) (verify/log w)) "no root item")
       (is (true? (core/await-complete w 2000 ::timeout)))))))

(deftest a-fork-at-a-queued-cancellation-acknowledges-only-once
  (let [queue (java.util.concurrent.LinkedBlockingQueue.)
        acks (atom {})
        w (core/world {:executor (reify java.util.concurrent.Executor
                                   (execute [_ r] (.add queue r)))
                       :verify? true
                       :hook (fn [world [op]]
                               (when (= :resource-ack op)
                                 (swap! acks update (core/world-id world) (fnil inc 0))))})
        child (core/with-world w
                (let [t (task (core/sleep 60000))]
                  (core/host-call! w #(do (core/cancel-task! t) (core/fork! w)))))
        ;; The next host fork can cut the child's state before its first drain.
        grandchild (core/fork! child)
        worlds [grandchild child w]]
    (try
      (doseq [world worlds] (engine/host! world (fn [] nil)))
      (loop [] (when-let [r (.poll queue)] (.run ^Runnable r) (recur)))
      (when (modes/verify?) (is (= (zipmap (map core/world-id worlds) (repeat 1)) @acks)))
      (finally (doseq [world worlds] (core/release-world! world))))
    ;; a handoff after the release (another thread's turn under load) lands
    ;; on this manual executor: keep running it while waiting
    (let [deadline (+ (System/currentTimeMillis) 5000)]
      (loop []
        (loop [] (when-let [r (.poll queue)] (.run ^Runnable r) (recur)))
        (when (and (not (every? core/complete? worlds)) (< (System/currentTimeMillis) deadline))
          (Thread/sleep 5)
          (recur))))
    (doseq [world worlds] (is (true? (core/complete? world))))))

(defn- run-ids
  "The IDs of `w`'s unretired runs (W-RUN-ROWS), read under its gate."
  [w]
  (let [p (promise)]
    (engine/host! w #(deliver p (set (some-> (rw/g w rw/W-RUN-ROWS) hs/mkeys))))
    (deref p 2000 ::timeout)))

(deftest forks-and-instances-retire-runs-in-their-own-run-map
  ;; C1 W1: a fork or instance copies its parent's unretired runs; retiring
  ;; an inherited run in the copy never touches the parent's (or a sibling's)
  (let [w (core/world {:slice-ms 0})
        d (core/deferred w)
        pub (promise)
        _ (core/install-handlers! w {:choose #(deliver pub %)})
        t (core/with-world w (task (core/await d)))
        waiting (run-ids w)
        sp-task (core/with-world w (task (inc (core/savepoint :choose nil))))
        p (deref pub 2000 nil)
        parent (run-ids w)]
    (is (some? p))
    (is (= 1 (count waiting)))
    (is (= 2 (count parent)))
    (let [c (core/fork! w)]
      (is (not (identical? (rw/g w rw/W-RUN-ROWS) (rw/g c rw/W-RUN-ROWS))))
      (core/deliver! (core/in-world c d) :go)
      (is (= :go (core/value (core/in-world c t) 2000 ::timeout)))
      ;; the parked savepoint run is not held by root 6 in the fork either
      (is (wait-until #(empty? (run-ids c))))
      (is (= parent (run-ids w)) "the parent keeps its runs")
      (core/release-world! c))
    (let [a (core/instantiate p) b (core/instantiate p)]
      (is (not (identical? (rw/g a rw/W-RUN-ROWS) (rw/g b rw/W-RUN-ROWS))))
      (core/activate! a 1)
      (is (= 2 (core/value (core/in-world a sp-task) 2000 ::timeout)))
      (is (wait-until #(= waiting (run-ids a))))
      (is (= parent (run-ids w)))
      (is (= parent (run-ids b)) "a sibling instance keeps its inherited runs")
      (core/release-world! a)
      (core/release-world! b))
    (core/release-world! w)
    (is (true? (core/await-complete w 2000 ::timeout)))))
