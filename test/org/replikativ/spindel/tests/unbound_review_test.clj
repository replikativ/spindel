(ns org.replikativ.spindel.tests.unbound-review-test
  "Spec §5.0 (#464, design r8): one pin per finding of the code review of
   59a94eaa, each on the reviewer's trace. Queued registrations resolve
   their operand once and honour a withdrawal; withdrawn joins store
   nothing; synchronous admission comes before kind dispatch; constructors
   check their operands' kinds before creating anything; legacy `pub` makes
   its control stream in its creation world; `render!` admits its target
   world for an observation before mounting."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [spin task]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- outcome [^Throwable t]
  (let [d (ex-data t)]
    (if (:type d) [(keyword (name (:type d))) (:reason d)] [(.getSimpleName (class t)) (ex-message t)])))

(defn- attempt [f] (try [:ok (f)] (catch Throwable t [:threw (outcome t)])))

(def ^:private released [:threw [:released nil]])
(def ^:private b7 [:threw [:invalid :host-call]])
(def ^:private unbound [:threw [:invalid :unbound]])

(defn- cell ^objects [h] (.-cell ^org.replikativ.spindel.impl.engine.Handle h))
(defn- pending? [h] (nil? (aget (cell h) 0)))
(defn- creation-state [h]
  (let [m (aget (cell h) 2)] (when (map? m) (some-> (:pending m) (aget 0)))))
(defn- next-id ^long [w] (.get ^java.util.concurrent.atomic.AtomicLong (rw/g w rw/W-NEXT)))
(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- items [w tag] (filter #(= tag (first (:item %))) (verify/log w)))

(defn- in-callback
  "(f h) in a callback under w's gate, h made by (mk) on another thread
   while the callback holds the gate (its creation queued): f's outcome."
  [w mk f]
  (let [s (sp/signal w 0) hp (promise) out (promise)]
    (sp/value-async s (fn [_ _] (deliver out (attempt #(f (deref hp 5000 nil))))))
    (deliver hp (mk))
    (deref out 10000 [:timeout])))

(defn- cleanup-held
  "A world `c` (owned by a fresh root) whose run is held in cleanup after
   T21 until `(ack)`: [root c ack]."
  []
  (let [p (sp/world)
        c (sp/fork! p {:owner p})
        res (sp/fork! c {:owner c})
        ack (atom nil)
        hold (engine/cleanup-operation c res (fn [ok _] (reset! ack ok) nil))]
    (sp/with-world c (task (try :waiting (finally (sp/await-finalization hold)))))
    (assert (wait-until #(some? @ack)))
    [p c #(@ack nil)]))

(defn- refused-in-cleanup
  "In `c` (held in cleanup): T21 queued, then (mk) queued behind it from
   another thread, then each of `then` (fns of the handle) from its own
   thread, all before a turn: [h futures]. The creation is refused."
  [c mk & then]
  (let [[h fs] (with-held-gate [c :turn]
                 (future (sp/release-world! c))
                 (assert (wait-until #(= 1 (queued c))))
                 (let [h (deref (future (mk)) 5000 nil)]
                   [h (vec (map-indexed (fn [i f]
                                          (let [fu (future (attempt #(f h)))]
                                            (assert (wait-until #(= (+ 3 i) (queued c))))
                                            fu))
                                        then))]))]
    (assert (wait-until #(= :refused (creation-state h))))
    [h fs]))

;; ---------------------------------------------------------------------------
;; 1. Queued value-async/observe!: the withdrawal, and one resolution

(deftest a-withdrawal-before-the-edge-exists-suppresses-the-install
  ;; [creation, X, registration]: X runs after the creation bound the
  ;; handle and withdraws inline, before the edge exists. At 59a94eaa the
  ;; registration then installed its edge with the flag cleared
  (doseq [[op register tag] [[:value-async sp/value-async :host-await] [:observe! sp/observe! :observe]]]
    (testing (name op)
      (let [w (sp/world {:inline? false :budget 1 :slice-ms 0 :verify? true})
            ubox (atom nil)
            calls (atom 0)
            r (in-callback w #(sp/deferred w)
                           (fn [h]
                             (sp/send-world! w #(@ubox))
                             (reset! ubox (register h (fn [_ _] (swap! calls inc))))
                             :queued))]
        (is (= [:ok :queued] r))
        (is (wait-until #(zero? (queued w))))
        (is (empty? (items w tag)) "no edge installed")
        (is (zero? @calls))
        (sp/release-world! w)))))

(deftest a-release-flip-before-the-resolution-reaches-the-callback
  ;; the handle object is let go after the item's preliminary checks and
  ;; before it resolves the row (forced): the registration, queued by
  ;; another thread, delivers the release to its callback. At 59a94eaa the
  ;; resolution threw inside the isolated item and the callback never ran
  (doseq [[op register] [[:value-async sp/value-async] [:observe! sp/observe!]]]
    (testing (name op)
      (let [w (sp/world {:inline? false})
            h (sp/with-world w (spin 42))
            _ (sp/value h 5000 ::timeout)
            calls (atom [])
            orig @#'engine/handle-row
            flip (fn [w x]
                   (when (identical? x h) (aset (cell h) 3 @#'engine/released-slot))
                   (orig w x))]
        (with-redefs-fn {#'engine/handle-row flip}
          #(with-held-gate [w :turn]
             (deref (future (register h (fn [v err?] (swap! calls conj [(outcome v) err?])))) 5000 nil)
             (assert (wait-until (fn [] (= 1 (queued w)))))))
        (is (wait-until #(seq @calls)))
        (Thread/sleep 50)
        (is (= [[[:released nil] true]] @calls) "once, with the release")
        (sp/release-world! w)))))

(deftest a-release-during-alias-acquisition-reaches-the-callback
  ;; review r3: a pinned deferred whose last handle generation ended, a
  ;; fresh alias of it from a saved ref, `value-async` on the alias, and the
  ;; alias released while its item acquires it (A4, forced between the new
  ;; generation and its install). At f3ee5486 the acquisition threw outside
  ;; the item's release handling and the callback never ran
  (let [w (sp/world {:inline? false})
        d (sp/deferred w)
        _ (sp/pin! d)
        _ (wait-until #(zero? (queued w)))
        r (sp/world-ref d)
        _ (sp/release! d)
        ;; the generation's end ran: the alias's acquisition starts a new one
        _ (wait-until #(zero? (queued w)))
        a (sp/resolve-ref w r)
        calls (atom [])
        released-during (atom nil)
        orig @#'engine/start-gen!
        start (fn [& args]
                (let [c (apply orig args)]
                  (when (compare-and-set! released-during nil :releasing)
                    (reset! released-during (deref (future (sp/release! a) :released) 2000 :timeout)))
                  c))]
    (with-redefs-fn {#'engine/start-gen! start}
      #(do (sp/value-async a (fn [v err?] (swap! calls conj [(outcome v) err?])))
           (is (wait-until (fn [] (seq @calls))))))
    (is (= :released @released-during) "the fixture: released during the acquisition")
    (Thread/sleep 50)
    (is (= [[[:released nil] true]] @calls) "once, with the release")
    (sp/release-world! w)))

;; ---------------------------------------------------------------------------
;; 2. Withdrawn joins store nothing

(deftest a-withdrawn-join-stores-no-subscription
  (testing "on a refused task, the world held in cleanup: nothing under :refused"
    ;; at 59a94eaa it was stored and retained until completion
    (let [[p c ack] (cleanup-held)
          calls (atom 0)]
      (with-held-gate [c :turn]
        (future (sp/release-world! c))
        (assert (wait-until #(= 1 (queued c))))
        (let [h (deref (future (sp/with-world c (task 1))) 5000 nil)
              u (deref (future (sp/on-joined h (fn [] (swap! calls inc)))) 5000 nil)]
          (u)))
      (is (wait-until #(zero? (queued c))))
      (is (not (sp/complete? c)) "the cleanup run holds completion")
      (is (nil? (:refused (rw/g c rw/W-JOIN-SUBS))) "the withdrawn join was not stored")
      (ack)
      (is (wait-until #(sp/complete? c)))
      (Thread/sleep 50)
      (is (zero? @calls))
      (sp/release-world! p)))
  (testing "a live task: nothing under its id"
    (let [w (sp/world {:inline? false})
          d (sp/deferred w)
          t (sp/with-world w (task (sp/await d)))
          _ (is (wait-until #(zero? (queued w))))
          u (with-held-gate [w :turn]
              (let [u (deref (future (sp/on-joined t (fn [] nil))) 5000 nil)]
                (u)
                u))]
      (is (fn? u))
      (is (wait-until #(zero? (queued w))))
      (is (empty? (rw/g w rw/W-JOIN-SUBS)) "the withdrawn join was not stored")
      (sp/deliver! d 1)
      (sp/release-world! w))))

;; ---------------------------------------------------------------------------
;; 3. owned-task? and queued synchronous reads

(deftest owned-task-goes-through-synchronous-admission
  (testing "a pending task under the home gate: B7 (59a94eaa: false)"
    (let [w (sp/world {:inline? false :budget 1 :slice-ms 0})]
      (is (= b7 (in-callback w #(sp/with-world w (task 1)) sp/owned-task?)))
      (sp/release-world! w)))
  (testing "a refused task: released (59a94eaa: false)"
    (let [[p c ack] (cleanup-held)
          [h] (refused-in-cleanup c #(sp/with-world c (task 1)))]
      (is (= released (attempt #(sp/owned-task? h))))
      (ack)
      (sp/release-world! p)))
  ;; review r3: the handle's family and object are admitted first
  (testing "a body on an unrelated family's pending task: :lineage (f3ee5486: :unbound)"
    (let [w (sp/world {:inline? false})
          b (sp/world)]
      (with-held-gate [w :turn]
        (let [h (deref (future (sp/with-world w (task 1))) 5000 nil)
              t (sp/with-world b (task (attempt #(sp/owned-task? h))))]
          (assert (pending? h))
          (is (= [:threw [:invalid :lineage]] (sp/value t 5000 ::timeout)))))
      (sp/release-world! b)
      (sp/release-world! w)))
  (testing "a free caller on a let-go bound task: released (f3ee5486: false)"
    (let [w (sp/world)
          h (sp/with-world w (task 1))]
      (sp/value h 5000 ::timeout)
      (sp/release! h)
      (is (= released (attempt #(sp/owned-task? h))))
      (sp/release-world! w))))

(deftest queued-reads-resolve-the-refusal-in-their-items
  ;; [T21, creation, read], the world held in cleanup: the read's item finds
  ;; the creation refused. At 59a94eaa position-id and the watches reached
  ;; their kind checks on a nil row
  (doseq [[op mk f] [[:position-id #(sp/from-coll [1]) sp/position-id]
                     [:add-watch #(sp/signal 0) #(add-watch % ::k (fn [& _]))]]]
    (testing (name op)
      (let [[p c ack] (cleanup-held)
            [_ [fu]] (refused-in-cleanup c #(sp/with-world c (mk)) f)]
        (is (= released (deref fu 5000 :timeout)))
        (ack)
        (sp/release-world! p)))))

;; ---------------------------------------------------------------------------
;; 4. Admission before kind dispatch

(deftest unary-sequence-admits-before-its-kind
  (testing "a child body on its parent's pending kindless alias: :unbound (59a94eaa: :lineage)"
    (let [p (sp/world {:inline? false})
          c (sp/fork! p)
          out (promise)]
      (with-held-gate [p :turn]
        (let [a (deref (future (let [l (sp/with-world p (sp/from-coll [1]))]
                                 (sp/resolve-ref p (sp/world-ref l))))
                       5000 nil)]
          (assert (pending? a))
          (sp/with-world c (task (deliver out (attempt #(sp/sequence a)))))
          (is (= unbound (deref out 5000 :timeout)))))
      (sp/release-world! c)
      (sp/release-world! p)))
  (testing "a refused recorded link, its home still in cleanup: released, not itself"
    (let [[p c ack] (cleanup-held)
          [h] (refused-in-cleanup c #(sp/with-world c (sp/from-coll [1])))]
      (is (= released (attempt #(sp/sequence h))))
      (ack)
      (sp/release-world! p))))

(deftest release-of-a-refused-handle-after-its-home-completed
  ;; §4.0.4: release! flips the object without spending anything. At
  ;; 59a94eaa it threw before the flip
  (let [w (sp/world {:inline? false})
        h (with-held-gate [w :turn]
            (future (sp/release-world! w))
            (assert (wait-until #(= 1 (queued w))))
            (deref (future (sp/signal w 0)) 5000 nil))]
    (is (wait-until #(sp/complete? w)))
    (is (= :refused (creation-state h)))
    (is (= [:ok nil] (attempt #(sp/release! h))))
    (is (identical? @#'engine/released-slot (aget (cell h) 3)) "flipped")))

(deftest a-cleanup-body-invoking-a-refused-kindless-alias-takes-the-probe
  ;; the alias of a deferred whose creation T21 refused, invoked from the
  ;; finalizer T21 runs: a command, refused in its item with the creation's
  ;; :refused evidence. At 59a94eaa it threw ::released at the call
  (let [w (sp/world {:inline? false :verify? true})
        abox (atom nil)
        out (promise)
        started (promise)
        _ (sp/with-world w (task (try (deliver started true) (sp/sleep 60000)
                                      (finally (deliver out (attempt #(@abox 1)))))))
        _ (deref started 5000 nil)]
    (is (wait-until #(zero? (queued w))))
    (with-held-gate [w :turn]
      (future (sp/release-world! w))
      (assert (wait-until #(= 1 (queued w))))
      (let [d (deref (future (sp/deferred w)) 5000 nil)]
        (reset! abox (sp/resolve-ref w (sp/world-ref d)))
        (is (nil? (engine/handle-kind @abox)) "kindless")))
    (let [r (deref out 5000 :timeout)]
      (is (= :ok (first r)) (pr-str r))
      (is (false? (second r)) "refused in its item"))
    (is (some #(let [[_ _ reason _ _ [_ state]] (:item %)] (and (= :unbound reason) (= :refused state)))
              (items w :refused-local))
        "the :unbound refusal with the creation's :refused evidence")))

;; ---------------------------------------------------------------------------
;; 5. Constructors check their operands' kinds before creating anything

(defn- after-wait
  "(compose w alias) from a free thread while the creation of (mk w) is
   queued behind w's held gate, alias a kindless alias of it: [outcome
   ids-made]."
  [mk compose]
  (let [w (sp/world {:inline? false})
        [fu n] (with-held-gate [w :turn]
                 (let [a (deref (future (sp/resolve-ref w (sp/world-ref (mk w)))) 5000 nil)
                       n (next-id w)]
                   [(future (attempt #(sp/with-world w (compose w a)))) n]))
        r (deref fu 5000 [:timeout])]
    [r (- (next-id w) n)]))

(deftest constructors-check-kinds-after-the-wait
  (let [wait (fn [_ a] (engine/host-call! (engine/anchor-world a) (fn [] nil)))]
    (doseq [[op mk compose] [[:accumulate sp/mailbox (fn [_ a] (sp/accumulate a (fn [x _] x)))]
                             [:swap-await! sp/mailbox (fn [w a] (sp/swap-await! a (fn [v] (sp/with-world w (spin v)))))]
                             [:pub #(sp/signal % 0) (fn [_ a] (sp/pub a odd?))]
                             [:parallel sp/mailbox (fn [_ a] (sp/parallel a))]
                             [:race sp/stream (fn [_ a] (sp/race a))]
                             [:timeout #(sp/semaphore % 1) (fn [_ a] (sp/timeout a 100 :late))]
                             [:attempt #(sp/semaphore % 1) (fn [_ a] (sp/attempt a))]
                             [:absolve sp/stream (fn [_ a] (sp/absolve a))]]]
      (testing (name op)
        ;; at 59a94eaa each returned a computation, task or pub that failed later
        (let [[r d] (after-wait mk compose)
              [_ d0] (after-wait mk wait)]
          (is (= [:threw [:invalid op]] r))
          (is (= d0 d) "nothing made beyond the wait"))))))

;; ---------------------------------------------------------------------------
;; 6. pub: the router in its creation world

(deftest pub-makes-its-router-in-its-creation-world
  ;; a free caller's creation item queued in A, drained by a thread that has
  ;; B bound. At 59a94eaa the legacy zero-argument stream selected B
  (let [a (sp/world {:inline? false})
        b (sp/world)
        src (sp/with-world a (sp/from-coll [1]))
        _ (sp/value (sp/with-world a (sp/into [] src)) 5000 ::timeout)
        fu (sp/with-world b
             (with-held-gate [a :turn]
               (let [fu (future (attempt #(sp/with-world a (sp/pub src odd?))))]
                 (assert (wait-until #(= 1 (queued a))))
                 fu)))
        [tag p] (deref fu 5000 [:timeout])]
    (is (= :ok tag) (when-not (= :ok tag) (pr-str p)))
    (when (= :ok tag)
      (is (identical? a (aget ^objects (.-anchor ^org.replikativ.spindel.impl.engine.Router p) 0)) "the router is A's"))
    (sp/release-world! a)
    (sp/release-world! b)))

;; ---------------------------------------------------------------------------
;; 7. render!: observation admission before the mount

(deftest render-throws-an-inline-registration-refusal-to-its-caller
  ;; review r3: an inline world, a bound root, T21 queued, render! before
  ;; the drain. Its turn runs T21, then the registration, whose observe! is
  ;; refused: thrown to render!'s caller, still in the call (§5.0). At
  ;; f3ee5486 render! returned a stopped mount
  (let [w (sp/world)
        root (sp/with-world w (spin (el/div "x")))
        _ (sp/value root 5000 ::timeout)
        m (mock/make-mock)]
    (with-held-gate [w :strand]
      (future (sp/release-world! w))
      (assert (wait-until #(= 1 (queued w)))))
    (is (= released (attempt #(render/render! :container root (:discharge m) {:world w}))))
    (is (sp/released? w))
    (is (empty? (mock/dom (:discharge m) :container)))))

(deftest render-admits-its-target-for-an-observation-before-mounting
  (testing "a sealed world: sealed at the call, nothing mounted (59a94eaa: mounted, then stopped)"
    (let [w (sp/world)
          root (sp/with-world w (spin (el/div "x")))
          _ (sp/value root 5000 ::timeout)
          m (mock/make-mock)]
      (sp/seal! w)
      (is (= [:threw [:sealed nil]] (attempt #(render/render! :container root (:discharge m) {:world w}))))
      (is (empty? (mock/dom (:discharge m) :container)))
      (sp/release-world! w)))
  (testing "from its own cleanup slice after T21: released at the call"
    (let [w (sp/world)
          root (sp/with-world w (spin (el/div "x")))
          _ (sp/value root 5000 ::timeout)
          m (mock/make-mock)
          out (promise)
          started (promise)]
      (sp/with-world w (task (try (deliver started true) (sp/sleep 60000)
                                  (finally (deliver out (attempt #(render/render! :container root (:discharge m) {:world w})))))))
      (deref started 5000 nil)
      (sp/release-world! w)
      (is (= released (deref out 5000 :timeout)))
      (is (empty? (mock/dom (:discharge m) :container))))))
