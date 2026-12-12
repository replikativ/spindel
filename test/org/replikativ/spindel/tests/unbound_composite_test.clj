(ns org.replikativ.spindel.tests.unbound-composite-test
  "Spec §5.0, unbound handles beyond the single-operation table
   (unbound_handle_test): composites, refused creations, queued items whose
   operand was let go, and the r8 traces of the #464 design. A constructing
   composite on a pending operand is B7 under any gate and :unbound in a
   body, with nothing allocated, and waits from a free thread; `render!`
   registers, as `observe!` does, in its requested world."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [spin task await]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.diagnostics :as diag]))

(defn- outcome [^Throwable t]
  (let [d (ex-data t)]
    (if (:type d) [(keyword (name (:type d))) (:reason d)] [(.getSimpleName (class t)) (ex-message t)])))

(defn- attempt [f] (try [:ok (f)] (catch Throwable t [:threw (outcome t)])))

(def ^:private unbound [:threw [:invalid :unbound]])
(def ^:private b7 [:threw [:invalid :host-call]])
(def ^:private released [:threw [:released nil]])

(defn- pending? [h]
  (if (engine/router? h)
    (= :pending (first (#'engine/router-cell h)))
    (let [h (if (vector? h) (peek h) h)]
      (nil? (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0)))))
(defn- creation-state
  "The registry state of a pending creation (:refused once T21 refused it)."
  [h]
  (let [m (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 2)]
    (when (map? m) (some-> (:pending m) (aget 0)))))
(defn- next-id ^long [w] (.get ^java.util.concurrent.atomic.AtomicLong (rw/g w rw/W-NEXT)))
(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))
(defn- world [] (sp/world {:inline? false :budget 1 :slice-ms 0}))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))

(defn- in-gate
  "(f w h) in a callback under w's gate, h made by (mk w) from the host while
   the callback holds the gate: [pending? outcome allocated? enqueued?]."
  [mk f]
  (let [w (world) s (sp/signal w 0) hp (promise) out (promise)]
    (sp/value-async s (fn [_ _]
                        (let [h (deref hp 5000 nil) n (next-id w) q (queued w)
                              r (attempt #(f w h))]
                          (deliver out [(pending? h) r (not= n (next-id w)) (not= q (queued w))]))))
    (deliver hp (mk w))
    (deref out 10000 [:timeout :timeout :timeout :timeout])))

(defn- in-foreign-gate
  "(f w h) in a callback under another world's gate with w bound, h made by
   (mk w) while w's own gate is held: [pending? outcome allocated?]."
  [mk f]
  (let [w (world) b (sp/world) s (sp/signal b 0) out (promise)]
    (with-held-gate [w :turn]
      (let [h (deref (future (mk w)) 5000 nil)]
        (sp/value-async s (fn [_ _]
                            (let [n (next-id w)
                                  r (attempt #(sp/with-world w (f w h)))]
                              (deliver out [(pending? h) r (not= n (next-id w))]))))
        (deref out 10000 [:timeout :timeout :timeout])))))

(defn- in-body
  "(f w h) in a task of w, h made by (mk w) while its slice holds the gate:
   [pending? outcome allocated?]."
  [mk f]
  (let [w (world) hp (promise) started (promise)
        t (sp/with-world w (task (let [_ (deliver started true)
                                       h (deref hp 5000 nil)
                                       n (next-id w)
                                       r (attempt #(f w h))]
                                   [(pending? h) r (not= n (next-id w))])))]
    (deref started 5000 nil)
    (deliver hp (mk w))
    (sp/value t 10000 [:timeout :timeout :timeout])))

(defn- from-free
  "(f w h) from a free thread, h made by (mk w) and queued behind w's held
   gate: [w pending? waited? outcome], waited? when f had not returned
   before the gate was let go. With select? false no world is selected."
  ([mk f] (from-free mk f true))
  ([mk f select?]
   (let [w (world)
         [p fu waited?]
         (with-held-gate [w :turn]
           (let [h (deref (future (mk w)) 5000 nil)
                 fu (future (attempt #(if select? (sp/with-world w (f w h)) (f w h))))]
             [(pending? h) fu (= ::waiting (deref fu 200 ::waiting))]))]
     [w p waited? (deref fu 5000 [:timeout nil])])))

(defn- link [w] (sp/with-world w (sp/from-coll [1 2 3])))
(defn- spin42 [w] (sp/with-world w (spin 42)))
(defn- read-seq [w r] (sp/value (sp/with-world w (sp/into [] r)) 5000 ::timeout))
(defn- read [_ r] (sp/value r 5000 ::timeout))

;; [op make compose read expected]: the composite on its one pending
;; operand. At a650ae31 every one of them returned under the gate (the
;; ingress-first turn order happened to bind the operand first).
(def ^:private constructing
  [[:map link #(sp/map inc %2) read-seq [2 3 4]]
   [:filter link #(sp/filter odd? %2) read-seq [1 3]]
   [:map-2 link #(sp/map + %2 %2) read-seq [2 4 6]]
   [:concat link #(sp/concat nil [0] %2) read-seq [0 1 2 3]]
   [:merge link #(sp/merge %2) read-seq [1 2 3]]
   [:mapcat link #(sp/mapcat vector %2) read-seq [1 2 3]]
   [:take link #(sp/take 2 %2) read-seq [1 2]]
   [:sequence-xf link #(sp/sequence (sp/map inc) %2) read-seq [2 3 4]]
   [:reduce link #(sp/reduce + %2) read 6]
   [:into link #(sp/into [] %2) read [1 2 3]]
   [:transduce link #(sp/transduce (sp/map inc) + 0 %2) read 9]
   [:parallel spin42 #(sp/parallel %2) read [42]]
   [:race spin42 #(sp/race %2) read 42]
   [:timeout spin42 #(sp/timeout %2 5000 :late) read 42]
   [:attempt spin42 #(sp/attempt %2) #((read %1 %2)) 42]
   [:absolve #(sp/with-world % (spin (fn [] 7))) #(sp/absolve %2) read 7]
   [:accumulate #(sp/signal % 5) #(sp/accumulate %2 (fn [_ i] (iv/get-new i))) read 5]
   [:swap-await! #(sp/signal % 1) (fn [w h] (sp/swap-await! h (fn [v] (sp/with-world w (spin (inc v)))))) read 2]
   [:pub link #(sp/pub %2 odd?) (fn [_ p] (engine/router? p)) true]
   ;; a pending router (its source, nil, is the end)
   [:sub #(sp/with-world % (sp/pub nil odd?)) #(sp/sub %2 :t) (fn [_ d] (sp/handle? d)) true]])

(deftest constructing-composites-on-a-pending-operand
  (doseq [[op mk f rd expected] constructing]
    (testing (name op)
      (testing "under the home gate: B7, nothing allocated or enqueued"
        (let [[p r alloc? enq?] (in-gate mk f)]
          (is (true? p))
          (is (= b7 r))
          (is (false? alloc?))
          (is (false? enq?))))
      (testing "under a foreign gate with the home bound: B7, nothing allocated"
        (let [[p r alloc?] (in-foreign-gate mk f)]
          (is (true? p))
          (is (= b7 r))
          (is (false? alloc?))))
      (testing "in a body: :unbound, nothing allocated"
        (let [[p r alloc?] (in-body mk f)]
          (is (true? p))
          (is (= unbound r))
          (is (false? alloc?))))
      (testing "from a free thread: waits for the creation, then the result"
        (let [[w p waited? [tag v]] (from-free mk f)]
          (is (true? p))
          (is (true? waited?))
          (is (= :ok tag) (when-not (= :ok tag) (pr-str v)))
          (when (= :ok tag) (is (= expected (rd w v)))))))))

(deftest the-operand-list-is-checked-whole
  (testing "a pending third operand under the gate: B7 before nil or a collection before it is converted"
    (let [[_ r alloc?] (in-gate link #(sp/concat nil [0] %2))]
      (is (= b7 r))
      (is (false? alloc?) "no ended link and no position of [0] made")))
  (testing "a collection given as one source is data: its handles are elements, not operands"
    (let [[_ [tag]] (in-gate spin42 #(sp/map identity [%2]))]
      (is (= :ok tag)))))

(deftest a-pending-operand-from-another-world-is-lineage
  (testing "a creation world other than the operand's home: :lineage before B7"
    (let [b (sp/world)
          [_ r] (in-gate link (fn [_ h] (sp/with-world b (sp/map inc h))))]
      (is (= [:threw [:invalid :lineage]] r)))))

(deftest kinds-are-checked-after-binding
  ;; r8 trace: the alias of a pending signal is waited for, then refused by
  ;; its kind before any source is converted or tagged
  (let [run (fn [compose]
              (let [[w p waited? r] (from-free #(let [good (sp/with-world % (sp/from-coll [1]))]
                                                  [good (sp/resolve-ref % (sp/world-ref (sp/signal % 0)))])
                                               (fn [_ [good alias]] (compose good alias)))]
                [p waited? r (next-id w)]))
        [p waited? r n] (run sp/merge)
        ;; the wait alone: a no-op host item of the home behind the creation
        [_ _ _ n0] (run (fn [_ a] (engine/host-call! (engine/anchor-world a) (fn [] nil))))]
    (is (true? p))
    (is (true? waited?))
    (is (= [:threw [:invalid :sequence]] r))
    (is (= n0 n) "nothing made: the ids of the wait alone")))

(deftest unary-sequence-of-a-kindless-alias
  (let [alias-of (fn [w mk] (sp/resolve-ref w (sp/world-ref (mk w))))]
    (testing "free, no world selected: waits on the home, then the alias itself for a link"
      (let [[w p waited? [tag v]] (from-free #(alias-of % link) (fn [_ a] [a (sp/sequence a)]) false)]
        (is (true? p))
        (is (true? waited?))
        (is (= :ok tag))
        (is (identical? (first v) (second v)))
        (is (= [1 2 3] (read-seq w (second v))))))
    (testing "an alias of a signal: the kind refusal after the wait"
      (let [[_ p waited? r] (from-free #(alias-of % (fn [w] (sp/signal w 0))) (fn [_ a] (sp/sequence a)) false)]
        (is (true? p))
        (is (true? waited?))
        (is (= [:threw [:invalid :sequence]] r))))
    (testing "in a body: :unbound; under the gate: B7"
      (is (= unbound (second (in-body #(alias-of % link) (fn [_ a] (sp/sequence a))))))
      (is (= b7 (second (in-gate #(alias-of % link) (fn [_ a] (sp/sequence a)))))))
    (testing "a pending link itself: no wait, no check (the identity)"
      (let [[p r] (in-gate link (fn [_ h] (sp/sequence h)))]
        (is (true? p))
        (is (= :ok (first r)))))))

;; ---------------------------------------------------------------------------
;; Refused creations (T21 ran before the creating item)

(defn- refused
  "A handle made by (mk w) whose creating item was refused: T21 queued
   ahead of it. Returns [w h]."
  [mk]
  (let [w (sp/world {:inline? false})]
    (let [h (with-held-gate [w :turn]
              (future (sp/release-world! w))
              (assert (wait-until #(= 1 (queued w))))
              (deref (future (mk w)) 5000 nil))]
      (assert (wait-until #(= :refused (creation-state h))))
      [w h])))

(deftest operations-on-a-refused-creation
  (doseq [[op mk f] [[:position sp/stream sp/position]
                     [:permits #(sp/semaphore % 1) sp/permits]
                     [:value-async spin42 #(sp/value-async % (fn [_ _]))]
                     [:observe! spin42 #(sp/observe! % (fn [_ _]))]
                     [:pin! spin42 sp/pin!]
                     [:unpin! spin42 sp/unpin!]
                     [:cancel-task! #(sp/with-world % (task 1)) sp/cancel-task!]
                     [:map link #(sp/map inc %)]
                     [:parallel spin42 sp/parallel]]]
    (testing (name op)
      (let [[_ h] (refused mk)]
        (is (= released (attempt #(f h))))))))

(deftest a-join-queued-behind-a-refused-creation-is-called
  ;; [T21, task creation, join]: the join is delivered once the world
  ;; completes (C1c), and a later join on the refused task too (a pin: this
  ;; also held at a650ae31, where the world completed before the join ran)
  (let [w (sp/world {:inline? false}) p (promise)]
    (let [h (with-held-gate [w :turn]
              (future (sp/release-world! w))
              (assert (wait-until #(= 1 (queued w))))
              (let [h (deref (future (sp/with-world w (task 1))) 5000 nil)]
                (deref (future (sp/on-joined h (fn [] (deliver p :joined)))) 5000 nil)
                h))]
      (is (= :joined (deref p 5000 :never)))
      (is (= :refused (creation-state h)))
      (testing "a fresh join on the refused task: called, never thrown"
        (let [q (promise)]
          (sp/on-joined h (fn [] (deliver q :joined)))
          (is (= :joined (deref q 5000 :never))))))))

(deftest a-join-on-a-refused-task-waits-for-the-world-s-completion
  ;; Reviewer's trace: T21 while another run is still in cleanup, a task
  ;; creation refused, then on-joined. The join item runs in a released but
  ;; incomplete world and finds no row: it waits under W-JOIN-SUBS :refused
  ;; and is delivered at completion, exactly once.
  (let [p (sp/world)
        c (sp/fork! p {:owner p})
        res (sp/fork! c {:owner c})
        ack (atom nil)
        hold (engine/cleanup-operation c res (fn [ok _] (reset! ack ok) nil))
        _ (sp/with-world c (task (try :waiting (finally (sp/await-finalization hold)))))
        _ (is (wait-until #(some? @ack)) "the cleanup run is held")
        calls (atom 0)]
    (let [h (with-held-gate [c :turn]
              (future (sp/release-world! c))
              (assert (wait-until #(= 1 (queued c))))
              (let [h (deref (future (sp/with-world c (task 1))) 5000 nil)]
                (deref (future (sp/on-joined h (fn [] (swap! calls inc)))) 5000 nil)
                h))]
      (is (wait-until #(zero? (queued c))))
      (is (= :refused (creation-state h)))
      (is (not (sp/complete? c)) "the cleanup run holds completion")
      (is (= 1 (count (:refused (rw/g c rw/W-JOIN-SUBS)))) "the join waits under :refused")
      (is (zero? @calls))
      (@ack nil)
      (is (wait-until #(sp/complete? c)))
      (is (wait-until #(= 1 @calls)) "delivered at completion")
      (Thread/sleep 50)
      (is (= 1 @calls) "exactly once")
      (sp/release-world! p))))

;; ---------------------------------------------------------------------------
;; Queued items whose handle object was let go before they ran

(deftest a-queued-registration-whose-handle-was-let-go
  (doseq [[op register] [[:value-async sp/value-async] [:observe! sp/observe!]]]
    (testing (name op)
      ;; at a650ae31 the item threw inside the isolated item: the callback
      ;; was never called
      (let [w (world) s (sp/signal w 0) hp (promise) out (promise) calls (atom [])]
        (sp/value-async s (fn [_ _]
                            (let [h (deref hp 5000 nil)]
                              (register h (fn [v err?] (swap! calls conj [(outcome v) err?]) (deliver out true)))
                              (sp/release! h))))
        (deliver hp (spin42 w))
        (is (true? (deref out 5000 false)))
        (Thread/sleep 50)
        (is (= [[[:released nil] true]] @calls) "once, with the release")))))

(deftest a-queued-pin-or-cancel-whose-handle-was-let-go
  ;; at a650ae31 the pin item read the released handle's row and threw
  ;; inside the isolated item; the cancel item threw :cancel-task
  (testing "pin!: dropped"
    (let [w (world) s (sp/signal w 0) hp (promise) out (promise)]
      (sp/value-async s (fn [_ _]
                          (let [h (deref hp 5000 nil)]
                            (deliver out (attempt #(do (sp/pin! h) (sp/release! h) :queued))))))
      (deliver hp (spin42 w))
      (is (= [:ok :queued] (deref out 5000 :timeout)))
      (is (wait-until #(zero? (queued w))))
      (is (zero? (:pins (diag/census w))))))
  (testing "cancel-task!: nothing"
    (let [w (world) s (sp/signal w 0) hp (promise) out (promise) d (sp/deferred w)]
      (sp/value-async s (fn [_ _]
                          (let [h (deref hp 5000 nil)]
                            (deliver out (attempt #(do (sp/cancel-task! h) (sp/release! h) :queued))))))
      (let [t (sp/with-world w (task (await d)))
            alias (sp/resolve-ref w (sp/world-ref t))]
        (deliver hp alias)
        (is (= [:ok :queued] (deref out 5000 :timeout)))
        (sp/deliver! d 5)
        (is (= 5 (sp/value t 5000 ::timeout)) "the task was not cancelled")))))

(deftest a-kindless-alias-of-a-pending-mailbox-posts
  (let [w (world) out (promise) s (sp/signal w 0) hp (promise)]
    (sp/value-async s (fn [_ _] (let [a (deref hp 5000 nil)] (deliver out (attempt #(a 7))))))
    (let [mb (sp/mailbox w {:capacity 1})]
      (deliver hp (sp/resolve-ref w (sp/world-ref mb)))
      (is (= [:ok nil] (deref out 5000 :timeout)))
      (is (= 7 (sp/value (sp/with-world w (task (sp/take! mb))) 5000 ::timeout))))))

(deftest a-join-under-the-home-gate-is-appended
  ;; at a650ae31 the join entered the ingress inline, found no row and was
  ;; dropped
  (let [[_ r] (in-gate #(sp/with-world % (task 1))
                       (fn [_ h] (let [p (promise)] (sp/on-joined h #(deliver p :joined)) p)))]
    (is (= :ok (first r)))
    (is (= :joined (deref (second r) 5000 :never)))))

;; ---------------------------------------------------------------------------
;; render! (a registration composite)

(deftest render-on-a-pending-root-registers-as-today
  (let [m (mock/make-mock)
        [p r alloc?] (in-gate #(sp/with-world % (spin (el/div "hi")))
                              (fn [w h] (render/render! :container h (:discharge m) {:world w})))]
    (is (true? p))
    (is (= :ok (first r)) "no B7: the observation is appended")
    (is (wait-until #(re-find #"hi" (pr-str (mock/dom (:discharge m) :container)))))))

(deftest render-admits-its-requested-world-first
  ;; r8 trace: a parent root into a released child that inherited it
  (let [parent (sp/world)
        root (sp/with-world parent (spin (el/div "p")))
        _ (sp/value root 5000 ::timeout)
        child (sp/fork! parent)
        m (mock/make-mock)]
    (sp/release-world! child)
    (is (= released (attempt #(render/render! :container root (:discharge m) {:world child}))))
    (is (empty? (mock/dom (:discharge m) :container)))
    (sp/release-world! parent)))

(deftest render-from-a-parent-slice-registers-in-the-child
  ;; r8 trace: at a650ae31 the observation was registered in the parent
  ;; (world-of in a slice is the slice's world), so a child write never
  ;; reached the mount
  (let [parent (sp/world)
        s (sp/signal parent 1)
        root (sp/with-world parent (spin (el/div (str (iv/get-new (sp/track s))))))
        _ (sp/value root 5000 ::timeout)
        child (sp/fork! parent)
        m (mock/make-mock)
        t (sp/with-world parent (task (render/render! :container root (:discharge m) {:world child}) :mounted))]
    (is (= :mounted (sp/value t 5000 ::timeout)))
    (reset! (sp/in-world child s) 2)
    (is (wait-until #(re-find #"\"2\"" (pr-str (mock/dom (:discharge m) :container)))))
    (sp/release-world! child)
    (sp/release-world! parent)))

;; ---------------------------------------------------------------------------
;; pub/sub (10(b)): an ordinary creation and a constructing composite

(deftest pub-under-a-foreign-gate-is-an-ordinary-creation
  ;; §4.1: in B's callback with A bound, a Router of A, made by a nested
  ;; entry or queued (at 4c96f8d1 the legacy pub's synchronous control item
  ;; was B7)
  (let [w (sp/world) src (sp/with-world w (sp/from-coll [1]))
        b (sp/world) s (sp/signal b 0) out (promise)]
    (sp/value-async s (fn [_ _] (deliver out (attempt #(sp/with-world w (sp/pub src odd?))))))
    (let [[tag p] (deref out 5000 [:timeout])]
      (is (= :ok tag))
      (is (engine/router? p))
      (is (identical? w (aget ^objects (.-anchor ^org.replikativ.spindel.impl.engine.Router p) 0)) "a Router of A")
      (is (= [] (sp/value (sp/with-world w (sp/into [] (sp/value (sp/sub p true) 5000 ::timeout))) 5000 ::timeout))
          "served: the source ended"))
    (sp/release-world! w)
    (sp/release-world! b)))

(deftest a-fork-subscribes-through-its-own-copy
  ;; §2: a child holding a copy of R is the effective world of its sub,
  ;; served by its copy of the worker (at 4c96f8d1 :lineage, same-world)
  (let [parent (sp/world)
        bus (sp/with-world parent (sp/stream))
        p (sp/with-world parent (sp/pub (sp/position bus) odd?))
        child (sp/fork! parent)
        d (sp/with-world child (sp/sub p true))
        pos (sp/value d 5000 ::timeout)]
    (is (identical? child (engine/anchor-world d)) "the reply is the child's")
    (sp/with-world child (sp/append! (sp/in-world child bus) 1) (sp/close! (sp/in-world child bus)))
    (is (= [1] (sp/value (sp/with-world child (sp/into [] pos)) 5000 ::timeout)))
    (sp/release-world! child)
    (sp/release-world! parent)))

(deftest timeout-of-a-bound-input-on-a-world-that-is-not-inline
  (let [w (world) h (spin42 w)]
    (is (= 42 (sp/value h 5000 ::timeout)))
    (is (= 42 (sp/value (sp/with-world w (sp/timeout h 5000 :late)) 5000 ::timeout)))))
