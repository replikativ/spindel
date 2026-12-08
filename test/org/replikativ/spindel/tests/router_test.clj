(ns org.replikativ.spindel.tests.router-test
  "PR 10(b), §4.1-§4.3 and §5 of the router design, JVM pins: the close
   obligation under verify (supply per outermost item), release and fork
   paths, the lifetime of a `Router` and its allowance under the garbage
   collector, the run-bound worker of a computation, unborn discard, the
   reply's write contract and serve's key-method boundary. The
   cross-platform rows are in `router-cljc-test`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [task await spin]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.pubsub :as ps]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.testing.gate :refer [with-held-gate]]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)
(defn- vworld [] (sp/world {:verify? true :hook (verify/checking-hook *divergences*)}))
(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- v [h] (sp/value h 5000 ::timeout))
(defn- outcome
  "[:ok x] or [:threw type reason]."
  [f]
  (try [:ok (f)]
       (catch Throwable t [:threw (:type (ex-data t)) (:reason (ex-data t))])))
(defn- drain
  "The elements of position `pos` read in `w`: [:ok xs] or [:threw ...]."
  [w pos]
  (outcome #(v (sp/with-world w (as/into [] pos)))))
(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 200) false :else (do (Thread/sleep 10) (recur (inc n))))))
(defn- state [p] (first (#'engine/router-cell p)))
(defn- rid [p] (second (#'engine/router-cell p)))
(defn- routers [w] (rw/g w rw/W-ROUTERS))
(defn- supplies [w] (keep #(when (:supply %) [(first (:item %)) (:supply %)]) (verify/log w)))
(defn- gc! [] (dotimes [_ 4] (System/gc) (Thread/sleep 50)))
(defn- collected?
  "Whether `wr` is cleared within a bounded number of full collections, one
   per try (never a single `System/gc`)."
  [^java.lang.ref.WeakReference wr]
  (loop [n 0]
    (cond (nil? (.get wr)) true
          (>= n 40) false
          :else (do (System/gc) (Thread/sleep 25) (recur (inc n))))))
(defn- collection-ran?
  "Full collections ran: a fresh sentinel is cleared (bounded, as `collected?`)."
  []
  (collected? (java.lang.ref.WeakReference. (Object.))))

(defn- queued-behind
  "Holds `w`'s gate on another thread, runs `(f)` (whose items queue), then
   lets the gate go: what `f` returned."
  [w f]
  (let [latch (promise) held (promise)
        holder (future (with-held-gate [w] (deliver held true) @latch :ok))]
    @held
    (let [r (f)]
      (deliver latch true) @holder
      r)))

;; ---------------------------------------------------------------------------
;; The close obligation under verify

(deftest an-owner-cancelled-with-a-reply-pending-settles-it
  (checked
   (let [w (vworld)
         bus (sp/with-world w (sp/stream))
         holder (promise)
         t (sp/with-world w (task (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (await (sp/deferred)))))
         p (deref holder 5000 nil)
         d (queued-behind w #(do (sp/with-world w (ps/sub p :a))
                                 (sp/with-world w (sp/cancel-task! t))
                                 (sp/with-world w (ps/sub p :a))))]
     (is (= [:threw ::sp/cancelled ::sp/cancelled] (drain w (v d))) "a T alias failing ::cancelled")
     (is (= :published (state p)))
     (is (= 1 (count (supplies w))) "the obligation ran once")
     (sp/release-world! w))))

(deftest the-release-of-a-kept-owner-fails-the-tails-once
  ;; §5: T21's wind-down runs the obligation in phase :release: the tails
  ;; fail with the cancellation, a pending reply gets nothing; one supply
  ;; entry, on [:release-world]
  (checked
   (let [w (vworld)
         bus (sp/with-world w (sp/stream))
         p (sp/with-world w (ps/pub (sp/position bus) :t))
         pos (v (sp/with-world w (ps/sub p :a)))]
     (sp/append! bus {:t :a})
     (sp/release-world! w)
     (is (true? (sp/await-complete w 3000 ::timeout)))
     (let [s (supplies w)]
       (is (= [:release-world] (mapv first s)))
       (is (= :cancelled (:tag (val (first (second (first s))))))))
     (is (= [:threw ::sp/released nil] (drain w pos)) "the world is gone for readers"))))

(deftest retire-local-carries-the-supply-of-a-fork-local-router
  (checked
   (let [w (vworld)
         bus (sp/with-world w (sp/stream))
         holder (promise)
         _ (sp/with-world w (engine/task-with {:fork-local? true}
                                              (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (await (sp/deferred)))))
         p (deref holder 5000 nil)
         _ (v (sp/with-world w (ps/sub p :a)))
         child (sp/fork! w)]
     (sp/host-call! child (fn [] nil))
     (is (= [:retire-local] (mapv first (supplies child))) "T28's entry carries it")
     (is (= :cancelled (:tag (get (second (first (supplies child))) (rid p)))))
     (is (= :published (state p)) "the parent's router is untouched")
     (sp/release-world! child)
     (sp/release-world! w))))

(defn- unborn-instance-with-a-pending-reply
  "B3's trace: a savepoint taken while a fork-local task owns a running
   router with a pending reply; then an instance of it. [w p reply i]"
  [w]
  (let [pubs (atom [])
        bus (sp/with-world w (sp/stream))
        holder (promise)
        _ (sp/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        _ (sp/with-world w (engine/task-with {:fork-local? true}
                                             (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (await (sp/deferred)))))
        p (deref holder 5000 nil)
        d (queued-behind w #(let [d (sp/with-world w (ps/sub p :a))]
                              (sp/with-world w (task (sp/savepoint :s nil)))
                              d))]
    (is (wait-until #(seq @pubs)))
    [p d (sp/instantiate (first @pubs))]))

(deftest an-unborn-instance-runs-no-obligation
  ;; an unborn world executes no router obligation: T28 retires the worker
  ;; at the first gate entry and the obligation is owed; the discard (E4)
  ;; drops it: no settle, no alias, no supply
  (checked
   (let [w (vworld)
         [p _ i] (unborn-instance-with-a-pending-reply w)]
     (sp/release-world! i)
     (is (true? (sp/await-complete i 3000 ::timeout)))
     (is (= [[:retire-local] [:release-world]] (mapv :item (verify/log i))) "T28 first, then the discard")
     (is (empty? (supplies i)) "no obligation ran")
     (is (= :published (state p)))
     (sp/release-world! w))))

(deftest an-activated-instance-runs-the-owed-obligation-before-the-fire
  ;; the same trace, activated: the owed obligation runs in the activation
  ;; item, :cancelled in phase :live, before the pending savepoint fires;
  ;; its supply is on that item's entry
  (checked
   (let [w (vworld)
         [p _ i] (unborn-instance-with-a-pending-reply w)]
     (sp/host-call! i (fn [] nil))
     (is (= [:retire-local] (mapv (comp first :item) (verify/log i))) "T28 at the first gate entry")
     (is (empty? (supplies i)) "nothing before activation")
     (sp/activate! i 1)
     (is (wait-until #(seq (supplies i))))
     (let [[[tag s]] (supplies i)]
       (is (= :resource-fire tag) "the activation's own entry")
       (is (= :cancelled (:tag (get s (rid p)))))
       (is (= 1 (count (:aliases (get s (rid p))))) "the pending reply settled with an alias of T"))
     (sp/release-world! i)
     (sp/release-world! w))))

;; the reviewer's T14 trace: an ordinary task owns a running router with a
;; pending reply and parks; a separate task takes a savepoint; an instance of
;; it, and the owner's handle rebound into it
(defn- unborn-instance-with-a-parked-owner [w]
  (let [pubs (atom [])
        bus (sp/with-world w (sp/stream))
        holder (promise)
        _ (sp/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        t (sp/with-world w (task (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (await (sp/deferred)))))
        p (deref holder 5000 nil)]
    (queued-behind w #(do (sp/with-world w (ps/sub p :a))
                          (sp/with-world w (task (sp/savepoint :s nil)))))
    (is (wait-until #(seq @pubs)))
    (let [i (sp/instantiate (first @pubs))]
      [p i (sp/in-world i t)])))

(deftest a-host-cancel-in-an-unborn-instance-is-owed-to-its-activation
  ;; T14 reaches the worker, which is not fork-local: the obligation is owed
  ;; (W-OWED), and runs at the activation, its supply on the fire's entry
  (checked
   (let [w (vworld)
         [p i t] (unborn-instance-with-a-parked-owner w)]
     (sp/cancel-task! t)
     (is (wait-until #(= [:cancel] (mapv (comp first :item) (verify/log i)))))
     (is (= [(rid p)] (keys (rw/g i rw/W-OWED))) "owed")
     (is (empty? (supplies i)) "nothing ran")
     (sp/activate! i 1)
     (is (wait-until #(seq (supplies i))))
     (let [[[tag s]] (supplies i)]
       (is (= :resource-fire tag) "the activation's own entry")
       (is (= :cancelled (:tag (get s (rid p)))))
       (is (= 1 (count (:aliases (get s (rid p))))) "the pending reply settled with an alias of T"))
     (is (nil? (rw/g i rw/W-OWED)))
     (sp/release-world! i)
     (sp/release-world! w))))

(deftest a-host-cancel-in-an-unborn-instance-is-dropped-at-its-discard
  (checked
   (let [w (vworld)
         [p i t] (unborn-instance-with-a-parked-owner w)]
     (sp/cancel-task! t)
     (is (wait-until #(= [:cancel] (mapv (comp first :item) (verify/log i)))))
     (is (= [(rid p)] (keys (rw/g i rw/W-OWED))) "owed")
     (sp/release-world! i)
     (is (true? (sp/await-complete i 3000 ::timeout)))
     (is (= [:cancel :release-world] (mapv (comp first :item) (verify/log i))))
     (is (empty? (supplies i)) "dropped: no settle, no alias, no supply")
     (is (= :published (state p)))
     (sp/release-world! w))))

(deftest a-cancelled-savepoint-run-refuses-the-activation-and-keeps-its-owed-router
  ;; the router is created in the task that takes the savepoint; its handle
  ;; rebound into the unborn instance is cancelled before the activation
  ;; (T14: the obligation is owed, the savepoint no longer armed). The
  ;; activation is refused (:missing), the instance stays unborn with the
  ;; obligation owed; the discard drops it
  (checked
   (let [w (vworld)
         pubs (atom [])
         bus (sp/with-world w (sp/stream))
         holder (promise)
         _ (sp/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
         t (sp/with-world w (task (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (sp/savepoint :s nil))))
         p (deref holder 5000 nil)
         _ (is (wait-until #(seq @pubs)))
         i (sp/instantiate (first @pubs))]
     (sp/cancel-task! (sp/in-world i t))
     (is (wait-until #(some #{:cancel} (map (comp first :item) (verify/log i)))))
     (is (= [(rid p)] (keys (rw/g i rw/W-OWED))) "owed")
     (is (false? (sp/activate! i 1)) "refused: the pending savepoint is not armed")
     (is (true? (rw/g i rw/W-UNBORN)) "still unborn")
     (is (= [(rid p)] (keys (rw/g i rw/W-OWED))) "the obligation still owed")
     (is (empty? (supplies i)) "nothing ran")
     (sp/release-world! i)
     (is (true? (sp/await-complete i 3000 ::timeout)))
     (is (= :release-world (last (map (comp first :item) (verify/log i)))))
     (is (empty? (supplies i)) "dropped at the discard")
     (sp/release-world! w))))

(defn- pub-capturing
  "`pub` in `i` whose topic function captures a fresh 4 MB array, a reply
   subscribed there (pending: the unborn instance serves nothing), and weak
   references to the array, R's worker row and R's T row: [weak p d]
   (weak: {:capture :worker :t}). Nothing else is held from this frame."
  [i]
  (let [b (byte-array (* 4 1024 1024))
        p (sp/with-world i (ps/pub (sp/position (sp/with-world i (sp/stream))) (fn [_] (alength ^bytes b))))
        d (sp/with-world i (ps/sub p :a))
        x (get (routers i) (rid p))
        weak #(java.lang.ref.WeakReference. %)]
    [{:capture (weak b) :worker (weak (rw/g x rw/RT-WORKER)) :t (weak (#'engine/router-t i x))} p d]))

(deftest a-discarded-instance-reclaims-its-router-graph
  ;; E4, physical reclamation: `pub` in an unborn instance (its worker
  ;; queued, its run registered) and a `sub` there, then the discard. The
  ;; host still holds the instance, the reply and the Router across the
  ;; collections. Each reclaimed edge is checked on its own: the worker row
  ;; (the root scope's S-TASKS), R's T (the Router cell's pin, T's owner) and
  ;; what the worker's topic function captured (its body) are collected; the
  ;; reply reads as a deferred of a released world, and a `sub` on the Router
  ;; is refused
  (let [pubs (atom [])
        w (sp/world)
        _ (sp/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
        _ (sp/with-world w (task (sp/savepoint :s nil)))
        _ (is (wait-until #(seq @pubs)))
        i (sp/instantiate (first @pubs))
        [weak p d] (pub-capturing i)]
    (is (= :published (state p)))
    (is (every? #(some? (.get ^java.lang.ref.WeakReference %)) (vals weak)) "all reachable before the discard")
    (sp/release-world! i)
    (is (true? (sp/await-complete i 3000 ::timeout)))
    (is (collected? (:worker weak)) "the worker row is collected")
    (is (collected? (:t weak)) "R's T is collected")
    (is (collected? (:capture weak)) "the topic function's capture is collected")
    (is (some? i))
    (is (= ::sp/released (second (outcome #(v d)))) "the pending reply reads ::released")
    (is (= [:threw ::sp/released nil] (outcome #(ps/sub p :a))) "refused, the Router held")
    (sp/release-world! w)))

(defn- weak-router
  "`pub` in `i`, held only weakly by the caller: a weak reference to the
   `Router` and R's ID."
  [i]
  (let [p (sp/with-world i (ps/pub (sp/position (sp/with-world i (sp/stream))) :t))]
    [(java.lang.ref.WeakReference. p) (rid p)]))

(deftest a-t19-queued-behind-an-e4-discard-is-refused
  ;; verify: the discard queues behind a held gate, then the last `Router`
  ;; is collected and its T19 queues behind the discard; the drain commits
  ;; E4 and refuses the T19 inside its item (a host item of a released
  ;; world), as the model does
  (checked
   (let [w (vworld)
         pubs (atom [])
         _ (sp/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
         _ (sp/with-world w (task (sp/savepoint :s nil)))
         _ (is (wait-until #(seq @pubs)))
         i (sp/instantiate (first @pubs))
         [wr r] (weak-router i)
         t19 (fn [] (filter #(= [:handle-drop r] (:item %)) (verify/log i)))]
     (queued-behind i #(do (future (sp/release-world! i))
                           (Thread/sleep 100)
                           (is (collected? wr) "the last Router is collected")
                           (Thread/sleep 100)))
     (is (true? (sp/await-complete i 3000 ::timeout)))
     (is (wait-until #(seq (t19))))
     (let [items (mapv (comp first :item) (verify/log i))]
       (is (= [false] (mapv :accepted (t19))) "refused")
       (is (< (.indexOf ^java.util.List items :release-world) (.indexOf ^java.util.List items :handle-drop))
           "after the discard"))
     (sp/release-world! w))))

;; ---------------------------------------------------------------------------
;; Seal and release at the call and behind it

(deftest pub-and-sub-behind-a-seal
  (checked
   (let [w (vworld) bus (sp/with-world w (sp/stream)) src (sp/with-world w (sp/position bus))
         p1 (sp/with-world w (ps/pub src :t))
         [p2 d] (queued-behind w #(do (future (engine/seal! w))
                                      (Thread/sleep 100)
                                      [(sp/with-world w (ps/pub src :t)) (sp/with-world w (ps/sub p1 :a))]))]
     (is (= [:threw ::sp/sealed nil] (drain w (v d))) "a reply settled ::sealed")
     (is (= :published (state p2)))
     (is (= :failed (rw/g (get (routers w) (rid p2)) rw/RT-STATE)) "R created [:failed sealed]")
     (is (= [:threw ::sp/sealed nil] (outcome #(sp/with-world w (ps/sub p1 :a)))) "at the call")
     (is (= [:threw ::sp/sealed nil] (outcome #(sp/with-world w (ps/pub src :t)))) "at the call")
     (sp/release-world! w))))

(deftest pub-behind-t21-refuses-its-waiting-subs
  (let [w (sp/world) bus (sp/with-world w (sp/stream)) src (sp/with-world w (sp/position bus))
        subs (atom nil)
        p (queued-behind w #(do (future (sp/release-world! w))
                                (Thread/sleep 100)
                                (let [p (sp/with-world w (ps/pub src :t))]
                                  (reset! subs (vec (repeatedly 3 (fn [] (future (outcome (fn [] (sp/with-world w (ps/sub p :a)))))))))
                                  p)))]
    (is (= (repeat 3 [:threw ::sp/released nil]) (mapv #(deref % 5000 :timeout) @subs)))
    (is (= :refused (state p)))
    (is (= [:threw ::sp/released nil] (outcome #(sp/with-world w (ps/sub p :a)))))))

(deftest free-subs-on-a-pending-router-wait-in-item-order
  ;; JVM, non-inline: pub, then subs from several free threads; each waits
  ;; for the creation, and the control order is their item order
  (let [w (sp/world) bus (sp/with-world w (sp/stream)) src (sp/with-world w (sp/position bus))
        [p fs] (queued-behind w #(let [p (sp/with-world w (ps/pub src identity))]
                                   [p (mapv (fn [i] (future (sp/with-world w (ps/sub p i)))) (range 4))]))
        ds (mapv #(deref % 5000 :timeout) fs)
        poss (mapv v ds)]
    (doseq [i (range 4)] (sp/append! bus i))
    (sp/close! bus)
    (is (= (mapv (fn [i] [:ok [i]]) (range 4)) (mapv #(drain w %) poss)))
    (sp/release-world! w)))

(deftest pub-sub-and-release-before-any-slice
  ;; JVM, non-inline: the free sub waits for the Router, then the release
  ;; decides: ::released (at the call, or for the reply's readers)
  (let [w (sp/world) bus (sp/with-world w (sp/stream)) src (sp/with-world w (sp/position bus))
        r (queued-behind w #(let [p (sp/with-world w (ps/pub src :t))
                                  f (future (outcome (fn [] (sp/with-world w (ps/sub p :a)))))]
                              (Thread/sleep 50)
                              (future (sp/release-world! w))
                              (Thread/sleep 50)
                              f))
        [tag x :as res] (deref r 5000 :timeout)]
    (is (or (= [:threw ::sp/released nil] res)
            (and (= :ok tag) (= ::sp/released (first (rest (outcome (fn [] (v x)))))))))
    (is (true? (sp/await-complete w 3000 ::timeout)))))

;; ---------------------------------------------------------------------------
;; Forks

(deftest a-live-descendant-of-a-released-home-serves
  ;; D is a fork of H owned by the root, so H's release leaves it live
  (let [r (sp/world) h (sp/fork! r) bus (sp/with-world h (sp/stream))
        p (sp/with-world h (ps/pub (sp/position bus) :t))
        d (sp/fork! h {:owner r})]
    (sp/release-world! h)
    (let [pos (v (sp/with-world d (ps/sub p :a)))
          b (sp/in-world d bus)]
      (sp/with-world d (sp/append! b {:t :a :x 1}) (sp/close! b))
      (is (= [:ok [{:t :a :x 1}]] (drain d pos))))
    (sp/release-world! d)
    (sp/release-world! r)))

(deftest a-fork-with-a-pending-reply-serves-it-later
  (checked
   (let [w (vworld) bus (sp/with-world w (sp/stream))
         holder (promise)
         t (sp/with-world w (task (let [p (ps/pub (sp/position bus) :t)] (deliver holder p) (await (sp/deferred)))))
         p (deref holder 5000 nil)
         ;; the fork's item queues behind the sub's, before the worker serves
         [d cf] (queued-behind w #(let [d (sp/with-world w (ps/sub p :a))]
                                    [d (future (sp/fork! w))]))
         child (deref cf 5000 nil)]
     (sp/cancel-task! t)
     (is (= [:threw ::sp/cancelled ::sp/cancelled] (drain w (v d))) "the parent settles")
     (let [cd (sp/in-world child d)
           pos (v cd)
           b (sp/in-world child bus)]
       (sp/with-world child (sp/append! b {:t :a :x 2}) (sp/close! b))
       (is (= [:ok [{:t :a :x 2}]] (drain child pos)) "the child serves its copy"))
     (sp/release-world! child)
     (sp/release-world! w))))

;; ---------------------------------------------------------------------------
;; Lifetime: Routers, allowances, the collector

(deftest the-last-router-dropped-removes-r
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom (sp/with-world w (ps/pub (sp/position bus) :t)))]
    (v (sp/with-world w (ps/sub @box :a)))
    (sp/close! bus)
    (is (= 1 (count (routers w))))
    (reset! box nil)
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (empty? (routers w)))) "T19 removed R")
    (sp/release-world! w)))

(deftest a-held-router-after-t12-serves-late-subs
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom (sp/with-world w (ps/pub (sp/position bus) :t)))]
    (sp/close! bus)
    (is (wait-until #(= :ended (some-> (get (routers w) (rid @box)) (rw/g rw/RT-STATE)))))
    (gc!)
    (is (= [:ok []] (drain w (v (sp/with-world w (ps/sub @box :late))))) "served through W-ROUTERS")
    (reset! box nil)
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (empty? (routers w)))))
    (sp/release-world! w)))

(deftest a-terminal-payload-holding-its-router-does-not-pin-it
  ;; B5: topic-fn throws an exception carrying the Router; the caller drops
  ;; the Router and the replies: the index entry is unlinked
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom nil)
        _ (reset! box (sp/with-world w (ps/pub (sp/position bus) (fn [_] (throw (ex-info "carry" {:router @box}))))))
        r (rid @box)
        d (atom (sp/with-world w (ps/sub @box :a)))]
    (v @d)
    (sp/append! bus 1)
    (is (wait-until #(= :failed (some-> (get (routers w) r) (rw/g rw/RT-STATE)))))
    (reset! box nil)
    (reset! d nil)
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (not (contains? (routers w) r)))))
    (sp/release-world! w)))

(deftest t-outlives-r
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom (sp/with-world w (ps/pub (sp/position bus) :t)))
        _ (sp/close! bus (ex-info "e" {}))
        _ (is (wait-until #(= :failed (some-> (get (routers w) (rid @box)) (rw/g rw/RT-STATE)))))
        late (v (sp/with-world w (ps/sub @box :late)))]
    (reset! box nil)
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (empty? (routers w)))) "R is gone")
    (is (= "e" (try (v (sp/with-world w (as/into [] late))) (catch Exception e (ex-message e))))
        "the alias reads T's outcome")
    (sp/release-world! w)))

(deftest an-admitted-sub-keeps-its-router-until-it-decides
  ;; B1: a terminal Router as the sole reference; the free caller pauses
  ;; after it read the ID, the collector runs: T19 does not overtake the
  ;; admitted sub, which is served (a late T alias)
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom (sp/with-world w (ps/pub (sp/position bus) :t)))
        _ (sp/close! bus)
        _ (is (wait-until #(= :ended (some-> (get (routers w) (rid @box)) (rw/g rw/RT-STATE)))))
        real @#'engine/inherited-id?
        paused (atom false)]
    (with-redefs [engine/inherited-id? (fn [& args]
                                         (when (compare-and-set! paused false true)
                                           (reset! box nil)
                                           (gc!))
                                         (apply real args))]
      (let [d (sp/with-world w (ps/sub (let [p @box] p) :late))]
        (is (= [:ok []] (drain w (v d))))))
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (empty? (routers w)))))
    (sp/release-world! w)))

(deftest a-queued-sub-keeps-its-router-until-it-decides
  ;; B1 on the queued path: the gate is held, so the admitted sub's item
  ;; queues and holds the Router; the caller drops it and full collections
  ;; run: T19 does not overtake the queued sub, which is served (a late T
  ;; alias); decided, the Router goes
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        box (atom (sp/with-world w (ps/pub (sp/position bus) :t)))
        _ (sp/close! bus)
        _ (is (wait-until #(= :ended (some-> (get (routers w) (rid @box)) (rw/g rw/RT-STATE)))))
        r (rid @box)
        wr (java.lang.ref.WeakReference. @box)
        d (queued-behind w #(let [d (sp/with-world w (ps/sub @box :late))]
                              (reset! box nil)
                              (is (collection-ran?))
                              (is (some? (.get wr)) "the queued item holds the Router")
                              (is (contains? (routers w) r) "R is still indexed")
                              d))]
    (is (= [:ok []] (drain w (v d))))
    (is (collected? wr) "decided: nothing holds the Router")
    (is (wait-until #(do (gc!) (sp/host-call! w (fn [] nil)) (empty? (routers w)))))
    (sp/release-world! w)))

(deftest a-completed-world-is-not-retained-by-a-held-router
  (let [ww (atom nil)
        p (let [w (sp/world) bus (sp/with-world w (sp/stream))
                p (sp/with-world w (ps/pub (sp/position bus) :t))]
            (reset! ww (java.lang.ref.WeakReference. w))
            (sp/release-world! w)
            (sp/await-complete w 3000 ::timeout)
            p)]
    (is (wait-until #(do (gc!) (nil? (.get ^java.lang.ref.WeakReference @ww)))) "collectable")
    (is (= [:threw ::sp/released nil] (outcome #(ps/sub p :a))))))

(deftest a-thousand-routers-ended-and-dropped
  (checked
   (let [w (vworld)]
     (dotimes [_ 1000]
       (let [bus (sp/with-world w (sp/stream))
             p (sp/with-world w (ps/pub (sp/position bus) :t))]
         (v (sp/with-world w (ps/sub p :a)))
         (sp/close! bus)))
     ;; deterministic: full collections until every carrier is cleared (a
     ;; bounded number, as `collected?`), then their T19s applied in one
     ;; item instead of waiting for the collection actions to reach the world
     (is (loop [n 0]
           (cond (zero? (verify/uncollected-generations w)) true
                 (>= n 40) false
                 :else (do (System/gc) (Thread/sleep 25) (recur (inc n)))))
         "every handle's carrier is collected")
     (verify/apply-collected! w)
     (is (empty? (routers w)))
     (let [c (diag/census w)]
       (is (not (contains? (:rows-by-kind c) :router)))
       (is (not (contains? (:rows-by-kind c) :task)))
       (is (nil? (rw/g (rw/g w rw/W-ROOT) rw/S-OBLIG))))
     (sp/release-world! w))))

(deftest a-burst-of-subs-is-served-in-order
  (let [w (sp/world) bus (sp/with-world w (sp/stream))
        p (sp/with-world w (ps/pub (sp/position bus) :t))
        ds (queued-behind w #(vec (for [i (range 10000)] (sp/with-world w (ps/sub p i)))))
        t0 (System/nanoTime)]
    (is (every? some? (mapv v ds)))
    (is (< (/ (- (System/nanoTime) t0) 1e9) 30.0))
    (sp/release-world! w)))

;; ---------------------------------------------------------------------------
;; A computation's routers are bound to its run (B2)

(deftest a-rerun-cancels-the-old-worker
  (checked
   (let [w (vworld)
         bus (sp/with-world w (sp/stream))
         src (sp/with-world w (sp/position bus))
         sig (sp/with-world w (sp/signal 0))
         park (sp/with-world w (sp/deferred))
         seen (atom [])
         c (sp/with-world w (spin (let [_ (sp/track sig) p (ps/pub src :t)] (swap! seen conj p) (await park))))
         unobserve (sp/observe! c (fn [& _]))]
     (is (wait-until #(= 1 (count @seen))))
     (let [pos1 (v (sp/with-world w (ps/sub (first @seen) :a)))]
       (sp/write! sig 1)
       (is (wait-until #(= 2 (count @seen))))
       (let [pos2 (v (sp/with-world w (ps/sub (second @seen) :a)))]
         (sp/append! bus {:t :a})
         (sp/close! bus)
         (is (= [:threw ::sp/cancelled ::sp/cancelled] (drain w pos1)) "the old Router's subscribers see the cancelled end")
         (is (= [:ok [{:t :a}]] (drain w pos2)) "the new Router serves")))
     (unobserve)
     (sp/release-world! w))))

(deftest a-cut-in-the-retained-prefix-cancels-the-worker-too
  ;; the router is made before the re-entered dep: the new run resumes with
  ;; the old Router, whose worker the cut cancelled
  (checked
   (let [w (vworld)
         bus (sp/with-world w (sp/stream))
         src (sp/with-world w (sp/position bus))
         sig (sp/with-world w (sp/signal 0))
         park (sp/with-world w (sp/deferred))
         seen (atom [])
         c (sp/with-world w (spin (let [p (ps/pub src :t) _ (swap! seen conj p) n (sp/track sig)] (await park) [n p])))
         unobserve (sp/observe! c (fn [& _]))]
     (is (wait-until #(= 1 (count @seen))))
     (let [pos1 (v (sp/with-world w (ps/sub (first @seen) :a)))]
       (sp/write! sig 1)
       (is (= [:threw ::sp/cancelled ::sp/cancelled] (drain w pos1)))
       (is (= 1 (count @seen)) "the prefix is retained"))
     (unobserve)
     (sp/release-world! w))))

;; ---------------------------------------------------------------------------
;; The reply is a read capability (B4); serve's key methods (should-fix)

(deftest a-queued-replys-deliver-is-refused
  (checked
   (let [w (vworld) bus (sp/with-world w (sp/stream))
         p (sp/with-world w (ps/pub (sp/position bus) :t))
         [d queued] (queued-behind w #(let [d (sp/with-world w (ps/sub p :a))]
                                        [d (outcome (fn [] (sp/deliver! d 42)))]))]
     (is (= [:threw ::sp/invalid :reply] queued) "refused at the call, unbound")
     (let [pos (v d)]
       (is (sp/handle? pos) "the serve published the one value")
       (is (= [:threw ::sp/invalid :reply] (outcome #(sp/deliver! d 42))) "bound")
       (sp/append! bus {:t :a}) (sp/close! bus)
       (is (= [:ok [{:t :a}]] (drain w pos))))
     (sp/release-world! w))))

(def ^:private armed (atom false))
(def ^:private inner (atom nil))
(def ^:private target (atom nil))
(defn- reenter! []
  (when (compare-and-set! armed true false)
    (reset! inner (outcome #(ps/sub @target :other)))))
(deftype ^:private ReentrantKey []
  Object
  (hashCode [_] (reenter!) 1)
  (equals [_ o] (reenter!) (instance? ReentrantKey o)))

(deftest a-key-method-reentering-sub-fails-the-serve
  (checked
   (let [w (vworld) bus (sp/with-world w (sp/stream))
         p (sp/with-world w (ps/pub (sp/position bus) :t))]
     (reset! target p)
     ;; a hash-backed topic map
     (dotimes [i 9] (v (sp/with-world w (ps/sub p i))))
     (reset! armed true)
     (let [d (sp/with-world w (ps/sub p (ReentrantKey.)))]
       (is (= [:threw ::sp/invalid :reentrant-sub] (drain w (v d))) "the worker fails :reentrant-sub")
       (is (= :ok (first @inner)) "the reentrant sub was admitted")
       (is (= [:threw ::sp/invalid :reentrant-sub] (drain w (v (second @inner)))) "and settled, not stranded")
       (is (= :failed (rw/g (get (routers w) (rid p)) rw/RT-STATE))))
     (sp/release-world! w))))

(deftest a-body-sub-in-a-finally-clause-is-refused
  ;; B8, as `pub`: a helper running in a lexical finally clause
  (let [w (sp/world) p (sp/with-world w (ps/pub nil :t))
        out (promise)]
    (v (sp/with-world w (task (try nil (finally (deliver out (outcome #(ps/sub p :a))))))))
    (is (= [:threw ::sp/invalid :finalizer] (deref out 5000 :timeout)))
    (sp/release-world! w)))
