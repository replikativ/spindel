(ns org.replikativ.spindel.tests.engine-followups-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as v :refer [task task-with]]
            #?(:clj [org.replikativ.spindel.impl.lifetime :as lt])
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.tests.lexical-cleanup-test :refer [with-turns]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- handles [w id]
  (let [r (hs/mget (rw/g w rw/W-REG) id)]
    (some->> r (#'engine/peek-row w) (#(rw/gl % rw/HANDLES)))))

(defn- result [h]
  (let [out (atom nil)]
    (v/value-async h #(reset! out [%1 %2]))
    out))

(def ^:dynamic *chain-index* nil)

(deftest first-demand-through-a-deep-chain
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0})]
        (try
          (v/with-world w
            (let [root (reduce (fn [prev i]
                                 (v/spin
                                  (binding [*chain-index* i]
                                    (let [n (v/await prev)]
                                      (if (= *chain-index* i) (inc n) :binding-lost)))))
                               (v/spin 0) (range 512))
                  observed (result root)]
              (flush!)
              (is (= [512 false] @observed))
              (is (nil? *chain-index*))))
          (finally (v/release-world! w) (flush! w)))))))

(deftest deep-await-any-demands-members-in-order
  (with-turns
    (fn [flush!]
      (doseq [blocked? [false true]]
        (let [w (v/world {:slice-ms 0})]
          (try
            (v/with-world w
              (let [gate (v/deferred)
                    chain (fn [leaf n]
                            (reduce (fn [p _] (v/spin (v/await p))) leaf (range n)))
                    left (chain (v/spin (if blocked? (v/await gate) :left)) 40)
                    right (v/spin :right)
                    root (chain (v/spin (v/await-any [left right])) 15)
                    observed (result root)]
                (flush!)
                (is (= [(if blocked? :right :left) false] @observed))))
            (finally (v/release-world! w) (flush! w))))))))

(defn- failure [f]
  (try (f) nil
       (catch #?(:clj Throwable :cljs :default) e (ex-data e))))

(deftest releasing-an-admitted-await-all-member-preserves-delivery
  (with-turns
    (fn [flush!]
      (doseq [[owner fork? depth] [[:task false 0] [:spin false 0] [:spin false 24] [:spin true 24]]]
        (let [parent (v/world {:verify? true :slice-ms 0})]
          (try
            (v/with-world parent
              (let [source (v/signal 1)
                    right (v/spin (v/await source))
                    w (if fork? (v/fork! parent) parent)
                    alias (if fork? (v/in-world w right) right)]
                (v/with-world w
                  (when fork? (v/write! (v/in-world w source) 2))
                  (let [gate (v/deferred)
                        final (v/deferred)
                        _ (v/deliver! final :final)
                        left (v/spin (v/release! alias) (v/release! final) :left)
                        group (if (= :task owner)
                                (v/task (v/await-all [left alias alias final gate]))
                                (v/spin (v/await-all [left alias alias final gate])))
                        root (reduce (fn [child _] (v/spin (v/await child))) group (range depth))
                        observed (result root)
                        expected (if fork? 2 1)]
                    (flush!)
                    (is (nil? @observed) "the outstanding gate still holds the activation")
                    (is (= ::v/released (:type (failure #(result alias)))) "a new read is refused")
                    (v/deliver! gate :open)
                    (flush!)
                    (is (= [[:left expected expected :final :open] false] @observed))))
                (when fork?
                  (let [original (result right)]
                    (flush!)
                    (is (= [1 false] @original))))))
            (finally (v/release-world! parent) (flush! parent))))))))

(defn- published [w]
  (let [pub (atom nil)
        _ (v/install-handlers! w {:p #(reset! pub %)})
        target (v/with-world w (task (v/savepoint :p nil)))]
    [pub target]))

(defn check-release-is-handle-local [run]
  ;; fork = snapshot: `release!` of the creator's handle ends its generation
  ;; in the creating world (also from a body in a fork, through the
  ;; creating world's ingress); forks before and after keep the row they
  ;; inherited, and their aliases work on
  (doseq [drop-in [:home :fork]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:verify? true :slice-ms 0})
              h (v/deferred w)
              _ (flush!)
              id (#'engine/handle-row-id h)
              source (if (= drop-in :home) w (v/fork! w))
              before (v/fork! source)
              alias (v/in-world before h)
              drop-it #(v/release! h)]
          (try
            (is (= 1 (handles w id)))
            (if (= drop-in :home) (drop-it) (run source drop-it))
            (flush!)
            (is (nil? (handles w id)) "the creating world removed its row")
            (is (= 1 (handles before id)) "an earlier fork keeps its row")
            (v/deliver! alias :kept)
            (flush!)
            (is (= [:kept false] @(result alias)))
            (is (true? (= ::v/released (:type (failure #(v/value-async h (fn [_ _])))))))
            (finally (v/release-world! w) (flush! w) (hs/fence! [h alias]))))))))

(deftest release-is-handle-local
  (check-release-is-handle-local (fn [w f] (v/with-world w (task (f))))))

(deftest ref-aliases-share-the-generation
  ;; A2: a ref's alias joins the live generation; it ends when every
  ;; joined alias was released, or when the shared carrier is collected;
  ;; a late collection action does nothing
  (doseq [end [:release :collect]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:verify? true :slice-ms 0})
              cleaners (atom [])
              register (fn [_ f] (swap! cleaners conj f))
              h (with-redefs [hs/on-collect! register] (let [h (v/deferred w)] (flush!) h))
              id (#'engine/handle-row-id h)
              alias (v/resolve-ref w (v/world-ref h))
              drops #(filter (fn [entry] (= [:handle-drop id] (:item entry))) (rw/g w rw/W-LOG))]
          (try
            (is (= 1 (count @cleaners)) "one carrier action")
            (is (= 1 (handles w id)))
            (v/release! h)
            (flush!)
            (is (= 1 (handles w id)) "the joined alias keeps the generation")
            (case end :release (v/release! alias) :collect (verify/run-collection-action! (first @cleaners)))
            (flush!)
            (is (nil? (handles w id)) (name end))
            (verify/run-collection-action! (first @cleaners))
            (flush!)
            (is (= [true] (mapv :accepted (drops))) (name end))
            (finally (v/release-world! w) (flush! w) (hs/fence! [h alias]))))))))

(deftest a-pending-ref-resolves-in-a-fixed-order
  ;; S5 and T21: refs to signals queued behind their world's turn. The
  ;; order is family, lineage (a pending ref's creator), liveness, then the
  ;; creation's refusal: a released child refuses its queued creation in
  ;; its item, which fails in the child as the creation did, while the
  ;; parent and a completed sibling are not the creating world (:lineage)
  (with-turns
    (fn [flush!]
      (let [p (v/world {:inline? false})
            kids (atom [])]
        (engine/host! p #(reset! kids [(v/fork! p) (v/fork! p)]))
        (flush!)
        (let [[c live] @kids
              _ (v/release-world! c)
              h (v/with-world c (v/signal 0))
              r (v/world-ref h)
              failure #(let [d (ex-data (try (%) nil (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e e)))]
                         (or (:reason d) (:type d)))]
          (flush!)
          ;; queued in the live sibling, not flushed: the ref stays pending
          (let [from-live (v/world-ref (v/with-world live (v/signal 0)))]
            (doseq [[what f expected] [["the parent" #(v/resolve-ref p r) :lineage]
                                       ["the released creating world" #(v/resolve-ref c r) ::v/released]
                                       ["a ref of the refused creation" #(v/world-ref h) ::v/released]
                                       ["a live sibling's pending ref in the completed one"
                                        #(v/resolve-ref c from-live) :lineage]]]
              (is (= expected (failure f)) what)))
          (v/release-world! p)
          (flush!))))))

#?(:clj
   (defn check-pending-release [run]
     (doseq [[kind create] [[:source v/deferred]
                            [:comp (fn [w] (v/with-world w (v/spin :value)))]
                            [:task (fn [w] (v/with-world w (task :value)))]
                            [:link (fn [w] (v/with-world w (engine/new-aseq (fn [_] nil) nil)))]]]
       (let [w (v/world {:verify? true :slice-ms 0})
             wrapper (promise)
             issue (fn []
                     (let [worker (Thread. ^Runnable #(deliver wrapper (create w)))]
                       (.setDaemon worker true)
                       (.start worker))
                     (let [h (deref wrapper 3000 ::timeout)]
                       (when (= ::timeout h) (throw (ex-info "creation submission timed out" {:kind kind})))
                       (is (nil? (engine/row-of h)) (name kind))
                       (v/release! h)
                       (v/release! h)
                       :released))]
         (try
           (is (= :released (v/value (run w issue) 3000 ::timeout)) (name kind))
           (let [h (deref wrapper 3000 ::timeout)
                 ;; the released handle's removed row is refused to row-of
                 id (#'engine/handle-row-id h)]
             (is (nil? (v/host-call! w #(handles w id))) (name kind)))
           (finally (v/release-world! w)))))))

#?(:clj
   (deftest pending-release
     (check-pending-release (fn [w f] (v/with-world w (task (f)))))))

(defn check-publication-routing [run]
  (doseq [op [:resume :abandon :dispose :consume :instantiate]
          relation [:inherited :post-cut :unrelated]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:slice-ms 0})
              caller (case relation :post-cut (v/fork! w) :unrelated (v/world {:slice-ms 0}) nil)
              [pub target] (published w)
              _ (flush! pub some?)
              caller (or caller (v/fork! w))
              answer (result target)
              p @pub
              basis (engine/publication-basis p)
              instance (atom nil)
              call #(failure (case op
                               :resume (fn [] (v/resume! p :wrong))
                               :abandon (fn [] (v/abandon! p))
                               :dispose (fn [] (v/dispose! p))
                               :consume (fn [] (v/consume! p 1))
                               :instantiate (fn [] (reset! instance (v/instantiate p)))))]
          (try
            (let [out (result (run caller call))]
              (flush! out some?)
              (is (= [(cond
                        (not= relation :inherited) {:type ::v/invalid :reason :lineage}
                        (= op :instantiate) nil
                        :else {:type ::v/forked}) false] (update @out 0 #(when % (select-keys % [:type :reason])))) [op relation]))
            (when (and (= :instantiate op) (= :inherited relation))
              (is (identical? caller (some-> @instance (rw/g rw/W-PUB-WORLD)))))
            (is (identical? basis (engine/publication-basis p)) [op relation])
            (is (= :pending (engine/publication-phase p)) [op relation])
            (v/resume! p :host)
            (flush! answer some?)
            (is (= [:host false] @answer) [op relation])
            (finally
              (when @instance (v/release-world! @instance))
              (v/release-world! caller)
              (v/release-world! w)
              (flush! w))))))))

(deftest publication-routing
  (check-publication-routing (fn [w f] (v/with-world w (task (f))))))

(deftest closing-a-descendant-waits-for-its-slice-owned-instance
  (with-turns
    (fn [flush!]
      (let [root (v/world {:slice-ms 0})
            origin (v/fork! root)
            [pub _] (published origin)
            _ (flush! pub some?)
            fork (v/fork! origin {:owner root})
            p @pub
            answer (v/with-world fork (result (task (v/instantiate p))))]
        (flush! answer some?)
        (let [[inst error?] @answer]
          (is (false? error?))
          (v/activate! inst :start)
          (flush!)
          (let [target (v/fork! inst)
                ack (atom nil)
                op (engine/cleanup-operation inst target (fn [ok _] (reset! ack ok) nil))
                cleanup (v/with-world inst (task (try :body (finally (v/await-finalization op)))))
                origin-closed (atom nil)
                fork-closed (atom nil)]
            (try
              (flush! ack some?)
              (v/dispose! p)
              (v/observe-close! (v/close-world! root origin) #(reset! origin-closed %))
              (v/observe-close! (v/close-world! root fork) #(reset! fork-closed %))
              (flush!)
              (is (= [] @origin-closed))
              (is (nil? @fork-closed))
              (is (false? (v/complete? inst)))
              (finally
                (when-let [done @ack] (done :done))
                (v/release-world! root)
                (flush! root)
                (hs/fence! cleanup)))
            (is (= [] @fork-closed))
            (is (v/complete? inst))))))))

#?(:clj
   (defn- publication-without-an-origin [root ^java.lang.ref.ReferenceQueue queue flush!]
     (let [origin (v/fork! root)
           pub (atom nil)]
       (v/install-handlers! origin {:p #(reset! pub %)})
       ;; A dynamic *world* binding would itself be saved in the basis's frame.
       (with-redefs [engine/*world* origin] (task (v/savepoint :p nil)))
       (flush! pub some?)
       (let [fork (v/fork! origin {:owner root})
             p @pub]
         (v/resume! p :origin)
         (v/release-world! origin)
         (flush! origin)
         [p fork (java.lang.ref.WeakReference. origin queue)]))))

#?(:clj
   (deftest a-descendant-slice-can-instantiate-after-origin-collection
     (with-turns
       (fn [flush!]
         ;; Verify mode lets the frozen basis keep rows without rooting their handles.
         (let [root (v/world {:verify? true :slice-ms 0})
               queue (java.lang.ref.ReferenceQueue.)
               [p fork origin-ref] (publication-without-an-origin root queue flush!)]
           (try
             (is (identical? origin-ref
                             (some (fn [_] (System/gc) (.remove queue 50)) (range 100))))
             (is (nil? (:world p)))
             (is (= :owner (:reason (failure #(v/instantiate p)))))
             (let [answer (v/with-world fork (result (task (v/instantiate p))))]
               (flush! answer some?)
               (let [[inst error?] @answer]
                 (is (false? error?) (when error? (str inst)))
                 (when-not error?
                   (is (identical? fork (rw/g inst rw/W-PUB-WORLD)))
                   (v/activate! inst :instance)
                   (flush!)
                   (is (false? (rw/g inst rw/W-UNBORN))))))
             (finally
               (v/dispose! p)
               (v/release-world! root)
               (flush! root))))))))

(defn check-consume-initializers [run]
  (doseq [op [:cancel :dispose :close :offer :submit :on-receipt] stage [:factory :initializer]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:slice-ms 0})
              [pub target] (published w)
              _ (flush! pub some?)
              p @pub basis (engine/publication-basis p)
              answer (result target)
              m (v/mailbox w {:capacity 1})
              receipt (when (= :on-receipt op) (v/submit! (v/mailbox w) :test))
              callback (atom nil)
              reenter (case op :cancel #(v/cancel-task! target)
                            :dispose #(v/dispose! p)
                            :offer #(v/offer! m :escaped)
                            :submit #(v/submit! m :escaped)
                            :on-receipt #(v/on-receipt receipt (fn [status _] (reset! callback status)))
                            :close #(v/release-world! w))
              init-of (if (= stage :factory) (fn [_] (reenter) identity)
                          (fn [_] (fn [initial] (reenter) initial)))]
          (try
            (let [out (result (run w #(failure (fn [] (v/consume! p 1 {:init-of init-of})))))]
              (flush! out some?)
              (is (= :init-state (-> @out first :reason)) [op stage]))
            (is (= :pending (engine/publication-phase p)) [op stage])
            (is (identical? basis (engine/publication-basis p)) [op stage])
            (v/resume! p :resumed)
            (flush! answer some?)
            (is (= [:resumed false] @answer) [op stage])
            (is (nil? @callback) [op stage])
            (is (= :accepted (v/offer! m :after)) [op stage])
            (finally (v/release-world! w) (flush! w))))))))

(deftest consume-initializers-cannot-enter-the-engine
  (check-consume-initializers (fn [w f] (v/with-world w (task (f)))))
  (check-consume-initializers (fn [w f] (let [value (f)] (v/with-world w (task value))))))

(deftest throwing-instance-initializers-clear-the-guard
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0})
            [pub target] (published w)
            _ (flush! pub some?)
            p @pub
            answer (result target)
            reenter (fn [_] (v/host-call! w (constantly :unreachable)))]
        (try
          (is (= :init-state (:reason (failure #(v/instantiate p {:init-state reenter})))))
          (is (= :pending (engine/publication-phase p)))
          (let [inst (v/instantiate p {:init-state identity})]
            (v/release-world! inst)
            (flush! inst))
          (v/resume! p :resumed)
          (flush! answer some?)
          (is (= [:resumed false] @answer))
          (finally
            (v/release-world! w)
            (flush! w)))))))

(deftest spawn-refuses-before-preserving-the-owner
  (let [w (v/world {:slice-ms 0})
        out (atom nil)
        try-spawn (fn []
                    (let [owner (rw/g (#'engine/processing-run*) rw/R-OF)
                          stamp (rw/stamp owner)
                          bad (failure #(engine/start-task-at! nil (object-array 0) nil {:unknown true}))]
                      (reset! out [(:op bad) (identical? stamp (rw/stamp owner))])))]
    (with-turns
      (fn [flush!]
        (v/with-world w
          (task (let [[side _] (v/fork)]
                  (when (= side :parent) (try-spawn)))))
        (flush! out some?)
        (is (= [:task-with true] @out))
        (v/release-world! w)
        (flush! w)))))

(deftest consume-refusal-preserves-the-run-stamp
  (doseq [local? [false true]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:slice-ms 0})
              pub (atom nil)
              run (atom nil)
              capture #(reset! run (#'engine/processing-run*))
              target (v/with-world w
                       (v/install-handlers! w {:p #(reset! pub %)})
                       (task-with {:fork-local? local?} (capture) (v/savepoint :p nil)))]
          (flush! pub some?)
          (let [p @pub]
            (when-not local?
              ;; Give the parked run an independent outstanding descriptor.
              (v/host-call! w #(let [r (engine/resolve-row w @run)]
                                 (#'engine/new-resource! w (#'engine/alloc-id! w) r :external 0)))
              ;; Creating another frozen anchor advances the epoch without
              ;; running or discarding the extra resource.
              (published w))
            (let [stamp (rw/stamp @run)]
              (is (= (if local? :fork-local :consume)
                     (:reason (failure #(v/consume! p 1)))))
              (is (identical? stamp (rw/stamp @run)))
              (is (= :pending (engine/publication-phase p))))
            (v/dispose! p))
          (v/release-world! w)
          (flush! w)
          (hs/fence! target))))))

#?(:clj
   (deftest child-debt-does-not-use-the-process-wide-monitor
     (with-turns
       (fn [flush!]
         (doseq [path [:fork :fork-effect :other-owner :instantiate :consume :collect :transfer :rollback]]
           (let [w (v/world {:slice-ms 0})
                 owner (v/fork! w)
                 [p _] (published w)
                 _ (flush! p some?)
                 deltas (atom [])
                 kids-add hs/kids-add!
                 ;; Jolt has no Thread/holdsLock. Track entry through the
                 ;; monitor's sole access point, preserving nested calls.
                 #?@(:jolt [locked lt/locked
                            held (ThreadLocal.)]
                     :clj [monitor (var-get #'lt/monitor)])]
             (with-redefs [#?@(:jolt [lt/locked (fn [f]
                                                  (locked (fn []
                                                            (let [before (.get held)]
                                                              (.set held true)
                                                              (try (f) (finally (.set held before)))))))])
                           hs/kids-add! (fn [counter delta]
                                          (let [debt (kids-add counter delta)]
                                            (when (identical? counter (rw/g owner rw/W-KIDS))
                                              (swap! deltas conj [delta #?(:jolt (true? (.get held))
                                                                           :clj (Thread/holdsLock monitor))]))
                                            debt))]
               (case path
                 :collect
                 (let [collect (atom nil)
                       register hs/on-collect!
                       child (with-redefs [hs/on-collect! (fn [x f]
                                                            (if (v/world? x) (reset! collect f) (register x f)))]
                               (v/fork! owner))]
                   (is (some? @collect))
                   (verify/run-collection-action! @collect)
                   (verify/run-collection-action! @collect)
                   (hs/fence! child))

                 :rollback
                 (let [child (v/fork! w)
                       move hs/kid-move!]
                   (with-redefs [hs/kid-move! (fn [cell old token]
                                                (if (identical? cell (rw/g child rw/W-KID-TOKEN))
                                                  false (move cell old token)))]
                     (is (false? (v/transfer! child owner))))
                   (v/release-world! child)
                   (flush! child))

                 (let [pending (v/deferred owner)
                       spawned (atom nil)
                       child (case path
                               :fork (v/fork! owner)
                               :fork-effect (do
                                              (v/with-world owner
                                                (task (let [[side child] (v/fork)]
                                                        (when (= :parent side) (reset! spawned child))
                                                        (v/await pending))))
                                              (flush! spawned some?)
                                              @spawned)
                               :other-owner (v/fork! w {:owner owner})
                               :instantiate (doto (v/instantiate @p {:owner owner}) (v/activate! :instance))
                               :consume (doto (first (v/consume! @p 1 {:owner owner})) (v/activate! :instance))
                               :transfer (let [c (v/fork! owner)]
                                           (is (v/transfer! c w))
                                           c))]
                   (v/release-world! child)
                   (flush! child)))
               (is (= [[1 false] [-1 false]] @deltas) (name path))
               (is (zero? (hs/kids-count (rw/g owner rw/W-KIDS)))))
             (v/dispose! @p)
             (v/release-world! w)
             (flush! w)))))))

(deftest refused-instance-reservation-keeps-designated-close-authority
  (with-turns
    (fn [flush!]
      (let [root (v/world {:slice-ms 0})
            owner (v/fork! root)
            [pub target] (published root)
            _ (flush! pub some?)
            inst (v/instantiate @pub {:owner owner})
            done (atom nil)]
        (v/release-world! owner)
        (flush! owner)
        (v/activate! inst :cannot-activate)
        (flush! inst)
        (is (nil? (rw/g owner rw/W-KIDS)))
        (is (true? (rw/g inst rw/W-UNBORN)))
        (is (= :close-world (:reason (failure #(v/close-world! root inst)))))
        (v/observe-close! (v/close-world! owner inst) #(reset! done %))
        (flush! done some?)
        (is (= [] @done))
        (v/dispose! @pub)
        (v/release-world! root)
        (flush! root)
        (hs/fence! target)))))

(deftest a-queued-inline-item-belongs-to-its-caller-on-every-host
  ;; H2/Z#78 on both hosts: behind a queued item the caller's item is
  ;; enqueued and the caller runs the turn; its own item's value and throw
  ;; still belong to that caller. `with-turns` holds the drainer each
  ;; `send-world!` schedules until after the assertions, and the world has
  ;; no time slice, so the caller's turn runs the queued item, then its own
  ;; (own-item), on either host. The call's record is compared by keyword:
  ;; on JS two equal keywords need not be one object
  (with-turns
    (fn [flush!]
      (let [w (engine/world {:slice-ms nil})
            events (atom [])
            outcome (fn [f] (try [:value (engine/host! w f)]
                                 (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
                                   [:threw (ex-message e)])))]
        (engine/send-world! w #(swap! events conj :first))
        (is (= [] @events) "the fixture: the first item is held")
        (is (= [:value :value] (outcome (fn [] (swap! events conj [:second @events]) :value))) "its value")
        (engine/send-world! w #(swap! events conj :third))
        (is (= [:threw "same caller"]
               (outcome (fn [] (swap! events conj [:fourth @events]) (throw (ex-info "same caller" {})))))
            "its throw")
        (is (= [:first [:second [:first]] :third [:fourth [:first [:second [:first]] :third]]] @events)
            "each ran behind the queued item, on the caller's turn")
        (flush!)
        (engine/release-world! w)
        (flush! w)))))
