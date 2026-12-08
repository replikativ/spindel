(ns org.replikativ.spindel.tests.world-close-test
  (:require #?(:clj [clojure.test :refer [deftest is use-fixtures]]
               :cljs [cljs.test :refer-macros [deftest is]])
            #?(:clj [org.replikativ.spindel.testing.modes :as modes])
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as v :refer [task]]
            [org.replikativ.spindel.impl.host :as host]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.tests.lexical-cleanup-test :refer [with-turns]]))

#?(:clj (use-fixtures :each modes/both-modes))

(defn- verify?
  "False in the production pass (JVM: testing.modes): the close journal is
   kept in verify mode only."
  []
  #?(:clj (modes/verify?) :cljs true))

(deftest close-waits-for-descendant-and-shares-terminal-report
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0})
            target (v/fork! w)
            child (v/fork! target)
            resource (v/fork! child)
            ack (atom nil)
            op (engine/cleanup-operation child resource (fn [ok _] (reset! ack ok) nil))
            results (atom [])
            observed (atom nil)
            failure (ex-info "release failed" {})]
        (v/with-world child
          (task (try :waiting (finally (v/await-finalization op)))))
        (v/with-world target
          (let [d (v/deferred)]
            (task (try (v/await d) (finally (throw failure))))))
        (let [first-op (v/close-world! w target)
              stop (v/observe-close! first-op #(swap! results conj [:withdrawn %]))]
          (stop)
          (v/observe-close! first-op #(swap! results conj [:first %]))
          (v/with-world w
            (task (try :parent
                       (finally (reset! observed (v/await-finalization (v/close-world! target)))))))
          (flush!)
          (is (empty? @results))
          (is (pos? (host/kids-count (rw/g target rw/W-KIDS))))
          (@ack nil)
          (flush! results seq)
          (flush! observed some?)
          (let [report (second (first @results))]
            (is (= [:first] (mapv first @results)))
            (is (= [failure] (mapv :error report)))
            (is (identical? report @observed))
            (v/observe-close! (v/close-world! w target) #(swap! results conj [:late %]))
            (is (identical? report (second (second @results)))))
          (is (zero? (host/kids-count (rw/g target rw/W-KIDS)))))
        (v/release-world! w)
        (flush! w)))))

(deftest origin-is-selected-before-request
  (let [w (v/world {:slice-ms 0}) target (v/fork! w) sibling (v/fork! w)
        refused? (fn [f] (try (f) false (catch #?(:clj Exception :cljs :default) _ true)))]
    (try
      (is (refused? #(v/close-world! target)))
      (is (refused? #(v/close-world! sibling target)))
      (is (refused? #(v/close-world! target target)))
      (is (false? (v/complete? target)))
      (finally (v/release-world! w)))))

(deftest copied-close-operation-is-forked
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) target (v/fork! w) copy (v/fork! w)
            op (v/close-world! w target) result (atom nil)]
        (v/with-world copy
          (task (try nil
                     (finally (try (v/await-finalization op)
                                   (catch #?(:clj Throwable :cljs :default) e
                                     (reset! result (= ::v/forked (:type (ex-data e))))))))))
        (flush! result some?)
        (is @result)
        (v/release-world! w)
        (flush! w)))))

(deftest cancellation-failures-before-request-are-world-events
  (let [w (v/world {:slice-ms 0})
        failure (ex-info "pre-close" {})
        events (atom [])
        t (v/with-world w
            (let [d (v/deferred)] (task (try (v/await d) (finally (throw failure))))))]
    (with-redefs [engine/log-cleanup-failure! #(swap! events conj (assoc % :under-gate (host/held? (rw/g w rw/W-LOCK))))]
      (v/cancel-task! t))
    (is (= [false] (mapv :under-gate @events)))
    (is (= [failure] (mapv :error @events)))
    (is (= [(v/world-id w)] (mapv :world @events)))
    (v/release-world! w)
    (is (empty? (v/world-close-failures w)))))

#?(:clj
   (deftest request-cut-precedes-the-target-ingress
     (let [w (v/world {:slice-ms 0}) target (v/fork! w)
           entered (promise) proceed (promise) failure (ex-info "after request" {})
           t (v/with-world target
               (let [d (v/deferred)] (task (try (v/await d) (finally (throw failure))))))
           worker (future (engine/host! target (fn []
                                                 (deliver entered true)
                                                 (when (= true (deref proceed 5000 false))
                                                   (v/cancel-task! t)))))]
       (try
         (is (= true (deref entered 3000 false)))
         (let [op (v/close-world! w target) report (promise)]
           (v/observe-close! op #(deliver report %))
           (deliver proceed true)
           (is (= [failure] (mapv :error (deref report 5000 [])))))
         (finally (deliver proceed true) (deref worker 5000 ::timeout)
                  (v/release-world! w))))))

(deftest admitted-child-outlives-delayed-holder-publication
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) owner (v/fork! w)
            ingress (rw/g owner rw/W-INGRESS) enqueue host/mpsc-add!
            publish (atom nil)
            child (with-redefs [host/mpsc-add! (fn [q f]
                                                 (if (identical? ingress q) (reset! publish f) (enqueue q f)))]
                    (v/fork! w {:owner owner}))]
        (v/close-world! w owner)
        (is (some? @publish))
        (is (false? (v/complete? owner)))
        (is (= 1 (host/kids-count (rw/g owner rw/W-KIDS))))
        (when-let [f @publish]
          (enqueue ingress f)
          (flush! owner))
        (is (v/complete? child))
        (is (zero? (host/kids-count (rw/g owner rw/W-KIDS))))
        (v/release-world! w)
        (flush! w)))))

(deftest a-copied-origin-cannot-join-even-in-the-target
  (with-turns
    (fn [flush!]
      (let [origin (v/world {:slice-ms 0})
            target (v/fork! origin)
            holder (atom nil)
            result (atom nil)
            gate (v/deferred target)]
        (v/with-world target
          (task (try (v/await gate)
                     (finally
                       (try (v/await-finalization (deref holder))
                            (catch #?(:clj Throwable :cljs :default) e
                              (reset! result (= ::v/forked (:type (ex-data e))))))))))
        (v/host-call! origin #(reset! holder (v/close-world! origin target)))
        (flush! result some?)
        (is @result)
        (v/release-world! origin)
        (flush! origin)))))

(deftest a-refused-explicit-origin-does-not-close-the-target
  (with-turns
    (fn [flush!]
      (let [owner (v/world {:slice-ms 0}) target (v/fork! owner) sibling (v/fork! owner)
            reply (atom nil)]
        (v/with-world sibling
          (task (try :protected
                     (finally (try (v/close-world! owner target)
                                   (catch #?(:clj Throwable :cljs :default) e
                                     (reset! reply (:reason (ex-data e)))))))))
        (flush! reply some?)
        (is (= :close-world @reply))
        (is (false? (v/complete? target)))
        (v/release-world! owner)
        (flush! owner)))))

(deftest ownership-reservation-precedes-family-publication
  (with-turns
    (fn [flush!]
      (doseq [throw? [false true]]
        (let [w (v/world {:slice-ms 0}) owner (v/fork! w)
              admitted (atom nil) report (atom nil) published-child (atom nil)
              worlds (:worlds (rw/g w rw/W-FAMILY))
              insert host/mput!
              publish (fn [table id value]
                        (when (identical? worlds table)
                          (reset! published-child (host/deref-weak value))
                          (reset! admitted (host/kids-count (rw/g owner rw/W-KIDS)))
                          (v/observe-close! (v/close-world! w owner) #(reset! report %))
                          (when throw? (throw (ex-info "publication failed" {}))))
                        (insert table id value))]
          (let [failed? (try (with-redefs [host/mput! publish] (v/fork! w {:owner owner}))
                             false (catch #?(:clj Throwable :cljs :default) _ true))]
            (is (= throw? failed?))
            (is (= 1 @admitted)))
          (flush! report some?)
          (is (= [] @report))
          (let [late (atom nil)]
            (v/observe-close! (v/close-world! owner @published-child) #(reset! late %))
            (is (= [] @late)))
          (is (zero? (host/kids-count (rw/g owner rw/W-KIDS))))
          (is (nil? (rw/g owner rw/W-CLOSING-KIDS)))
          (v/release-world! w)
          (flush! w))))))

(deftest close-report-orders-runs-independently-of-ack-order
  (with-turns
    (fn [flush!]
      (let [owner (v/world {:verify? true :slice-ms 0}) w (v/fork! owner) target (v/fork! w)
            releases (atom {}) report (atom nil)
            draining (fn [tag]
                       (let [op (engine/cleanup-operation w target (fn [_ fail] (swap! releases assoc tag fail) nil))]
                         (v/with-world w
                           (task (try (try nil (finally (v/await-finalization op)))
                                      (finally (throw (ex-info "outer" {:site [tag :outer]}))))))))
            a (draining :a) b (draining :b)]
        (flush! releases #(= 2 (count %)))
        (v/observe-close! (v/close-world! owner w) #(reset! report %))
        (doseq [tag [:b :a]]
          ((get @releases tag) (ex-info "inner" {:site [tag :inner]})))
        (flush! report some?)
        (is (= [[:a :inner] [:a :outer] [:b :inner] [:b :outer]]
               (mapv (comp :site ex-data :error) @report)))
        (is (= (sort (map :run @report)) (map :run @report)))
        (is (every? #(and (number? (:region %)) (number? (:release %))) @report))
        (v/release-world! owner)
        (flush! owner)
        (host/fence! a)
        (host/fence! b)))))

(deftest physical-close-has-one-request-and-one-terminal-event
  (with-turns
    (fn [flush!]
      (doseq [path [:close :release :discard :owner :merge]]
        (let [w (v/world {:verify? true :slice-ms 0})
              target (v/fork! w {:mergeable? true})
              id (v/world-id target)]
          (case path
            :close (v/with-world w (v/close-world! target))
            :release (is (nil? (v/release-world! target)))
            :discard (is (nil? (v/release-world! target)))
            :owner (v/release-world! w)
            :merge (do (v/seal! target) (is (v/merge! w target))))
          (v/release-world! target)
          (v/release-world! w)
          (flush! w)
          (is (= [] (let [seen (atom nil)]
                      (v/observe-close! (v/close-world! w target) #(reset! seen %))
                      @seen)) (name path))
          (when (verify?)
            (let [events @(:close-events (rw/g w rw/W-FAMILY))]
              (is (= [:request :terminal] (mapv first (filter #(= id (second %)) events))) (name path))))
          (is (zero? (host/kids-count (rw/g w rw/W-KIDS))) (name path))
          (is (nil? (rw/g w rw/W-CLOSING-KIDS)) (name path)))))))

(deftest stale-computation-cleanup-failure-before-close
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) target (v/fork! w)
            release (atom nil) events (atom []) fresh (atom nil)
            op (engine/cleanup-operation w target (fn [ok _] (reset! release ok) nil))
            source (v/with-world w (v/signal 0))
            bad (ex-info "stale release" {})
            c (v/with-world w
                (v/spin (let [epoch (iv/get-new (v/track source))]
                          (try epoch
                               (finally (when (zero? epoch)
                                          (v/await-finalization op)
                                          (throw bad)))))))
            stop (v/observe! c (fn [val err?] (when-not err? (reset! fresh val))))]
        (flush! release some?)
        (with-redefs [engine/log-cleanup-failure! #(swap! events conj %)]
          (v/write! source 1)
          (@release nil)
          (flush! fresh some?))
        (is (= 1 @fresh))
        (is (= [bad] (mapv :error @events)))
        (stop)
        (v/release-world! w)
        (flush! w)
        (is (empty? (v/world-close-failures w)))))))

(deftest withdrawal-after-terminal-before-callback
  (with-turns
    (fn [flush!]
      (let [owner (v/world {:slice-ms 0}) child (v/fork! owner)
            op (v/close-world! owner child) terminal (atom nil) seen (atom [])]
        (v/observe-close! op #(reset! terminal %))
        (flush! terminal some?)
        (v/send-world! owner
                       (fn []
                         (let [withdraw (v/observe-close! op #(swap! seen conj [:withdrawn %]))]
                           (v/observe-close! op #(swap! seen conj [:delivered %]))
                           (withdraw)
                           (withdraw)
                           (is (empty? @seen)))))
        (flush! seen seq)
        (is (= [[:delivered []]] @seen))
        (v/release-world! owner)
        (flush! owner)
        (is (= [[:delivered []]] @seen))))))

(deftest unborn-abandonment-preserves-an-accepted-child-debt
  (with-turns
    (fn [flush!]
      (let [w (v/world {:verify? true :slice-ms 0}) publication (atom nil)
            _ (v/install-handlers! w {:choice #(reset! publication %)})
            publisher (v/with-world w (task (v/savepoint :choice nil)))
            _ (flush! publication some?)
            instance (v/instantiate @publication)
            child (v/fork! w {:owner instance})
            native (v/fork! child)
            ack (atom nil) abandoned (atom nil) physical (atom nil) joined (atom nil)
            op (engine/cleanup-operation child native (fn [ok _] (reset! ack ok) nil))
            held (v/with-world child (task (try nil (finally (v/await-finalization op)))))
            journal (:close-events (rw/g instance rw/W-FAMILY))
            physical? #(some (fn [[kind id]] (and (= :terminal kind) (= (v/world-id instance) id))) %)]
        (flush! ack some?)
        (v/on-complete instance #(reset! abandoned true))
        (let [cap (v/close-world! w instance)]
          (v/observe-close! cap #(reset! physical %))
          (v/with-world w
            (task (try nil (finally (reset! joined (v/await-finalization cap)))))))
        (flush!)
        (is (nil? @physical))
        (is (nil? @joined))
        (flush! abandoned true?)
        (is (true? @abandoned))
        (is (v/complete? instance))
        (is (pos? (host/kids-count (rw/g instance rw/W-KIDS))))
        (when (verify?) (is (not (physical? @journal))))
        (@ack nil)
        (when (verify?) (flush! journal physical?))
        (flush! joined some?)
        (flush! physical some?)
        (is (= [] @physical @joined))
        (when (verify?) (is (physical? @journal)))
        (is (zero? (host/kids-count (rw/g instance rw/W-KIDS))))
        (v/dispose! @publication)
        (v/release-world! w)
        (flush! w)
        (host/fence! held)
        (host/fence! publisher)))))

#?(:clj
   (deftest late-host-subscriber-cannot-overtake-the-terminal-gate
     (let [w (v/world {:slice-ms 0}) target (v/fork! w)
           entered (promise) release-turn (promise)
           published (promise) release-notification (promise) callback (promise)
           worker (future
                    (v/host-call! target (fn []
                                           (deliver entered true)
                                           (deref release-turn 5000 false))))]
       (try
         (is (= true (deref entered 3000 false)))
         (let [cap (v/close-world! w target)
               result (:result (rw/g target rw/W-CLOSE))
               lock (rw/g target rw/W-LOCK)]
           (add-watch result ::published
                      (fn [_ _ prior next]
                        (when (and (nil? (:outcome prior)) (:outcome next))
                          (deliver published (if (host/held? lock) :inside-gate :after-gate))
                          (deref release-notification 5000 false))))
           (deliver release-turn true)
           (is (= :after-gate (deref published 3000 ::timeout)))
           (v/observe-close! cap #(deliver callback %))
           (is (= [] (deref callback 3000 ::timeout))))
         (finally (deliver release-turn true) (deliver release-notification true)
                  (deref worker 5000 ::timeout) (v/release-world! w))))))

(deftest throwing-close-subscribers-leave-the-outcome-observable
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) target (v/fork! w) child (v/fork! target)
            ack (atom nil) seen (atom []) late (atom nil)
            adapter (engine/cleanup-operation target child (fn [ok _] (reset! ack ok) nil))
            held (v/with-world target (task (try nil (finally (v/await-finalization adapter)))))]
        (flush! ack some?)
        (let [op (v/close-world! w target)]
          (doseq [id [:a :b]]
            (v/observe-close! op (fn [report]
                                   (swap! seen conj [id report])
                                   (throw (ex-info "observer failed" {:observer id})))))
          (@ack nil)
          (flush! seen #(= 2 (count %)))
          (v/observe-close! op #(reset! late %))
          (is (= #{:a :b} (set (map first @seen))))
          (is (= [] @late))
          (is (every? #(identical? @late (second %)) @seen)))
        (v/release-world! w)
        (flush! w)
        (host/fence! held)))))

(deftest terminal-scope-child-remains-observable-from-an-ancestor
  (with-turns
    (fn [flush!]
      (let [root (v/world {:slice-ms 0}) owner (v/fork! root) kid (atom nil)
            parent (v/with-world owner
                     (task (let [[side c] (v/fork)]
                             (when (= side :parent) (reset! kid c)))))]
        (flush! kid some?)
        (flush! @kid)
        (doseq [origin [root owner]]
          (let [seen (atom nil)]
            (v/observe-close! (v/close-world! origin @kid) #(reset! seen %))
            (is (= [] @seen))))
        (v/release-world! root)
        (flush! root)
        (host/fence! parent)))))

(deftest released-source-refuses-each-host-fork-at-execution
  (doseq [foreign? [false true] cleanup? [false true]]
    (let [w (v/world {:slice-ms 0}) source (v/fork! w) owner (v/fork! w)
          t (when cleanup? (v/with-world source
                             (let [d (v/deferred)] (task (try (v/await d) (finally nil))))))]
      (is (= true (v/host-call! source
                                (fn [] (v/release-world! source)
                                  (try (v/fork! source (when foreign? {:owner owner})) false
                                       (catch #?(:clj Exception :cljs :default) e
                                         (= ::v/released (:type (ex-data e)))))))))
      (v/release-world! w)
      (host/fence! t))))

(deftest idle-owner-acknowledges-without-dispatch
  (doseq [reason [:done :collected]]
    (let [owner (v/world {:slice-ms 0}) lock (rw/g owner rw/W-LOCK)
          collector (atom nil) register host/on-collect! try-lock host/try-lock!
          ;; MVCC prunes versions on a separate JVM metadata thread.
          #?@(:clj [caller (Thread/currentThread)])
          child (with-redefs [host/on-collect! (fn [x f]
                                                 (when (v/world? x) (reset! collector f))
                                                 (register x f))]
                  (v/fork! owner))
          turns (atom 0)]
      (with-redefs [host/try-lock! (fn [lk]
                                     (when (and (identical? lk lock) #?(:clj (identical? caller (Thread/currentThread)) :cljs true))
                                       (swap! turns inc))
                                     (try-lock lk))]
        (case reason
          :done (v/release-world! child)
          :collected (verify/run-collection-action! @collector)))
      (is (zero? @turns) (name reason))
      (is (zero? (host/kids-count (rw/g owner rw/W-KIDS))))
      (v/release-world! owner))))

(deftest close-administration-is-lazy
  (let [w (v/world) child (v/fork! w)]
    (is (nil? (rw/g child rw/W-KIDS)))
    (is (nil? (rw/g child rw/W-CLOSE)))
    (v/release-world! w)))

#?(:clj
   (deftest completion-checks-the-release-request-invariant
     (let [w (v/world)]
       (try
         (rw/s! w rw/W-RELEASED true)
         (is (= [:org.replikativ.spindel.core/invalid :invariant]
                (try (#'engine/maybe-complete! w) nil
                     (catch clojure.lang.ExceptionInfo e ((juxt :type :reason) (ex-data e))))))
         (finally (rw/s! w rw/W-RELEASED false) (v/release-world! w))))))

(deftest a-savepoint-basis-cannot-be-released
  ;; S1, S9: the basis is frozen and an anchor until its publication is
  ;; disposed. A release request is refused, so the publication keeps
  ;; instantiating it; once disposed it creates no instance.
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) pub (atom nil)
            _ (v/install-handlers! w {:p #(reset! pub %)})
            publisher (v/with-world w (task (v/savepoint :p nil)))
            refusal #(try (%) nil (catch #?(:clj Exception :cljs :default) e (:reason (ex-data e))))]
        (flush! pub some?)
        (let [b (engine/publication-basis @pub)]
          (is (= :frozen (refusal #(v/release-world! b))))
          (is (= :frozen (refusal #(v/release-world! b))))
          (is (not (v/released? b)) "the basis stays an anchor"))
        (let [i (v/instantiate @pub)]
          (is (not (v/released? i)) "the publication instantiates its basis")
          (v/release-world! i)
          (flush! i))
        (v/dispose! @pub)
        (is (= :disposed (refusal #(v/instantiate @pub))) "a disposed publication creates no instance")
        (v/release-world! w)
        (flush! w)
        (host/fence! publisher)))))

#?(:clj
   (deftest collection-needing-an-owner-turn-leaves-the-collection-thread
     (let [owner (v/world {:slice-ms 0}) child (v/fork! owner)
           resource (v/fork! child) finish (promise) dispatched (promise)
           op (engine/cleanup-operation child resource (fn [ok _] (deliver finish ok) nil))
           held (v/with-world child (task (try nil (finally (v/await-finalization op)))))
           check-var #'engine/maybe-complete! check @check-var caller (Thread/currentThread)]
       (try
         (is (fn? (deref finish 3000 nil)))
         (v/release-world! owner)
         (with-redefs-fn {check-var (fn [w]
                                      (when (identical? owner w) (deliver dispatched (Thread/currentThread)))
                                      (check w))}
           #(do (#'engine/kid-collected! (rw/g child rw/W-KID-TOKEN))
                (let [worker (deref dispatched 3000 nil)]
                  (is (instance? Thread worker))
                  (is (not (identical? caller worker))))))
         (finally (when-let [f (deref finish 3000 nil)] (f nil))
                  (host/fence! held))))))

(deftest unpublished-host-and-effect-forks-remain-observable
  (with-turns
    (fn [flush!]
      (doseq [path [:host :effect]]
        (let [w (v/world {:slice-ms 0}) worlds (:worlds (rw/g w rw/W-FAMILY))
              insert host/mput! child (atom nil) report (atom nil)]
          (with-redefs [host/mput! (fn [m id value]
                                     (if (identical? worlds m)
                                       (do (reset! child (host/deref-weak value))
                                           (throw (ex-info "registry insertion failed" {})))
                                       (insert m id value)))]
            (case path
              :host (is (try (v/fork! w) false
                             (catch #?(:clj Exception :cljs :default) e (:child (ex-data e)))))
              :effect (v/with-world w (task (v/fork))))
            (flush! child some?))
          (flush! @child)
          (v/observe-close! (v/close-world! w @child) #(reset! report %))
          (is (= [] @report) (name path))
          (v/release-world! w)
          (flush! w))))))

(deftest refused-owner-reservation-grants-no-terminal-observation
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) owner (v/fork! w) source (v/fork! w)]
        (v/release-world! owner)
        (flush! owner)
        ;; Releasing the owner schedules MVCC pruning on its parent's gate.
        ;; Fork from its live sibling so this synchronous host call can run.
        (let [child (v/fork! source {:owner owner})]
          (flush! child)
          (is (try (v/close-world! owner child) false
                   (catch #?(:clj Exception :cljs :default) e (= :close-world (:reason (ex-data e)))))))
        (v/release-world! w)
        (flush! w)))))

(defn- released-once-committed?
  "Whether `w` is released once its release has committed. `release-world!`
   returns before its item runs when another thread holds `w`'s gate (a
   handoff or an atom sweep under load), so the JVM waits for the commit,
   at most 5 s; a ClojureScript release with a free gate commits inline."
  [w]
  #?(:clj (let [end (+ (System/currentTimeMillis) 5000)]
            (loop []
              (cond (v/released? w) true
                    (> (System/currentTimeMillis) end) false
                    :else (do (Thread/sleep 2) (recur)))))
     :cljs (v/released? w)))

(deftest released?-is-true-once-the-release-committed
  (let [w (v/world)
        h (v/with-world w (v/signal 0))
        f (v/fork! w)
        invalid? #(try (v/released? %) false
                       (catch #?(:clj Exception :cljs :default) e (= :released? (:reason (ex-data e)))))]
    (is (not (v/released? w)))
    (v/release-world! f)
    (is (released-once-committed? f))
    (is (not (v/released? w)) "a fork's release leaves its parent")
    (v/release-world! w)
    (is (released-once-committed? w))
    (is (invalid? h) "a world's, not a handle's (release! releases a handle)")
    (is (invalid? 42))))
