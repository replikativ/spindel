(ns org.replikativ.spindel.v2.lexical-cleanup-test
  #?(:cljs (:require-macros [org.replikativ.spindel.v2.cleanup-macros :refer [closing recovering]]))
  (:require #?(:clj [org.replikativ.spindel.v2.cleanup-macros :refer [closing recovering]])
            #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.rows :as rows]
            [org.replikativ.spindel.v2.core :as v2 :refer [task spin track]]
            [org.replikativ.spindel.v2.host :as host]))

(defn- remaining-rows [w]
  (mapv (fn [row] [(rows/g row rows/TYPE) (rows/g row rows/ID)])
        (host/mvals (rows/g w rows/W-REG))))

(deftest body-error-survives-throwing-finalizers
  (let [w (v2/world {:slice-ms 0})
        body (ex-info "body" {:spindel/cleanup-failures [:application-data]})
        inner (ex-info "inner" {})
        outer (ex-info "outer" {})
        seen (atom [])]
    (binding [v2/*world* w]
      (let [t (task
               (try
                 (try (throw body)
                      (finally (swap! seen conj :inner) (throw inner)))
                 (finally (swap! seen conj :outer) (throw outer))))
            reply (atom nil)
            _ (v2/value-async t (fn [v err?] (reset! reply [v err?])))
            [failure failed?] @reply]
        (is failed?)
        (is (= [:inner :outer] @seen))
        (is (identical? body (ex-cause failure)))
        (is (= [inner outer] (:spindel/cleanup-failures (ex-data failure))))))
    (v2/release-world! w)))

(defn- with-turns [f]
  (let [turns #?(:clj (java.util.concurrent.LinkedBlockingQueue.) :cljs (array))
        enqueue (fn [turn] #?(:clj (.add turns turn) :cljs (.push turns turn)))
        poll! (fn [] #?(:clj (.poll turns) :cljs (.shift turns)))
        drain! (fn []
                 (loop [n 0]
                   (when-let [turn (poll!)]
                     (when (>= n 1000) (throw (ex-info "turn budget exhausted" {})))
                     (turn)
                     (recur (inc n)))))
        flush! (fn
                 ([] (drain!))
                 ([w]
                  ;; T21 can be queued behind a concurrent handle collection.
                  ;; Wait for the terminal observation before inspecting rows.
                  (let [done (atom false)]
                    (v2/on-complete w #(do (reset! done true) (enqueue (fn []))))
                    #?(:clj (let [deadline (+ (System/nanoTime) 2000000000)]
                              (loop []
                                (when-not @done
                                  (if-let [turn (let [remaining (- deadline (System/nanoTime))]
                                                  (when (pos? remaining)
                                                    (.poll turns remaining java.util.concurrent.TimeUnit/NANOSECONDS)))]
                                    (do (turn) (recur))
                                    (throw (ex-info "world completion timed out" {}))))))
                       :cljs (drain!))
                    (is @done)
                    (drain!))))]
    (with-redefs [host/execute-surely! (fn [_ turn] (enqueue turn))]
      (f flush!))))

(deftest cancellation-joins-asynchronous-resource-finalization
  (with-turns
    (fn [flush!]
      (doseq [queued? [false true]]
        (let [w (v2/world {:slice-ms 0 :verify? true})
              target (v2/fork! w)
              ack (atom nil)
              detached (atom 0)
              events (atom [])
              op (v2/cleanup-operation w target
                                       (fn [ok _]
                                         (reset! ack ok)
                                         #(swap! detached inc)))]
          (binding [v2/*world* w]
            (let [t (task (try (try :value
                                    (finally
                                      (swap! events conj :enter)
                                      (v2/await-finalization op)
                                      (swap! events conj :released)))
                               (swap! events conj :ordinary-suffix)
                               (finally (swap! events conj :outer))))
                  result (atom nil)
                  retired (atom false)]
              (v2/value-async t (fn [v err?] (reset! result [v err?])))
              (v2/on-joined t #(reset! retired true))
              (is (= [:enter] @events))
              (is (nil? @result))
          ;; Both calls are in the same host item. A queued success cannot
          ;; take its slice before cancellation publishes the task result.
              (v2/host! w (fn []
                            (when queued? (@ack :ready))
                            (v2/cancel-task! t)
                            (is (false? @retired))))
              (is (v2/cancelled? (first @result)))
              (when-not queued?
                (is (= [:enter] @events))
                (is (false? @retired))
                (@ack :ready))
              (@ack :duplicate)
              (flush!)
              (is (= [:enter :released :outer] @events))
              (is (= 1 @detached))
              (is @retired)))
          (v2/release-world! target)
          (let [census (v2/release-world! w)]
            (flush! w)
            (is (zero? (census)) (pr-str (remaining-rows w)))))))))

(deftest inherited-cleanup-resumes-only-the-sealed-error-continuation
  (with-turns
    (fn [flush!]
      (doseq [queued? [false true]]
        (let [w (v2/world {:slice-ms 0})
              target (v2/fork! w)
              ack (atom nil)
              calls (atom 0)
              op (v2/cleanup-operation w target
                                       (fn [ok _]
                                         (swap! calls inc)
                                         (reset! ack ok)
                                         nil))
              events (atom [])]
          (binding [v2/*world* w]
            (let [t (task (try :body
                               (finally
                                 (let [result (try (v2/await-finalization op)
                                                   (catch #?(:clj Throwable :cljs :default) e
                                                     (if (:spindel/forked (ex-data e)) :forked :unexpected)))]
                                   (swap! events conj [(v2/world-id (v2/current-world)) result])))))
                  child (v2/host-call! w (fn []
                                           (when queued? (@ack :ok))
                                           (v2/fork! w)))]
              (flush!)
              (when-not queued? (@ack :ok))
              (flush!)
              (is (= 1 @calls))
              (is (= (frequencies [[(v2/world-id child) :forked] [(v2/world-id w) :ok]])
                     (frequencies @events)))
              (v2/release-world! child)
              (is (some? t))))
          (v2/release-world! target)
          (v2/release-world! w)
          (flush!))))))

(deftest copied-operation-fails-before-adapter-registration
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0})
            child (v2/fork! w)
            starts (atom 0)
            detaches (atom 0)
            events (atom [])
            op (v2/cleanup-operation w child (fn [ok _]
                                               (swap! starts inc)
                                               (ok :ready)
                                               #(swap! detaches inc)))]
        (doseq [world [child w w]]
          (binding [v2/*world* world]
            (task (try :value
                       (finally
                         (let [x (try (v2/await-finalization op)
                                      (catch #?(:clj Throwable :cljs :default) e
                                        (if (:spindel/forked (ex-data e)) :forked :other)))]
                           (swap! events conj x))))))
          (flush!))
        (is (= [:forked :ready :ready] @events))
        (is (= [1 1] [@starts @detaches]))
        (v2/release-world! child)
        (v2/release-world! w)
        (flush!)))))

(deftest cancellation-enters-a-suspending-finalizer
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0 :verify? true})
            target (v2/fork! w)
            ready (atom nil)
            events (atom [])
            joined (atom false)
            op (v2/cleanup-operation w target (fn [ok _] (reset! ready ok) nil))]
        (binding [v2/*world* w]
          (let [d (v2/deferred)
                t (task (try (v2/await d)
                             (finally
                               (swap! events conj :closing)
                               (v2/await-finalization op)
                               (swap! events conj :closed))))
                reply (atom nil)]
            (v2/value-async t (fn [x e] (reset! reply [x e])))
            (v2/on-joined t #(reset! joined true))
            (v2/cancel-task! t)
            (flush!)
            (is (v2/cancelled? (first @reply)))
            (is (= [:closing] @events))
            (is (false? @joined))
            (@ready :ack)
            (flush!)
            (is @joined)
            (is (= [:closing :closed] @events))))
        (v2/release-world! target)
        (let [census (v2/release-world! w)]
          (flush! w)
          (is (zero? (census)) (pr-str (remaining-rows w))))))))

(deftest invalidation-while-cleanup-is-queued
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0 :verify? true})
            target (v2/fork! w)
            ready (atom nil)
            releases (atom [])
            published (atom [])
            op (v2/cleanup-operation w target (fn [ok _] (reset! ready ok) nil))]
        (binding [v2/*world* w]
          (let [source (v2/signal 0)
                c (spin (let [epoch (iv/get-new (track source))]
                          (try epoch (finally (v2/await-finalization op) (swap! releases conj epoch)))))
                stop (v2/observe! c (fn [v err?] (when-not err? (swap! published conj v))))]
            (v2/host! w (fn [] (@ready :done) (v2/write! source 1)))
            (flush!)
            (is (= [1] @published))
            (is (= {0 1, 1 1} (frequencies @releases)))
            (stop)))
        (v2/release-world! target)
        (let [census (v2/release-world! w)]
          (flush! w)
          (is (zero? (census)) (pr-str (remaining-rows w))))))))

(deftest closing-world-keeps-finalizer-failures-in-unwind-order
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0 :verify? true})
            inner (ex-info "inner" {})
            outer (ex-info "outer" {})]
        (binding [v2/*world* w]
          (let [d (v2/deferred)]
            (task (try (try (v2/await d) (finally (throw inner)))
                       (finally (throw outer))))))
        (let [census (v2/release-world! w)]
          (flush! w)
          (is (= [inner outer]
                 (mapv :error (v2/world-close-failures w))))
          (is (zero? (census)) (pr-str (remaining-rows w))))))))

(deftest registration-failure-and-first-terminal-claim
  (with-turns
    (fn [flush!]
      (doseq [settles-first? [true false]]
        (let [w (v2/world {:slice-ms 0 :verify? true})
              child (v2/fork! w)
              failure (ex-info "registration failed" {})
              starts (atom 0)
              seen (atom [])
              op (v2/cleanup-operation w child
                                       (fn [ok _]
                                         (swap! starts inc)
                                         (when settles-first? (ok :ready))
                                         (throw failure)))]
          (binding [v2/*world* w]
            (dotimes [_ 2]
              (task (try :body
                         (finally
                           (swap! seen conj
                                  (try (v2/await-finalization op)
                                       (catch #?(:clj Throwable :cljs :default) e e))))))))
          (flush!)
          (is (= 1 @starts))
          (is (= (repeat 2 (if settles-first? :ready failure)) @seen))
          (v2/release-world! child)
          (let [census (v2/release-world! w)]
            (flush! w)
            (is (zero? (census)) (pr-str (remaining-rows w)))))))))

(defn- reply [t]
  (let [r (atom nil)]
    (v2/value-async t (fn [v e] (reset! r [v e])))
    r))

(deftest expanded-catch-cannot-restore-cancelled-body
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) target (v2/fork! w)
            ok (atom nil) events (atom [])
            op (v2/cleanup-operation w target (fn [f _] (reset! ok f) nil))]
        (binding [v2/*world* w]
          (let [t (task (recovering (closing op)) (swap! events conj :suffix))
                result (reply t)]
            (v2/cancel-task! t)
            (v2/cancel-task! t)
            (@ok :done)
            (flush!)
            (is (v2/cancelled? (first @result)))
            (is (empty? @events))))
        (v2/release-world! w)
        (flush! w)))))

(def ^:dynamic *cleanup-test-binding* :outside)

(deftest refused-entry-leaves-enclosing-finalizers-intact
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) events (atom [])]
        (binding [v2/*world* w]
          (let [r (reply
                   (task
                    (try
                      (try :body
                           (finally
                             (try (v2/with-path [:path] (swap! events conj :unexpected))
                                  (catch #?(:clj Throwable :cljs :default) _ (swap! events conj :refused)))
                             #?(:cljs
                                (try (binding [*cleanup-test-binding* :inside] (swap! events conj *cleanup-test-binding*))
                                     (catch :default _ (swap! events conj *cleanup-test-binding*))))))
                      (finally (swap! events conj :outer)))))]
            (flush!)
            (is (= [:body false] @r))
            (is (= #?(:clj [:refused :outer] :cljs [:refused :inside :outer]) @events))))
        (v2/release-world! w)
        (flush! w)))))

(deftest pure-inline-finally-in-a-cleanup-clause
  (let [w (v2/world {:slice-ms 0}) events (atom [])]
    (binding [v2/*world* w]
      (let [r (reply (task (try :body
                                (finally (try (swap! events conj :inner)
                                              (finally (swap! events conj :exit)))))))]
        (is (= [:body false] @r))
        (is (= [:inner :exit] @events))))
    (v2/release-world! w)))

(deftest waiting-fork-keeps-its-version-token
  (with-turns
    (fn [flush!]
      (let [p (v2/world {:slice-ms 0}) w (v2/fork! p) target (v2/fork! p {:owner w})
            token (nth (first (rows/g w rows/W-LINEAGE)) 3)
            ok (atom nil) op (v2/cleanup-operation w target (fn [f _] (reset! ok f) nil))]
        (binding [v2/*world* w]
          (v2/observe! (spin (try :body (finally (v2/await-finalization op)))) (fn [_ _])))
        (flush!)
        (v2/release-world! w)
        (flush!)
        (is (not (rows/token-dead? token)))
        (is (not (v2/complete? w)))
        (@ok :done)
        (flush! w)
        (is (rows/token-dead? token))
        (v2/release-world! p)
        (flush! p)))))

(deftest completed-child-operation-is-shared-and-repeatable
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) child (v2/fork! w)
            seen (atom []) starts (atom 0)
            op (v2/cleanup-operation w child (fn [ok _] (swap! starts inc) (v2/on-complete child #(ok :closed))))
            observe (fn [] (task (try :body (finally (swap! seen conj (v2/await-finalization op))))))]
        (binding [v2/*world* w]
          (let [a (reply (observe)) b (reply (observe))]
            (v2/release-world! child)
            (flush! child)
            (let [c (reply (observe))]
              (flush!)
              (is (= [:body false] @a @b @c))
              (is (= [:closed :closed :closed] @seen))
              (is (= 1 @starts)))))
        (v2/release-world! w)
        (flush! w)))))

(deftest inherited-waiters-use-separate-turn-units
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0 :budget 1}) target (v2/fork! w)
            ok (atom nil) visits (atom 0)
            op (v2/cleanup-operation w target (fn [f _] (reset! ok f) nil))
            tasks (binding [v2/*world* w]
                    (mapv (fn [_] (task (try :body (finally (try (v2/await-finalization op)
                                                                 (catch #?(:clj Throwable :cljs :default) _
                                                                   (swap! visits inc))))))) (range 5)))]
        (flush!)
        (let [child (v2/fork! w)]
          (v2/host! child (fn []))
          (is (<= @visits 1))
          (flush!)
          (is (= (count tasks) @visits))
          (@ok :done)
          (v2/release-world! w)
          (flush! w))))))

(deftest native-operation-can-declare-its-owned-resource
  (with-turns
    (fn [flush!]
      (let [parent (v2/world {:slice-ms 0}) child (v2/fork! parent)
            capability (atom nil) finish-resource (atom nil) ready (atom nil)
            refused? (fn [w] (try (v2/cleanup-operation w (fn [_ _])) false
                                  (catch #?(:clj Exception :cljs :default) e
                                    (= :cleanup-operation (:spindel/invalid (ex-data e))))))
            start (fn [ok _]
                    (is (refused? child))
                    (reset! finish-resource ok)
                    (reset! capability (v2/cleanup-operation
                                        parent (fn [done _] (reset! ready done) nil))))]
        (is (refused? parent))
        (with-redefs [host/execute-or! (fn [_ _ f] (f))]
          (let [resource (binding [v2/*world* child] (reply (task (v2/await-op start))))]
            (flush!)
            (is (some? @capability))
            (when @capability
              (let [observed (binding [v2/*world* parent]
                               (reply (task (try :protected (finally (v2/await-finalization @capability))))))]
                (flush!)
                (is (nil? @observed))
                (@finish-resource :physical)
                (@ready :closed)
                (flush!)
                (is (= [:physical false] @resource))
                (is (= [:protected false] @observed))))))
        (v2/release-world! parent)
        (flush! parent)))))

(deftest caller-operands-own-their-finalizers
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) child (v2/fork! w) starts (atom 0)
            op (v2/cleanup-operation w child (fn [ok _] (swap! starts inc) (ok :ready) nil))]
        (binding [v2/*world* w]
          (let [opts (reply (task (v2/task-with (try {} (finally (v2/await-finalization op))) :child) :outer))
                init (reply (task (v2/aseq [s (try 0 (finally (v2/await-finalization op)))] nil) :outer))]
            (flush!)
            (is (= [:outer false] @opts @init))
            (is (= 1 @starts))))
        (v2/release-world! child)
        (v2/release-world! w)
        (flush! w)))))

(deftest finalizer-cannot-demand-through-host-wait
  (let [w (v2/world {:slice-ms 0}) events (atom [])]
    (binding [v2/*world* w]
      (let [cold (spin (swap! events conj :demand))
            r (reply (task (try :body (finally (v2/value-async cold (fn [_ _] (swap! events conj :callback)))))))]
        (is (= :finalizer (:spindel/invalid (ex-data (first @r)))))
        (is (empty? @events))))
    (v2/release-world! w)))

(deftest terminal-target-admits-first-observation
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) child (v2/fork! w) starts (atom 0)
            op (v2/cleanup-operation w child (fn [ok _] (swap! starts inc) (v2/on-complete child #(ok :closed))))]
        (v2/release-world! child)
        (flush! child)
        (let [r (binding [v2/*world* w] (reply (task (try :body (finally (v2/await-finalization op))))))]
          (flush!)
          (is (= [:body false] @r))
          (is (= 1 @starts)))
        (v2/release-world! w)
        (flush! w)))))

(deftest transfer-cannot-invert-an-outstanding-join
  (with-turns
    (fn [flush!]
      (let [root (v2/world {:slice-ms 0}) w (v2/fork! root) child (v2/fork! w)
            op (v2/cleanup-operation w child (fn [ok _] (v2/on-complete child #(ok :closed))))
            r (binding [v2/*world* w] (reply (task (try :body (finally (v2/await-finalization op))))))]
        (flush!)
        (is (v2/transfer! child root))
        (is (false? (v2/transfer! w child)))
        (v2/release-world! child)
        (flush!)
        (is (= [:body false] @r))
        (v2/release-world! root)
        (flush!)))))

(defn check-host-admissions [body]
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) publication (atom nil)
            _ (v2/install-handlers! w {:site #(reset! publication %)})
            t (binding [v2/*world* w] (task (v2/savepoint :site 0)))]
        (flush!)
        (let [p @publication instance (v2/instantiate p)
              cold (binding [v2/*world* w] (spin :cold))]
          (doseq [[label f] [[:observe #(v2/observe! cold (fn [_ _]))]
                             [:pin #(v2/pin! cold)]
                             [:join #(v2/on-joined t (fn []))]
                             [:completion #(v2/on-complete w (fn []))]
                             [:instantiate #(v2/instantiate p)]
                             [:activate #(v2/activate! instance :value)]
                             [:consume #(v2/consume p 0)]]]
            (let [r (reply (body w f))]
              (flush!)
              (is (= :finalizer (:spindel/invalid (ex-data (first @r)))) (name label))))
          (v2/release-world! instance)
          (v2/dispose! p)
          (v2/release-world! w)
          (flush! w))))))

(deftest host-admission-entries-enforce-the-finalizer-domain
  (check-host-admissions (fn [w f] (binding [v2/*world* w] (task (try :body (finally (f))))))))

(deftest terminal-target-with-unpublished-result-shares-registration
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:slice-ms 0}) child (v2/fork! w)
            callback (atom nil) starts (atom 0)
            op (v2/cleanup-operation w child (fn [ok _] (swap! starts inc) (reset! callback ok) nil))
            observe (fn [] (reply (task (try :body (finally (v2/await-finalization op))))))]
        (binding [v2/*world* w]
          (let [first-wait (observe)]
            (flush!)
            (v2/release-world! child)
            (flush! child)
            (let [second-wait (observe)]
              (flush!)
              (is (nil? @first-wait))
              (is (nil? @second-wait))
              (@callback :closed)
              (flush!)
              (is (= [:body false] @first-wait @second-wait))
              (is (= 1 @starts)))))
        (v2/release-world! w)
        (flush! w)))))
