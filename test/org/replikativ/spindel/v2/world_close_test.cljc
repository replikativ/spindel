(ns org.replikativ.spindel.v2.world-close-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.core :as v :refer [task]]
            [org.replikativ.spindel.v2.host :as host]
            [org.replikativ.spindel.v2.lifetime :as lifetime]
            [org.replikativ.spindel.v2.rows :as rw]
            [org.replikativ.spindel.v2.lexical-cleanup-test :refer [with-turns]]))

(deftest close-waits-for-descendant-and-shares-terminal-report
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0})
            target (v/fork! w)
            child (v/fork! target)
            resource (v/fork! child)
            ack (atom nil)
            op (v/cleanup-operation child resource (fn [ok _] (reset! ack ok) nil))
            results (atom [])
            observed (atom nil)
            failure (ex-info "release failed" {})]
        (binding [v/*world* child]
          (task (try :waiting (finally (v/await-finalization op)))))
        (binding [v/*world* target]
          (let [d (v/deferred)]
            (task (try (v/await d) (finally (throw failure))))))
        (let [first-op (v/close-world! w target)
              stop (v/observe-close! first-op #(swap! results conj [:withdrawn %]))]
          (stop)
          (v/observe-close! first-op #(swap! results conj [:first %]))
          (binding [v/*world* w]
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
        (binding [v/*world* copy]
          (task (try nil
                     (finally (try (v/await-finalization op)
                                   (catch #?(:clj Throwable :cljs :default) e
                                     (reset! result (:spindel/forked (ex-data e)))))))))
        (flush! result some?)
        (is @result)
        (v/release-world! w)
        (flush! w)))))

(deftest cancellation-failures-before-request-are-world-events
  (let [w (v/world {:slice-ms 0})
        failure (ex-info "pre-close" {})
        events (atom [])
        t (binding [v/*world* w]
            (let [d (v/deferred)] (task (try (v/await d) (finally (throw failure))))))]
    (with-redefs [v/log-cleanup-failure! #(swap! events conj %)]
      (v/cancel-task! t))
    (is (= [failure] (mapv :error @events)))
    (is (= [(v/world-id w)] (mapv :world @events)))
    (v/release-world! w)
    (is (empty? (v/world-close-failures w)))))

#?(:clj
   (deftest request-cut-precedes-the-target-ingress
     (let [w (v/world {:slice-ms 0}) target (v/fork! w)
           entered (promise) proceed (promise) failure (ex-info "after request" {})
           t (binding [v/*world* target]
               (let [d (v/deferred)] (task (try (v/await d) (finally (throw failure))))))
           worker (future (v/host! target (fn []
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
        (binding [v/*world* target]
          (task (try (v/await gate)
                     (finally
                       (try (v/await-finalization (deref holder))
                            (catch #?(:clj Throwable :cljs :default) e
                              (reset! result (:spindel/forked (ex-data e)))))))))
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
        (binding [v/*world* sibling]
          (task (try :protected
                     (finally (try (v/close-world! owner target)
                                   (catch #?(:clj Throwable :cljs :default) e
                                     (reset! reply (:spindel/invalid (ex-data e)))))))))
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
              admitted (atom nil) report (atom nil)
              register lifetime/register-world!
              publish (fn [& args]
                        (reset! admitted (host/kids-count (rw/g owner rw/W-KIDS)))
                        (v/observe-close! (v/close-world! w owner) #(reset! report %))
                        (if throw? (throw (ex-info "publication failed" {})) (apply register args)))]
          (let [failed? (try (with-redefs [lifetime/register-world! publish] (v/fork! w {:owner owner}))
                             false (catch #?(:clj Throwable :cljs :default) _ true))]
            (is (= throw? failed?))
            (is (= 1 @admitted)))
          (flush! report some?)
          (is (= [] @report))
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
                       (let [op (v/cleanup-operation w target (fn [_ fail] (swap! releases assoc tag fail) nil))]
                         (binding [v/*world* w]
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
            :close (binding [v/*world* w] (v/close-world! target))
            :release (is (fn? (v/release-world! target)))
            :discard (is (fn? (v/discard! target)))
            :owner (v/release-world! w)
            :merge (do (v/seal! target) (is (v/merge! w target))))
          (v/discard! target)
          (v/release-world! w)
          (flush! w)
          (let [events @(:close-events (rw/g w rw/W-FAMILY))]
            (is (= [:request :terminal] (mapv first (filter #(= id (second %)) events))) (name path)))
          (is (zero? (host/kids-count (rw/g w rw/W-KIDS))) (name path))
          (is (nil? (rw/g w rw/W-CLOSING-KIDS)) (name path)))))))

(deftest stale-computation-cleanup-failure-before-close
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) target (v/fork! w)
            release (atom nil) events (atom []) fresh (atom nil)
            op (v/cleanup-operation w target (fn [ok _] (reset! release ok) nil))
            source (binding [v/*world* w] (v/signal 0))
            bad (ex-info "stale release" {})
            c (binding [v/*world* w]
                (v/spin (let [epoch (iv/get-new (v/track source))]
                          (try epoch
                               (finally (when (zero? epoch)
                                          (v/await-finalization op)
                                          (throw bad)))))))
            stop (v/observe! c (fn [val err?] (when-not err? (reset! fresh val))))]
        (flush! release some?)
        (with-redefs [v/log-cleanup-failure! #(swap! events conj %)]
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
  (let [owner (v/world {:slice-ms 0}) child (v/fork! owner)
        op (v/close-world! owner child) seen (atom [])]
    (v/host-call! owner
                  (fn []
                    (let [withdraw (v/observe-close! op #(swap! seen conj [:withdrawn %]))]
                      (v/observe-close! op #(swap! seen conj [:delivered %]))
                      (withdraw)
                      (withdraw)
                      (is (empty? @seen)))))
    (is (= [[:delivered []]] @seen))
    (v/release-world! owner)))

(deftest unborn-abandonment-preserves-an-accepted-child-debt
  (with-turns
    (fn [flush!]
      (let [w (v/world {:verify? true :slice-ms 0}) publication (atom nil)
            _ (v/install-handlers! w {:choice #(reset! publication %)})
            publisher (binding [v/*world* w] (task (v/savepoint :choice nil)))
            _ (flush! publication some?)
            instance (v/instantiate @publication)
            child (v/fork! w {:owner instance})
            native (v/fork! child)
            ack (atom nil) abandoned (atom nil)
            op (v/cleanup-operation child native (fn [ok _] (reset! ack ok) nil))
            held (binding [v/*world* child] (task (try nil (finally (v/await-finalization op)))))
            physical? #(some (fn [[kind id]] (and (= :terminal kind) (= (v/world-id instance) id)))
                             @(:close-events (rw/g instance rw/W-FAMILY)))]
        (flush! ack some?)
        (v/on-complete instance #(reset! abandoned true))
        (v/discard! instance)
        (flush!)
        (is (true? @abandoned))
        (is (v/complete? instance))
        (is (pos? (host/kids-count (rw/g instance rw/W-KIDS))))
        (is (not (physical?)))
        (@ack nil)
        (flush!)
        (is (physical?))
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
               result (:result @(rw/g target rw/W-CLOSE))
               lock (rw/g target rw/W-LOCK)]
           (add-watch result ::published
                      (fn [_ _ prior next]
                        (when (and (nil? (:outcome prior)) (:outcome next))
                          (deliver published true)
                          (deref release-notification 5000 false))))
           (deliver release-turn true)
           (is (= true (deref published 3000 false)))
           (v/observe-close! cap (fn [_]
                                   (let [free? (host/try-lock! lock)]
                                     (when free? (host/unlock! lock))
                                     (deliver callback free?))))
           (is (= true (deref callback 3000 false))))
         (finally (deliver release-turn true) (deliver release-notification true)
                  (deref worker 5000 ::timeout) (v/release-world! w))))))

(deftest throwing-close-subscribers-leave-the-outcome-observable
  (with-turns
    (fn [flush!]
      (let [w (v/world {:slice-ms 0}) target (v/fork! w) child (v/fork! target)
            ack (atom nil) seen (atom []) late (atom nil)
            adapter (v/cleanup-operation target child (fn [ok _] (reset! ack ok) nil))
            held (binding [v/*world* target] (task (try nil (finally (v/await-finalization adapter)))))]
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
