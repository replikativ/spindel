(ns org.replikativ.spindel.tests.yggdrasil-acknowledgement-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.tests.ygg-support :refer [caught close-world! dh-system done! root with-stores]]
            [org.replikativ.spindel.yggdrasil :as ygg]))

(defn- register-cleanup-witness! [fork sid events]
  (ygg/register! (:world fork) (dh-system sid)
                 {:policy {:cleanup (fn [_] (swap! events conj [:deleted sid]))}}))

(deftest a-grandchild-host-failure-preserves-stores-at-every-depth
  (with-stores
    (let [w (root [(dh-system "root")])
          events (atom [])
          ready? (atom false)
          outer (ygg/fork! w {})
          _ (register-cleanup-witness! outer "outer" events)
          middle (ygg/fork! (:world outer) {})
          _ (register-cleanup-witness! middle "middle" events)
          attempted (promise)
          inner (ygg/fork! (:world middle)
                           {:before-cleanup (fn [_]
                                              (deliver attempted true)
                                              (when-not @ready? (throw (ex-info "busy interpreter" {})))
                                              (swap! events conj :host-exited)
                                              nil)
                            :on-discard (fn [_] (swap! events conj :inner-journaled))})]
      (register-cleanup-witness! inner "inner" events)
      (caught #(ygg/discard! outer {}))
      (is (= true (deref attempted 5000 ::timeout)))
      (done! w)
      (is (= #{(:id outer)} (set (keys (ygg/await-child-settlements! w 100)))))
      (is (empty? @events) "the local and ancestor stores remain available for retry")
      (reset! ready? true)
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= [:host-exited [:deleted "inner"] :inner-journaled [:deleted "middle"] [:deleted "outer"]]
             @events))
      (is (nil? (ygg/await-child-settlements! w 0))))))

(deftest a-deferred-discard-runs-host-cleanup-after-world-completion
  (with-stores
    (let [w (root [(dh-system "root")])
          events (atom [])
          f (ygg/fork! w {:before-cleanup (fn [payload]
                                            (swap! events conj (select-keys payload [:fork/id :operation :reason]))
                                            nil)})]
      (register-cleanup-witness! f "local" events)
      (let [status (ygg/discard! f {:close (constantly :timeout)})]
        (is (= [:discarded :pending] ((juxt :status :cleanup) status)))
        (is (empty? @events)))
      (done! (:world f) w)
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= [{:fork/id (:id f) :operation :discard :reason :discarded} [:deleted "local"]]
             @events)))))

(deftest root-close-waits-for-a-retry-already-running-on-another-thread
  (with-stores
    (let [w (root [(dh-system "root")])
          entered (promise)
          proceed (promise)
          calls (atom 0)
          f (ygg/fork! w {})
          hook (fn [_]
                 (case (swap! calls inc)
                   1 (throw (ex-info "journal unavailable" {}))
                   2 (do (deliver entered true)
                         (when-not (deref proceed 5000 false)
                           (throw (ex-info "test did not release journal writer" {}))))
                   (throw (ex-info "concurrent retry reran the same hook" {}))))]
      (is (= [:discarded :failed] ((juxt :status :hook-status) (ygg/discard! f {:on-discard hook}))))
      (let [retry (future (ygg/recover! f))]
        (try
          (is (= true (deref entered 5000 ::timeout)))
          (done! w)
          (is (= #{(:id f)} (set (keys (ygg/await-child-settlements! w 50))))
              "a terminal child whose journal is still writing retains its parent")
          (is (= 2 @calls))
          (finally (deliver proceed true)))
        (is (= :completed (:hook-status (deref retry 5000 ::timeout))))
        (is (nil? (ygg/await-child-settlements! w 5000)))
        (is (= 2 @calls))))))

(deftest a-partitioned-transferred-fork-has-one-physical-host-cleanup
  (with-stores
    (let [w (root [(dh-system "root")])
          events (atom [])
          f (ygg/fork! w {:before-cleanup (fn [payload]
                                            (swap! events conj [:host (:fork/id payload)])
                                            nil)})]
      (register-cleanup-witness! f "left" events)
      (register-cleanup-witness! f "right" events)
      (close-world! (:world f))
      (ygg/transfer! f :proposal {})
      (let [{:keys [left right]} (ygg/partition! f {:left #{"root" "left"} :right #{"right"}}
                                                 {:owner :proposal})]
        (is (= ::ygg/not-owner (caught #(ygg/discard! left {}))))
        (is (empty? @events))
        (is (= :discarded (:status (ygg/discard! left {:owner :proposal}))))
        (is (= [[:host (:id f)] [:deleted "left"]] @events))
        (done! w)
        (is (nil? (ygg/await-child-settlements! w 5000)))
        (is (= :discarded (:status (ygg/status right))))
        (is (= [[:host (:id f)] [:deleted "left"] [:deleted "right"]] @events))))))

(deftest root-close-retains-parent-stores-during-fork-construction
  (with-stores
    (let [owner (core/world)
          w (core/fork! owner)
          _ (ygg/register! w (dh-system "root") {})
          reading (promise)
          proceed (promise)
          base-var (ns-resolve 'org.replikativ.spindel.yggdrasil 'base-of)
          base-of @base-var]
      (with-redefs-fn
        {base-var (fn [hk holder sid]
                    (deliver reading true)
                    (when-not (deref proceed 10000 false)
                      (throw (ex-info "test did not release the snapshot read" {})))
                    (base-of hk holder sid))}
        (fn []
          (let [constructor (future (try (ygg/fork! w {:owner owner})
                                         (catch clojure.lang.ExceptionInfo _ :refused)))]
            (try
              (is (= true (deref reading 5000 ::timeout)))
              (done! w)
              (is (seq (ygg/await-child-settlements! w 50))
                  "the new fork still has access to a parent store")
              (finally (deliver proceed true)))
            (let [result (deref constructor 5000 ::timeout)]
              (is (not= ::timeout result))
              (is (nil? (ygg/await-child-settlements! w 5000)))
              (when (ygg/fork-handle? result)
                (is (= :discarded (:status (ygg/status result)))))))))
      (done! owner))))

(deftest a-failed-constructor-retains-parent-stores-until-its-engine-child-exits
  (with-stores
    (let [w (root [(dh-system "root")])
          outer (ygg/fork! w {})
          parent (:world outer)
          events (atom [])
          engine-child (promise)
          finish-fork (promise)
          release-requested (promise)
          finish-release (promise)
          fork-world! core/fork!
          release-world! core/release-world!
          failure (ex-info "creation journal unavailable" {})]
      (ygg/system parent "root")
      (register-cleanup-witness! outer "outer" events)
      (with-redefs [engine/fork! (fn [world opts]
                                   (let [child (fork-world! world opts)]
                                     (deliver engine-child child)
                                     (when-not (deref finish-fork 5000 false)
                                       (throw (ex-info "test did not release the fork" {})))
                                     child))
                    engine/release-world! (fn [world]
                                            (when (identical? world (deref engine-child 0 nil))
                                              (deliver release-requested true)
                                              (deref finish-release 10000 nil))
                                            (release-world! world))]
        (let [constructor (future
                            (try (ygg/fork! parent {:owner w :journal (fn [_] (throw failure))})
                                 (catch Throwable t t)))
              child (deref engine-child 5000 ::timeout)]
          (try
            (is (not= ::timeout child))
            (is (= :pending (:cleanup (ygg/discard! outer {}))))
            (is (core/complete? parent))
            (is (some? (ygg/view child "root")) "an unmanaged engine child can still read the inherited store")
            (is (empty? @events))
            (deliver finish-fork true)
            (is (identical? failure (deref constructor 5000 ::timeout)))
            (is (= true (deref release-requested 5000 ::timeout)))
            (is (false? (core/complete? child)))
            (is (= :pending (:cleanup (ygg/await-settlement! outer 50))))
            (is (empty? @events))
            (finally
              (deliver finish-fork true)
              (deliver finish-release true)))))
      (is (true? (:acknowledged? (ygg/await-settlement! outer 5000))))
      (is (= [[:deleted "outer"]] @events))
      (done! w))))

(deftest abandoning-a-fork-keeps-a-decided-child-reachable-until-its-hook-succeeds
  (with-stores
    (let [w (root [(dh-system "root")])
          events (atom [])
          ready? (atom false)
          outer (ygg/fork! w {})
          _ (register-cleanup-witness! outer "outer" events)
          middle (ygg/fork! (:world outer) {})
          inner (ygg/fork! (:world middle) {})]
      (is (= [:discarded :failed]
             ((juxt :status :hook-status)
              (ygg/discard! inner {:on-discard (fn [_]
                                                 (when-not @ready? (throw (ex-info "journal offline" {})))
                                                 (swap! events conj :child-journaled))}))))
      (is (not= :org.replikativ.spindel.tests.ygg-support/no-throw
                (caught #(ygg/abandon! middle))))
      (is (= :open (:status (ygg/status middle))))
      (caught #(ygg/discard! outer {}))
      (done! w)
      (is (= #{(:id outer)} (set (keys (ygg/await-child-settlements! w 100)))))
      (is (empty? @events))
      (reset! ready? true)
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= [:child-journaled [:deleted "outer"]] @events)))))

(deftest a-parent-join-keeps-the-owner-of-a-decided-transferred-fork
  (with-stores
    (let [w (root [(dh-system "root")])
          f (ygg/fork! w {})
          calls (atom 0)]
      (close-world! (:world f))
      (ygg/transfer! f :proposal {})
      (is (= :failed
             (:hook-status (ygg/discard! f {:owner :proposal
                                            :on-discard (fn [_]
                                                          (when (= 1 (swap! calls inc))
                                                            (throw (ex-info "owner journal unavailable" {}))))}))))
      (done! w)
      (is (= #{(:id f)} (set (keys (ygg/await-child-settlements! w 100)))))
      (is (= 1 @calls) "only the settlement owner may retry its own failed hook")
      (is (= ::ygg/not-owner (caught #(ygg/await-settlement! f 100))))
      (is (= [:completed true]
             ((juxt :hook-status :acknowledged?) (ygg/await-settlement! f 5000 {:owner :proposal}))))
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= 2 @calls)))))

(deftest false-is-a-settlement-owner
  (with-stores
    (let [w (root [(dh-system "root")])
          f (ygg/fork! w {})
          calls (atom 0)]
      (close-world! (:world f))
      (ygg/transfer! f false {})
      (is (= :failed
             (:hook-status (ygg/discard! f {:owner false
                                            :on-discard (fn [_]
                                                          (when (= 1 (swap! calls inc))
                                                            (throw (ex-info "retry hook" {}))))}))))
      (is (= ::ygg/not-owner (caught #(ygg/recover! f))))
      (is (= ::ygg/not-owner (caught #(ygg/await-settlement! f 100))))
      (is (= 1 @calls))
      (is (true? (:acknowledged? (ygg/await-settlement! f 5000 {:owner false}))))
      (done! w))))

(deftest a-refused-cascade-does-not-own-a-later-explicit-discard
  (with-stores
    (let [w (root [(dh-system "root")])
          outer (ygg/fork! w {})
          reject-claim? (atom true)
          claims (atom 0)
          calls (atom 0)
          f (ygg/fork! (:world outer)
                       {:journal (fn [record]
                                   (when (= :claimed (:phase record))
                                     (swap! claims inc)
                                     (when @reject-claim?
                                       (throw (ex-info "reject cascade claim" {})))))})]
      (close-world! (:world f))
      (reset! reject-claim? false)
      (ygg/transfer! f :proposal {})
      (reset! reject-claim? true)
      (ygg/discard! outer {:close (constantly :delayed)})
      (is (= 1 @claims))
      (is (= :transferred (:status (ygg/status f))))
      (reset! reject-claim? false)
      (is (= :failed
             (:hook-status (ygg/discard! f {:owner :proposal
                                            :on-discard (fn [_]
                                                          (when (= 1 (swap! calls inc))
                                                            (throw (ex-info "retry hook" {}))))}))))
      (done! w)
      (is (= #{(:id outer)} (set (keys (ygg/await-child-settlements! w 100)))))
      (is (= 1 @calls))
      (is (true? (:acknowledged? (ygg/await-settlement! f 5000 {:owner :proposal}))))
      (is (nil? (ygg/await-child-settlements! w 5000))))))

(deftest root-close-during-a-successful-creation-journal-settles-the-created-fork
  (with-stores
    (let [owner (core/world)
          w (core/fork! owner)
          _ (ygg/register! w (dh-system "root") {})
          rows (atom [])
          created (promise)
          proceed (promise)
          constructor (future
                        (try
                          (ygg/fork! w {:owner owner
                                        :journal (fn [{:keys [event status]}]
                                                   (swap! rows conj [event status])
                                                   (when (= :created event)
                                                     (deliver created true)
                                                     (when-not (deref proceed 10000 false)
                                                       (throw (ex-info "test did not release the journal" {})))))})
                          (catch clojure.lang.ExceptionInfo _ :refused)))]
      (try
        (is (= true (deref created 5000 ::timeout)))
        (done! w)
        (is (seq (ygg/await-child-settlements! w 50)))
        (finally (deliver proceed true)))
      (is (not= ::timeout (deref constructor 5000 ::timeout)))
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= [:created :open] (first @rows)))
      (is (some #{[:discarded :discarded]} @rows)
          "releasing the parent after the successful creation write leaves no durable open fork")
      (done! owner))))

(deftest a-root-driven-retry-that-blocks-does-not-hold-the-caller-past-its-deadline
  (with-stores
    (let [w (root [(dh-system "root")])
          f (ygg/fork! w {})
          calls (atom 0)
          entered (promise)
          proceed (promise)]
      (is (= :failed
             (:hook-status (ygg/discard! f {:on-discard (fn [_]
                                                          (when (= 1 (swap! calls inc))
                                                            (throw (ex-info "journal offline" {})))
                                                          (deliver entered true)
                                                          (when-not (deref proceed 10000 false)
                                                            (throw (ex-info "test did not release the retry" {}))))}))))
      (done! w)
      (let [join (future (ygg/await-child-settlements! w 100))]
        (try
          (is (= true (deref entered 5000 ::timeout)))
          (let [outcome (deref join 2000 ::timeout)]
            (is (map? outcome))
            (is (= #{(:id f)} (set (keys (when (map? outcome) outcome))))))
          (is (seq (ygg/await-child-settlements! w 0)))
          (is (= 2 @calls))
          (finally (deliver proceed true))))
      (is (nil? (ygg/await-child-settlements! w 5000)))
      (is (= 2 @calls)))))
