(ns org.replikativ.spindel.tests.yggdrasil-lazy-test
  "Engine forks of worlds with systems (F10): each inherits the version its
   parent recorded, reads at it, and branches lazily on its first write,
   under its anchor. Pure forks pay nothing; a lazily branched world's
   record settles by discard."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [datahike.api :as d]
            [geschichte.query :as gq]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.tests.ygg-support :as s
             :refer [caught dh-system done! eventually gs-system put! root st
                     text-in val-in with-stores write!]]
            [org.replikativ.spindel.yggdrasil :as ygg]
            [yggdrasil.adapters.geschichte :as ygs]
            [yggdrasil.protocols :as yp]))

(defn- put-via!
  "Writes item `k` in world `w`'s handle of `sid` through `ygg/write!`."
  [w sid k v]
  (ygg/write! w sid #(put! % k v)))

(deftest an-engine-fork-reads-the-recorded-version-and-branches-on-first-write
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])]
      (put! kb :a "a")
      (ygg/sync-heads! w)
      (let [u (core/fork! w)
            v (core/fork! w)]
        (put! kb :b "after")
        (testing "a pure fork reads the version recorded at its fork"
          (let [db (ygg/view u "kb")]
            (is (= "a" (val-in db :a)))
            (is (nil? (val-in db :b)) "NEGATIVE: it read the parent's moving head"))
          (is (nil? (ygg/fork-of u)) "NEGATIVE: a read made the world managed"))
        (testing "the first write branches at that version"
          (put-via! u "kb" :c "u")
          (let [h (ygg/system u "kb")
                f (ygg/fork-of u)]
            (is (some? f) "the world is managed now")
            (is (:lazy? (ygg/describe f)))
            (is (= :open (st f)))
            (is (= "a" (val-in h :a)))
            (is (nil? (val-in h :b)) "frozen at the fork")
            (is (= "u" (val-in h :c)))
            (is (nil? (val-in kb :c)) "isolated from the registering world")
            (is (nil? (val-in (ygg/view v "kb") :c)) "isolated from a sibling")))
        (testing "a lazily managed world settles by discard only"
          (let [f (ygg/fork-of u)]
            (is (= ::ygg/lazy-fork (caught #(ygg/merge! f {}))) "NEGATIVE: merge admitted")))
        (done! u v)
        (testing "the registering world's end discards its lazy branches (F11)"
          (let [f (ygg/fork-of u)]
            (is (= :open (st f)) "a lazy branch outlives its own world")
            (done! w)
            (is (eventually #(= :discarded (st f))))))))))

(deftest a-fork-of-a-writer-branches-at-the-writers-version
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])]
      (put! kb :a "a")
      (ygg/sync-heads! w)
      (let [p (core/fork! w)
            _ (put-via! p "kb" :p "p1")
            c (core/fork! p {:owner w})
            _ (put-via! p "kb" :p "p2")
            pf (ygg/fork-of p)]
        (testing "the child reads the writer's version at the fork"
          (is (= "p1" (val-in (ygg/view c "kb") :p))))
        (testing "the writer ends and its branch is discarded; the child still branches at its version"
          (done! p)
          (ygg/discard! pf {})
          (is (= :discarded (st pf)))
          (put-via! c "kb" :c "c")
          (let [h (ygg/system c "kb")
                cf (ygg/fork-of c)]
            (is (= "p1" (val-in h :p)) "the version of the discarded sibling's branch")
            (is (= "c" (val-in h :c)))
            (is (= (:parent-world-id (ygg/describe cf)) (core/world-id w))
                "settled under the anchor, not under the ended writer")
            (is (nil? (val-in kb :p)))))
        (done! c w)))))

(deftest lazy-records-sit-under-a-layer-fork-and-share-its-journal
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          journal (atom [])
          cleanups (atom [])
          af (ygg/fork! w {:meta {:room :r1}
                           :journal #(swap! journal conj %)
                           :before-cleanup #(swap! cleanups conj %)})
          a (:world af)
          ps (vec (repeatedly 3 #(core/fork! a)))]
      (put-via! (ps 0) "kb" :x "0")
      (put-via! (ps 2) "kb" :x "2")
      (let [lazy (filter #(= :created (:event %)) @journal)]
        (testing "a lazy record journals through its anchor's hook, with its meta"
          (is (= 3 (count lazy)) "the anchor's own row and two lazy rows")
          (is (= 2 (count (filter :lazy? lazy))))
          (is (every? #(= {:room :r1} (:meta %)) lazy))
          (is (every? #(get-in % [:locators "kb" :base]) (filter :lazy? lazy)))))
      (testing "the anchor did not branch"
        (is (nil? (get-in (ygg/locators af) ["kb" :branch]))))
      (testing "a pure fork made no record"
        (is (nil? (ygg/fork-of (ps 1)))))
      (let [fs (keep ygg/fork-of ps)]
        (testing "a merge of the anchor discards its lazy branches first"
          (apply done! ps)
          (is (= :merged (:status (ygg/merge! af {}))))
          (is (every? #(= :discarded (st %)) fs))
          (is (every? #(= :parent-settled (:reason (ygg/status %))) fs))
          (is (some #(and (:lazy? %) (= :discarded (:event %))) @journal)))
        (testing "the anchor's :before-cleanup ran for the anchor only"
          (is (eventually #(seq @cleanups)))
          (is (= #{(:id af)} (set (map :fork/id @cleanups))))))
      (done! w))))

(deftest a-body-writes-and-reads-through-the-planned-offload
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])]
      (put! kb :a "a")
      (ygg/sync-heads! w)
      (let [u (core/fork! w)
            r (core/with-world u
                (core/value
                 (task
                  (let [x (ygg/offload-write! "kb" #(do (put! % :k "from-body") :wrote))]
                    [x (val-in (ygg/offload-view "kb") :k) (val-in (ygg/offload-view "kb") :a)]))
                 10000 ::timeout))]
        (is (= [:wrote "from-body" "a"] r))
        (is (:lazy? (ygg/describe (ygg/fork-of u))) "the first write made the world managed lazily")
        (is (nil? (val-in kb :k)) "the registering world is unchanged")
        (let [c (core/fork! u)]
          (is (= "from-body" (val-in (ygg/view c "kb") :k)) "a fork made after the write sees it")
          (done! c))
        (done! u w)))))

(deftest a-body-write-needs-no-spare-worker
  ;; the offload calls no world, so a world whose drains all run on an
  ;; executor with one worker (spec §5.0, capacity contract) does not stall
  ;; on it. An offload that called `ygg/write!` here waited for a drain that
  ;; needed its own worker, until the timeout (checked 2026-12-28).
  (with-stores
    (let [pool (java.util.concurrent.Executors/newFixedThreadPool 1)
          kb (dh-system "kb")
          w (core/world {:executor pool :inline? false})]
      (try
        (ygg/register! w kb {})
        (ygg/sync-heads! w)
        (let [u (core/fork! w)
              r (core/with-world u
                  (core/value
                   (task
                    (ygg/offload-write! "kb" #(put! % :k "one-worker"))
                    (val-in (ygg/offload-view "kb") :k))
                   10000 ::timeout))]
          (is (= "one-worker" r))
          (done! u w))
        (finally (.shutdown pool))))))

(deftest a-later-head-wins
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          u (core/fork! w)
          p (ygg/plan (core/world-state u))
          a (ygg/write-planned! u p "kb" #(put! % :k "first"))
          b (ygg/write-planned! u p "kb" #(put! % :k "second"))]
      (testing "committing the earlier write last keeps the later head"
        (core/swap-world! u ygg/commit (:commit b))
        (let [c (core/fork! u)]
          (core/swap-world! u ygg/commit (:commit a))
          (is (= "second" (val-in (ygg/view (core/fork! u) "kb") :k)))
          (testing "a fork cut between the two commits has the later head, and branches there"
            (is (= "second" (val-in (ygg/view c "kb") :k)))
            (put-via! c "kb" :c "c")
            (is (= ["second" "c"] (map #(val-in (ygg/system c "kb") %) [:k :c])))
            (done! c))))
      (done! u w))))

(deftest a-cancelled-first-write-is-made-good-by-the-next
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          u (core/fork! w)
          p (ygg/plan (core/world-state u))
          ;; the first write's body never resumes: its commit is lost
          a (ygg/write-planned! u p "kb" #(put! % :a "a"))
          b (ygg/write-planned! u p "kb" #(put! % :b "b"))]
      (is (some? (:holder (:commit a))))
      (is (= (:holder (:commit a)) (:holder (:commit b))) "the next write carries the holder too")
      (core/swap-world! u ygg/commit (:commit b))
      (is (= (:holder (:commit a)) (::ygg/holder (core/world-state u))))
      (testing "once the state names it, writes carry it no more"
        (let [c (ygg/write-planned! u (ygg/plan (core/world-state u)) "kb" #(put! % :c "c"))]
          (is (nil? (:holder (:commit c))))))
      (done! u w))))

(deftest a-head-read-before-a-re-registration-is-not-recorded
  (with-stores
    (let [kb (dh-system "kb")
          kb2 (dh-system "kb2")
          w (root [kb])
          p (ygg/plan (core/world-state w))
          ;; the id is registered again while the write runs, before its
          ;; head is read: only the registration identity tells them apart
          a (ygg/write-planned! w p "kb" (fn [h]
                                           (put! h :old "old")
                                           (put! kb2 :new "new")
                                           (ygg/unregister! w "kb")
                                           (ygg/register! w kb2 {:id "kb"})))]
      (core/swap-world! w ygg/commit (:commit a))
      (let [u (core/fork! w)]
        (is (= ["new" nil] (map #(val-in (ygg/view u "kb") %) [:new :old]))
            "NEGATIVE: the first registration's head was recorded for the second")
        (done! u))
      (done! w))))

(deftest a-merge-whose-head-policy-fails-still-merges
  (with-stores
    (let [kb (dh-system "kb")
          broken (atom false)
          w (root [kb {:policy {:head (fn [h]
                                        (when @broken (throw (ex-info "no head" {})))
                                        {:snapshot (str (yp/snapshot-id h))})}}])
          rows (atom [])
          f (ygg/fork! w {:journal #(swap! rows conj %)})]
      (put! (ygg/system (:world f) "kb") :m "m")
      (done! (:world f))
      (reset! broken true)
      (is (= :merged (:status (ygg/merge! f {}))) "NEGATIVE: a merge that changed the store was reopened")
      (is (= "m" (val-in kb :m)))
      (is (contains? (:head-errors (ygg/status f)) "kb") "the failure is kept")
      (testing "journal rows stay plain data"
        (is (every? #(= % (read-string (pr-str %))) (map #(dissoc % :locators) @rows)))
        (is (some #(= {"kb" "no head"} (:head-errors %)) @rows)))
      (testing "the parent's engine forks refuse the system rather than branch before the merge"
        (let [u (core/fork! w)]
          (is (= ::ygg/no-frozen-base (caught #(ygg/view u "kb"))))
          (done! u))
        (reset! broken false)
        (ygg/sync-heads! w)
        (let [u (core/fork! w)]
          (is (= "m" (val-in (ygg/view u "kb") :m)) "until a later stamp succeeds")
          (done! u)))
      (done! w))))

(deftest a-merge-whose-head-policy-names-no-version-unpublishes-the-old
  (with-stores
    (let [kb (dh-system "kb")
          none (atom false)
          w (root [kb {:policy {:head (fn [h] (when-not @none {:snapshot (str (yp/snapshot-id h))}))}}])
          f (ygg/fork! w {})]
      (put! (ygg/system (:world f) "kb") :m "m")
      (done! (:world f))
      (reset! none true)
      (is (= :merged (:status (ygg/merge! f {}))))
      (is (contains? (:head-errors (ygg/status f)) "kb"))
      (let [u (core/fork! w)]
        (is (= ::ygg/no-frozen-base (caught #(ygg/view u "kb")))
            "NEGATIVE: an engine fork read the version from before the merge")
        (done! u))
      (done! w))))

(deftest a-head-read-while-the-id-is-registered-again-keeps-its-registration
  (with-stores
    (let [kb (dh-system "kb")
          kb2 (dh-system "kb2")
          gate (atom false)
          fut (atom nil)
          interleaved (atom false)
          w* (promise)
          w (root [kb {:policy {:head
                                (fn [h]
                                  (when @gate
                                    (reset! gate false)
                                    ;; another thread registers the id again
                                    ;; while this head is read
                                    (let [hk (#'ygg/own-holder @w*)]
                                      (reset! fut (future (ygg/unregister! @w* "kb")
                                              ;; a head policy naming no version
                                                          (ygg/register! @w* kb2 {:id "kb" :policy {:head (constantly nil)}})))
                                      (reset! interleaved
                                              (eventually #(identical? kb2 (get-in @(#'ygg/entry hk) [:handles "kb"])) 10000))))
                                  {:snapshot (str (yp/snapshot-id h))})}}])
          _ (deliver w* w)
          p (ygg/plan (core/world-state w))
          _ (reset! gate true)
          a (ygg/write-planned! w p "kb" #(put! % :old "old"))]
      (is @interleaved "the registration ran while the head was read")
      (is (not= ::timeout (deref @fut 10000 ::timeout)))
      (core/swap-world! w ygg/commit (:commit a))
      (is (nil? (get-in (core/world-state w) [::ygg/systems "kb" :head]))
          "NEGATIVE: the first registration's head was recorded for the second")
      (done! w))))

(deftest a-plan-from-before-a-re-registration-is-refused
  (with-stores
    (let [kb (dh-system "kb")
          kb2 (dh-system "kb2")
          w (root [kb])
          p (ygg/plan (core/world-state w))
          called (atom false)]
      (ygg/unregister! w "kb")
      (ygg/register! w kb2 {:id "kb"})
      (is (= ::ygg/stale-plan (caught #(ygg/write-planned! w p "kb" (fn [h] (reset! called true) (put! h :x "x"))))))
      (is (false? @called) "NEGATIVE: the write ran")
      (is (nil? (val-in kb2 :x)))
      (done! w))))

(deftest a-first-write-racing-its-scopes-end-is-discarded-with-retries
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          sc* (promise)
          fails (atom 2)
          af (ygg/fork! w {:journal (fn [r]
                                      (when (:lazy? r)
                                        (case (:event r)
                                          ;; the scope ends while the lazy record is constructed
                                          :created (done! @sc*)
                                          ;; and its first discard fails
                                          :claimed (when (pos? (swap! fails dec))
                                                     (throw (ex-info "journal down" {})))
                                          nil)))})
          sc (ygg/scope! (core/fork! (:world af)))
          _ (deliver sc* sc)
          p (core/fork! sc {:owner w})
          called (atom false)]
      (is (= ::ygg/scope-ended (caught #(ygg/write! p "kb" (fn [h] (reset! called true) (put! h :x "x"))))))
      (is (false? @called))
      (is (eventually #(empty? (ygg/scope-leftovers)) 10000) "discarded after a retry")
      (is (zero? @fails) "NEGATIVE: the first discard did not fail, nothing was retried")
      (done! p)
      (ygg/discard! af {})
      (done! w))))

(deftest a-scope-retries-a-discard-whose-cleanup-failed
  (with-stores
    (let [kb (dh-system "kb")
          fails (atom 2)
          w (root [kb {:policy {:cleanup (fn [{:keys [handle]}]
                                           (when (pos? (swap! fails dec))
                                             (throw (ex-info "cleanup down" {})))
                                           (yp/discard! handle))}}])
          _ (ygg/sync-heads! w)
          sc (ygg/scope! (core/fork! w))
          p (core/fork! sc)]
      (put-via! p "kb" :x "x")
      (let [f (ygg/fork-of p)]
        (done! p sc)
        (is (eventually #(= :discarded (st f)) 10000) "discarded after the cleanup recovered")
        (is (zero? @fails) "NEGATIVE: the first cleanup did not fail, nothing was retried")
        (is (eventually #(empty? (ygg/scope-leftovers)) 5000)))
      (done! w))))

(deftest a-merge-and-an-adoption-record-the-parents-head
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          f (ygg/fork! w {})]
      (put! (ygg/system (:world f) "kb") :m "merged")
      (ygg/register! (:world f) (dh-system "late") {})
      (put! (ygg/system (:world f) "late") :l "adopted")
      (done! (:world f))
      (is (= :merged (:status (ygg/merge! f {}))))
      (let [u (core/fork! w)]
        (is (= "merged" (val-in (ygg/view u "kb") :m)) "an engine fork made after the merge sees it")
        (is (= "adopted" (val-in (ygg/view u "late") :l)) "and the adopted system")
        (done! u))
      (done! w))))

(deftest an-engine-fork-registers-and-forks-nothing
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          u (core/fork! w)
          v (core/fork! w)]
      (is (= ::ygg/lazy-world (caught #(ygg/register! u (dh-system "x") {}))))
      (is (= ::ygg/lazy-world (caught #(ygg/fork! u {}))))
      (put-via! v "kb" :v "v")
      (is (= ::ygg/lazy-world (caught #(ygg/register! v (dh-system "y") {}))) "nor once it branched")
      (is (= ::ygg/lazy-world (caught #(ygg/fork! v {}))))
      (done! u v w))))

(deftest a-failing-head-policy-fails-the-write
  (with-stores
    (let [kb (dh-system "kb")
          broken (atom false)
          w (root [kb {:policy {:head (fn [h]
                                        (when @broken (throw (ex-info "no head" {:type ::no-head})))
                                        {:snapshot (str (yp/snapshot-id h))})}}])]
      (reset! broken true)
      (is (= ::no-head (caught #(ygg/write! w "kb" (fn [h] (put! h :k "k")))))
          "NEGATIVE: the write looked recorded")
      (done! w))))

(deftest an-anchor-discarded-during-a-first-write-refuses-it
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          af* (promise)
          af (ygg/fork! w {:journal (fn [r]
                                      (when (and (:lazy? r) (= :created (:event r)))
                                        ;; the anchor is discarded while the lazy record is constructed
                                        (ygg/discard! @af* {})))})
          _ (deliver af* af)
          p (core/fork! (:world af) {:owner w})
          called (atom false)]
      (is (contains? #{::ygg/parent-ended ::ygg/parent-discarded}
                     (caught #(ygg/write! p "kb" (fn [h] (reset! called true) (put! h :x "x"))))))
      (is (false? @called) "NEGATIVE: the write ran")
      (is (= :discarded (st af)))
      (is (nil? (val-in kb :x)))
      (done! p w))))

(deftest a-scope-retries-a-discard-that-failed
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          fails (atom 2)
          af (ygg/fork! w {:journal (fn [r]
                                      (when (and (:lazy? r) (= :claimed (:event r))
                                                 (pos? (swap! fails dec)))
                                        (throw (ex-info "journal down" {}))))})
          sc (ygg/scope! (core/fork! (:world af)))
          p (core/fork! sc)]
      (put-via! p "kb" :x "x")
      (let [f (ygg/fork-of p)]
        (done! p sc)
        (is (eventually #(= :discarded (st f)) 10000) "discarded after the journal recovered")
        (is (empty? (ygg/scope-leftovers))))
      (ygg/discard! af {})
      (done! w))))

(defn- geschichte-origin
  "The exact version of a Geschichte workspace: a checkpoint origin."
  [h]
  (let [db @(ygs/connection h)]
    {:checkpoint {:version 1 :kind :datahike :commit (d/commit-id db)
                  :source {:store (get-in db [:config :store :id])
                           :repository (:geschichte.repo/id (gq/repository db))}}}))

(deftest geschichte-branches-at-a-siblings-checkpoint
  (with-stores
    (let [ws (gs-system "ws")
          w (root [ws {:policy {:head geschichte-origin}}])
          p (core/fork! w)]
      (ygg/write! p "ws" #(write! % "p.txt" "from-p"))
      (ygg/write! p "ws" #(write! % "dirty.txt" "uncommitted" false))
      (let [c (core/fork! p {:owner w})
            pf (ygg/fork-of p)]
        (done! p)
        (ygg/discard! pf {})
        (ygg/write! c "ws" #(write! % "c.txt" "from-c"))
        (let [h (ygg/system c "ws")]
          (is (= "from-p" (text-in h "p.txt")))
          (is (= "uncommitted" (text-in h "dirty.txt")) "the exact workspace, worktree included")
          (is (= "from-c" (text-in h "c.txt")))
          (is (= "base" (text-in h "base.txt"))))
        (is (nil? (text-in ws "p.txt")))
        (is (nil? (text-in ws "c.txt")))
        (done! c w)))))

(deftest a-scope-discards-the-lazy-branches-of-its-forks
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          s (ygg/scope! (core/fork! w))
          ps (vec (repeatedly 3 #(core/fork! s)))
          _ (put-via! (ps 0) "kb" :x "0")
          _ (put-via! (ps 1) "kb" :x "1")
          fs (keep ygg/fork-of ps)
          outside (core/fork! w)]
      (put-via! outside "kb" :x "outside")
      (is (= 2 (count fs)))
      (is (every? #(= :open (st %)) fs))
      (done! s)
      (testing "the scope's end discards the lazy branches made under it"
        (is (eventually #(every? (fn [f] (= :discarded (st f))) fs))))
      (testing "a lazy branch outside the scope stays"
        (is (= :open (st (ygg/fork-of outside)))))
      (done! outside w))))

(deftest an-engine-fork-of-an-inheriting-fork-branches-at-the-inherited-base
  (with-stores
    (let [kb (dh-system "kb") late (dh-system "late")
          w (root [kb])
          f (ygg/fork! w {})
          c (:world f)]
      (ygg/register! w late {})
      (put! late :a "a")
      (ygg/inherit! c "late")
      (put! late :b "after")
      (let [u (core/fork! c)]
        (testing "it reads at the base the fork inherited"
          (is (= ["a" nil] (map #(val-in (ygg/view u "late") %) [:a :b]))))
        (testing "its first write branches there, under the inheriting fork"
          (put-via! u "late" :u "u")
          (let [h (ygg/system u "late")]
            (is (= ["a" nil "u"] (map #(val-in h %) [:a :b :u])))
            (is (:lazy? (ygg/describe (ygg/fork-of u))))
            (is (= (core/world-id c) (:parent-world-id (ygg/describe (ygg/fork-of u)))))
            (is (nil? (val-in late :u)))
            (is (nil? (val-in (ygg/view c "late") :u)))))
        (done! u)
        (ygg/discard! f {})
        (done! w)))))

(deftest a-first-write-under-a-settled-anchor-does-not-land
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          af (ygg/fork! w {})
          p (core/fork! (:world af) {:owner w})
          called (atom false)]
      (ygg/discard! af {})
      (is (= :discarded (st af)))
      (let [r (caught #(ygg/write! p "kb" (fn [h] (reset! called true) (put! h :x "x"))))]
        (is (contains? #{::ygg/parent-ended ::ygg/fork-not-open ::ygg/no-managed-ancestor} r)
            (str "refused cleanly, got " (pr-str r))))
      (is (false? @called) "NEGATIVE: the write ran")
      (is (nil? (ygg/fork-of p)) "NEGATIVE: a record was admitted")
      (is (nil? (val-in kb :x)))
      (done! p w))))

(deftest a-first-write-after-its-scope-ended-does-not-land
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])
          _ (ygg/sync-heads! w)
          sc (ygg/scope! (core/fork! w))
          p (core/fork! sc {:owner w})
          called (atom false)]
      (done! sc)
      (is (= ::ygg/scope-ended
             (caught #(ygg/write! p "kb" (fn [h] (reset! called true) (put! h :x "x"))))))
      (is (false? @called) "NEGATIVE: the write ran")
      (is (nil? (ygg/fork-of p)) "NEGATIVE: a record outlives its scope")
      (is (nil? (val-in kb :x)))
      (done! p w))))
