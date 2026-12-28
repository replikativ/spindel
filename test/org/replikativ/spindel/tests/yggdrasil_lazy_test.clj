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

(deftest a-body-writes-through-offload
  (with-stores
    (let [kb (dh-system "kb")
          w (root [kb])]
      (ygg/sync-heads! w)
      (let [u (core/fork! w)
            r (core/with-world u
                (core/value
                 (task
                  (let [me (core/current-world)]
                    (core/offload #(do (put-via! me "kb" :k "from-body") :ok))
                    [(caught #(ygg/system me "kb"))
                     (core/offload #(val-in (ygg/view me "kb") :k))]))
                 10000 ::timeout))]
        (is (= [::ygg/not-host "from-body"] r))
        (let [c (core/fork! u)]
          (is (= "from-body" (val-in (ygg/view c "kb") :k)) "a fork made after the write sees it")
          (done! c))
        (done! u w)))))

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
