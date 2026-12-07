;; Keyed creation (spec §5.2 Z#82, Z#83, phase-d design §1.13): oracle log samples 75-79 and 81-83. Keys are absent from the
;; model (ids are item inputs), so the replay shows each chosen id is a legal item; the shape checks in
;; oracle_test.clj (`keyed-sample-shapes`) pin the key -> id mapping.
;;
;; 75  w: keyed children reversed, then one inserted, then one removed. The parent tracks the item list and
;;     awaits one keyed computation per item. The reverse names only existing ids; the insert creates one fresh
;;     child; the removed key's child is released at the parent's T12.
;; 76  w: keyed tasks with a vanished key. One keyed task per item, parked on a mailbox take; the parent
;;     completes. The write drops key 2: its task stays in the adoption basis until the parent's T12 cancels it.
;; 77  root, child: a fork family reordering independently. The root's parent has three keyed children; a host
;;     fork; the child reverses its list, then the root rotates its own. Each world readopts by key in its copy.
;; 78  w: a resume between keyed creations plus a duplicate (site, K). One site and one key in a loop: two
;;     creations before a track (n = 0, 1) and one after (n = 2). The write re-enters at the track: the counts
;;     continue from the kept prefix, so the suffix child is readopted.
;; 79  w: repeated interrupted reruns with fresh keys. Each run creates a child under the key of the tracked value
;;     and parks on an empty mailbox (no completion). Each cut replaces the adoption basis with the previous run's
;;     child only.
;; 81  w: creations rejected at the ordinal limit change nothing (sol's review of #359). The count of a creation
;;     site is seeded at 2^20 in the running run (test-only access to R-ORD); the next creation there throws
;;     :too-many-creations, the body catches it and continues: in a task with a task-owned computation, and in a
;;     computation with a body source (site -1). No item, effect index, id or row comes from the rejection.
;; 82  w: a restart from the body readopts keyed prefix creations (T11). A list creates a positional child, a keyed
;;     task and one keyed child per key; each child tracks `sel`; the list awaits them all. A write to `sel` changes
;;     children 1 and 3: child 1's edge at the group await (no continuation) restarts the list from its body. The
;;     restart names every kept creation's id (no fresh id), each once in the basis.
;; 83  w: a rejected prefix predecessor (Z#83). A list creates a keyed task that captures a fresh vector in every
;;     run, then a keyed child that tracks `sel`, and awaits the child. A write to `sel` restarts the list from its
;;     body; the task's captures differ, so the creation rejects its predecessor: `[:reject r t1]` moves t1 to the
;;     adoption basis before the spawn of t2, and the list's completion cancels t1.
;;
;; From the repository root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -Sdeps '{:paths ["src" "test"]}' -M -i formal/test/spindel/oracle/gen/samples-keyed.clj
;; Generated logs are registered in oracle_test.clj (`keyed-specs`).
(ns samples-keyed
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [spin task track await await-all take!]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- in [w g] (core/with-world w (g)))
(defn- created
  "The ids named by `w`'s accepted creations: `:create-comp` (the id at index 2) or `:spawn` (index 3)."
  [w tag]
  (mapv #(nth (:item %) (if (= :spawn tag) 3 2)) (gs/entries (verify/log w) tag true)))

(defn finish! [n w acc]
  (core/release-world! w)
  (assert (true? (core/await-complete w 2000 :timeout)) "the world completes")
  (prn (dump! (str dir "log-sample-" n "-w.edn") (verify/log w)))
  (prn :sample n :divergences @acc))

(defn keyed-parent [items]
  (spin (let [xs (iv/get-new (track items))
              hs (loop [xs xs acc []]
                   (if-let [x (first xs)]
                     (recur (rest xs) (conj acc (core/with-key x (spin (* 10 x)))))
                     acc))]
          (await-all hs))))

;; 75
(let [acc (atom []) w (vworld acc)
      [items c] (in w #(let [items (core/signal [1 2 3])] [items (keyed-parent items)]))]
  (core/observe! c (fn [_ _]))
  (doseq [xs [[3 2 1] [3 4 2 1] [3 4 1]]]
    (core/write! items xs)
    (assert (= (mapv #(* 10 %) xs) (core/value c 2000 :timeout))))
  (gs/expect! (= 4 (count (distinct (created w :create-comp)))) "75: reorders readopt; only the insert creates a fresh child")
  (gs/expect-agrees! acc "75")
  (finish! 75 w acc))

;; 76
(let [acc (atom []) w (vworld acc)
      [items c] (in w #(let [items (core/signal [1 2])
                             mb (core/mailbox)]
                         [items (spin (let [xs (iv/get-new (track items))]
                                        (loop [xs xs n 0]
                                          (if-let [x (first xs)]
                                            (do (core/with-key x (task (take! mb) x))
                                                (recur (rest xs) (inc n)))
                                            n))))]))]
  (core/observe! c (fn [_ _]))
  (core/write! items [1])
  (assert (= 1 (core/value c 2000 :timeout)))
  (let [ks (created w :spawn)]
    (gs/expect! (and (= 3 (count ks)) (= 2 (count (distinct ks)))) "76: the rerun readopts key 1's task, key 2's is not spawned again"))
  (gs/expect-agrees! acc "76")
  (finish! 76 w acc))

;; 77
(let [acc (atom []) w (vworld acc)
      [items c] (in w #(let [items (core/signal [1 2 3])] [items (keyed-parent items)]))]
  (core/observe! c (fn [_ _]))
  (assert (= [10 20 30] (core/value c 2000 :timeout)))
  (let [child (core/fork! w)
        cc (core/in-world child c)]
    (core/observe! cc (fn [_ _]))
    (core/write! (core/in-world child items) [3 2 1])
    (assert (= [30 20 10] (core/value cc 2000 :timeout)))
    (core/write! items [2 3 1])
    (assert (= [20 30 10] (core/value c 2000 :timeout)))
    (core/release-world! child)
    (assert (true? (core/await-complete child 2000 :timeout)) "the child completes")
    (core/release-world! w)
    (assert (true? (core/await-complete w 2000 :timeout)) "the world completes")
    (gs/expect-item! (verify/log child) :write "77: the child reorders its own copy")
    (gs/expect! (and (seq (created child :create-comp)) (every? (set (created w :create-comp)) (created child :create-comp)))
                "77: the child readopts the inherited children by key (no fresh id)")
    (gs/expect! (= 3 (count (distinct (created w :create-comp)))) "77: the root readopts its children by key")
    (gs/expect-agrees! acc "77")
    (prn (dump! (str dir "log-sample-77-root.edn") (verify/log w)))
    (prn (dump! (str dir "log-sample-77-child.edn") (verify/log child)))
    (prn :sample 77 :divergences @acc)))

;; 78
(let [acc (atom []) w (vworld acc)
      [mid c] (in w #(let [mid (core/signal 0)]
                       [mid (spin (loop [i 0 acc []]
                                    (if (= i 3)
                                      (await-all acc)
                                      (do (when (= i 2) (track mid))
                                          (recur (inc i) (conj acc (core/with-key :k (spin i))))))))]))]
  (core/observe! c (fn [_ _]))
  (assert (= [0 1 2] (core/value c 2000 :timeout)))
  (core/write! mid 1)
  (assert (= [0 1 2] (core/value c 2000 :timeout)))
  (let [ks (created w :create-comp)]
    (gs/expect! (and (= 4 (count ks)) (= 3 (count (distinct ks)))) "78: the resumed run readopts the suffix child"))
  (gs/expect-agrees! acc "78")
  (finish! 78 w acc))

;; 79
(let [acc (atom []) w (vworld acc)
      [s c] (in w #(let [s (core/signal 0)
                         mb (core/mailbox)]
                     [s (spin (let [v (iv/get-new (track s))]
                                (core/with-key [:gen v] (spin v))
                                (take! mb)))]))]
  (core/observe! c (fn [_ _]))
  (doseq [v [1 2 3 4]] (core/write! s v))
  (let [ks (created w :create-comp)]
    (gs/expect! (and (= 5 (count ks)) (apply distinct? ks)) "79: each rerun creates a fresh keyed child"))
  (gs/expect-agrees! acc "79")
  (finish! 79 w acc))

;; 81
(defn- reject-at-limit
  "Inside a body: one creation with `make` (whose creation key is `(key-of h)`) gives its site; with the
   site's count seeded at 2^20 the next one is rejected, and caught."
  [make key-of]
  (let [site (Math/floorDiv (long (key-of (make))) 1048576)]
    (hs/mput! (aget ^objects (#'impl/processing-run*) rw/R-ORD) site 1048576)
    (try (make) :created (catch Exception e (:reason (ex-data e))))))
(defn- frame-key [h] (peek (aget ^objects (impl/row-of h) rw/C-FRAME)))
(defn- row-key [h] (aget ^objects (impl/row-of h) rw/KEY))
(let [acc (atom []) w (vworld acc)
      [t c] (in w #(vector (task (let [r (reject-at-limit (fn [] (spin nil)) frame-key)]
                                   [r (await (spin :after))]))
                           (spin (let [r (reject-at-limit (fn [] (core/signal 0)) row-key)]
                                   [r (await (spin :after))]))))]
  (core/observe! c (fn [_ _]))
  (assert (= [:too-many-creations :after] (core/value t 2000 :timeout)))
  (assert (= [:too-many-creations :after] (core/value c 2000 :timeout)))
  (gs/expect-agrees! acc "81")
  (finish! 81 w acc))

;; 82
(let [acc (atom []) w (vworld acc)
      [sel c] (in w #(let [sel (core/signal 1)
                           never (core/deferred)]
                       [sel (spin (let [p (spin :p)
                                        t (core/with-key :t (task (await never)))
                                        hs (loop [xs [1 2 3] acc []]
                                             (if-let [x (first xs)]
                                               (recur (rest xs)
                                                      (conj acc (core/with-key x (spin (= x (iv/get-new (track sel)))))))
                                               acc))]
                                    t
                                    (await-all (into [p] hs))))]))]
  (core/observe! c (fn [_ _]))
  (assert (= [:p true false false] (core/value c 2000 :timeout)))
  (core/write! sel 3)
  (assert (= [:p false false true] (core/value c 2000 :timeout)))
  (let [ks (created w :create-comp) ts (created w :spawn)]
    (gs/expect! (and (= 8 (count ks)) (= 4 (count (distinct ks))) (= 1 (count (distinct ts))))
                "82: the restart names every kept creation's id (no fresh id)"))
  (gs/expect-agrees! acc "82")
  (finish! 82 w acc))

;; 83
(let [acc (atom []) w (vworld acc)
      [sel c] (in w #(let [sel (core/signal 1)
                           never (core/deferred)]
                       [sel (spin (let [cfg (vector 1)
                                        t (core/with-key :t (task (count cfg) (await never)))
                                        i (core/with-key :i (spin (iv/get-new (track sel))))]
                                    t
                                    (await-all [i])))]))]
  (core/observe! c (fn [_ _]))
  (assert (= [1] (core/value c 2000 :timeout)))
  (core/write! sel 2)
  (assert (= [2] (core/value c 2000 :timeout)))
  (let [is (mapv :item (verify/log w))
        at (fn [p] (keep-indexed (fn [i x] (when (p x) i)) is))]
    (gs/expect! (let [rs (at #(= :reject (first %))) t2 (second (at #(= :spawn (first %))))]
                  (and (= 1 (count rs)) t2 (< (first rs) t2)))
                "83: [:reject r t1] precedes the spawn of t2"))
  (gs/expect-agrees! acc "83")
  (finish! 83 w acc))
