(ns org.replikativ.spindel.tests.diagnostics-test
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.tests.lexical-cleanup-test :refer [with-turns]]
            [org.replikativ.spindel.impl.lifetime :as lt]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.yggdrasil :as ygg]
            [yggdrasil.protocols :as yp])
  #?(:clj (:import [java.lang.ref ReferenceQueue WeakReference])))

(deftest ordinary-census-does-not-process-ingress
  (with-turns
    (fn [flush!]
      (let [w (core/world {:inline? false})
            ran? (atom false)
            initial {:worlds 1 :runs 0 :pins 0 :watches 0 :handles nil
                     :token-index {:cells 0 :listed 0 :versions 0}
                     :rows-by-kind nil :inherited-rows-by-kind nil :copies 0
                     :merge-bases 0 :saved-versions 0 :lineage-depth 0 :complete? false}]
        (core/send-world! w #(reset! ran? true))
        (is (= initial (diag/census w)))
        (is (false? @ran?))
        (flush!)
        (is (true? @ran?))
        (core/release-world! w)
        (flush! w)
        (is (= (assoc initial :worlds 0 :complete? true) (diag/census w)))))))

(defn- registered-counts [mode]
  (with-turns
    (fn [flush!]
      (let [w (core/world {mode true :slice-ms 0})
            s (core/signal w 0)
            d (core/deferred w)
            t (core/with-world w (task (core/await d)))]
        (core/pin! s)
        (core/pin! s)
        (flush!)
        (let [{:keys [worlds watch-index]} (lt/census (rw/g w rw/W-FAMILY) (rw/g w rw/W-WATCHES) nil)
              reg (rw/g w rw/W-REG)
              snapshot (diag/census w)
              row-kinds (:rows-by-kind snapshot)]
          (is (= [worlds 1 watch-index] ((juxt :worlds :pins :watches) snapshot)))
          (is (= 1 (:runs snapshot) (rw/g w rw/W-RUNS)))
          (is (= 3 (:handles snapshot)))
          (is (= (hs/msize reg) (reduce + (vals row-kinds))))
          (is (= (frequencies (map #(rw/g % rw/TYPE) (hs/mvals reg)))
                 (into {} (keep (fn [[kind tag]] (when-let [n (get row-kinds kind)] [tag n])))
                       {:scope rw/T-SCOPE :computation rw/T-COMP :task rw/T-TASK :run rw/T-RUN
                        :source rw/T-SOURCE :edge rw/T-EDGE :activation rw/T-ACT :resource rw/T-RES})))
          (is (every? #(or (nil? %) (number? %) (keyword? %) (boolean? %) (map? %))
                      (tree-seq map? vals snapshot))
              "the snapshot holds only plain values")
          (is (= snapshot (core/host-call! w #(diag/census w))))
          (core/unpin! s)
          (is (= 1 (:pins (diag/census w))) "a second pin on the same row is one entry")
          (core/unpin! s)
          (core/deliver! d :done)
          (flush!)
          (is (= [0 0] ((juxt :runs :pins) (diag/census w))))
          (is (= [1 1] ((juxt :runs :pins) snapshot)))
          (is (= 1 (:run row-kinds))))
        (hs/fence! t)
        (core/release-world! w)
        (flush! w)))))

(deftest registered-counts-match-internal-census
  (doseq [mode [:verify-rows? :verify?]]
    (registered-counts mode)))

(deftest fork-inherits-verification-without-a-journal
  (with-turns
    (fn [flush!]
      (let [hook-calls (atom 0)
            w (core/world {:verify-rows? true :hook (fn [& _] (swap! hook-calls inc))})
            s (core/signal w 0)
            child (core/fork! w)
            other (core/world {:verify? true})
            journaled-child (core/fork! other)]
        (is (= [:host-call :census] (core/host-call! w
                                                     #(try (diag/census child)
                                                           (catch #?(:clj Exception :cljs :default) e
                                                             ((juxt :reason :op) (ex-data e)))))))
        (let [row-keys [:worlds :runs :pins :rows-by-kind :copies :merge-bases :complete?]]
          (is (= (select-keys (diag/census w) row-keys) (select-keys (diag/census child) row-keys))))
        (is (= {:cells 0 :listed 0 :versions 0} (:token-index (diag/census child))))
        (is (= 2 (:worlds (diag/census w))))
        ;; fork = snapshot: the child inherited the source; its count is frozen
        ;; at the cut and not one of the child's generations
        (is (= 1 (:handles (diag/census w))))
        (is (= 0 (:handles (diag/census child))))
        (is (= {:source 1} (:inherited-rows-by-kind (diag/census child))))
        (is (= 1 (:lineage-depth (diag/census child))))
        (let [child-source (core/signal child 1)]
          (is (= {:scope 1 :source 2} (:rows-by-kind (diag/census child))))
          (is (= {:scope 1 :source 1} (:rows-by-kind (diag/census w))))
          (hs/fence! child-source))
        (doseq [world [w child]]
          (let [family (rw/g world rw/W-FAMILY)]
            (is (every? nil? [(rw/g world rw/W-LOG) (rw/g world rw/W-INTERN)
                              (rw/g world rw/W-HOOK) (:owner-events family) (:close-events family)]))))
        (is (zero? @hook-calls))
        (is (every? engine/logging? [other journaled-child]))
        (is (= {:scope 1} (:rows-by-kind (diag/census journaled-child))))
        (hs/fence! s)
        (doseq [world [child w journaled-child other]]
          (core/release-world! world)
          (flush! world))
        ;; the version index is pruned by a metadata job, asynchronously: only
        ;; its bound is fixed here
        (let [c (diag/census w)]
          (is (= {:worlds 0 :runs 0 :pins 0 :watches 0 :handles 0
                  :rows-by-kind {:scope 1} :complete? true}
                 (select-keys c [:worlds :runs :pins :watches :handles :rows-by-kind :complete?])))
          (is (<= (:listed (:token-index c)) (:versions (:token-index c)))))))))

(deftest released-world-census-reports-pending-cleanup
  (with-turns
    (fn [flush!]
      (let [w (core/world {:verify-rows? true})
            target (core/fork! w)
            ack (atom nil)
            op (engine/cleanup-operation w target (fn [resolve _] (reset! ack resolve) nil))
            d (core/deferred w)
            t (core/with-world w
                (task (try (core/await d)
                           (finally (core/await-finalization op)))))]
        (flush!)
        (core/release-world! w)
        (flush! ack some?)
        (let [pending (diag/census w)]
          (is (true? (rw/g w rw/W-RELEASED)))
          (is (false? (:complete? pending)))
          (is (= 1 (:runs pending) (get-in pending [:rows-by-kind :run])))
          (@ack :done)
          (flush! w)
          (is (= [true 0 {:scope 1}] ((juxt :complete? :runs :rows-by-kind) (diag/census w))))
          (is (= [false 1] ((juxt :complete? :runs) pending))))
        (hs/fence! t)))))

(deftest savepoint-instance-inherits-row-verification
  (with-turns
    (fn [flush!]
      (let [w (core/world {:verify-rows? true :slice-ms 0})
            publication (atom nil)]
        (core/install-handlers! w {:site #(reset! publication %)})
        (let [t (core/with-world w (task (core/savepoint :site 0)))]
          (flush! publication some?)
          (let [p @publication
                instance (core/instantiate p)
                snapshot (diag/census instance)]
            (is (false? (engine/logging? instance)))
            (is (= 1 (:runs snapshot) (get-in snapshot [:rows-by-kind :run])))
            (core/release-world! instance)
            (flush! instance)
            (is (:complete? (diag/census instance)))
            (is (false? (:complete? snapshot)))
            (core/dispose! p))
          (core/release-world! w)
          (flush! w)
          (hs/fence! t))))))

(deftest fork-handle-predicate-distinguishes-worlds-and-handles
  (let [w (core/world)]
    (is (false? (ygg/fork-handle? w)))
    (is (false? (ygg/fork-handle? nil)))
    (is (false? (ygg/fork-handle? {:world w})))
    ;; Settlement itself is JVM-only. The predicate is portable.
    #?(:cljs (is (true? (ygg/fork-handle? (ygg/->Fork :fixture w (atom {}))))))
    (core/release-world! w))
  (testing "a completed world with a registered system retires its holder"
    ;; completion runs the layer's lifecycle step (synchronously here); the
    ;; settlement wake is JVM-only, so on CLJS it must not stop the drop
    (with-turns
      (fn [flush!]
        (let [w (core/world)
              sys (reify
                    yp/Snapshotable
                    yp/Overlayable
                    yp/SystemIdentity
                    (system-id [_] "stub")
                    (system-type [_] :stub)
                    (capabilities [_] {:snapshot-overlay true}))]
          (ygg/register! w sys {})
          (let [hk (core/get-in-world w [::ygg/holder])]
            (is (contains? @@#'ygg/holders hk))
            (ygg/set-executor! (fn [f] (f) nil))
            (try
              (core/release-world! w)
              (flush! w)
              (is (not (contains? @@#'ygg/holders hk)) "the holder is dropped")
              (finally
                (ygg/set-executor! #?(:clj (fn [f] (future-call f) nil)
                                      :cljs (fn [f] (js/setTimeout f 0) nil)))))))))))

#?(:clj
   (defn- weak-fixture [^ReferenceQueue queue]
     (let [w (core/world {:verify-rows? true})
           payload (Object.)
           handle (core/signal w payload)
           source-id (second (hs/mkeys (rw/g w rw/W-REG)))
           row (hs/mget (rw/g w rw/W-REG) source-id)]
       [(diag/census w) (mapv #(WeakReference. % queue) [w handle row payload])])))

#?(:clj
   (deftest retained-census-does-not-keep-engine-objects-alive
     (let [queue (ReferenceQueue.)
           [snapshot refs] (weak-fixture queue)
           deadline (+ (System/nanoTime) 5000000000)]
       (loop [remaining (count refs)]
         (when (and (pos? remaining) (< (System/nanoTime) deadline))
           (System/gc)
           (recur (if (.remove queue 25) (dec remaining) remaining))))
       (is (every? #(nil? (.get ^WeakReference %)) refs))
       (is (= {:scope 1 :source 1} (:rows-by-kind snapshot))))))
