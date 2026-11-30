(ns org.replikativ.spindel.v2.diagnostics-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.v2.core :as v2 :refer [task]]
            [org.replikativ.spindel.v2.diagnostics :as diag]
            [org.replikativ.spindel.v2.host :as hs]
            [org.replikativ.spindel.v2.lexical-cleanup-test :refer [with-turns]]
            [org.replikativ.spindel.v2.lifetime :as lt]
            [org.replikativ.spindel.v2.rows :as rw]
            [org.replikativ.spindel.v2.yggdrasil :as ygg])
  #?(:clj (:import [java.lang.ref ReferenceQueue WeakReference])))

(deftest ordinary-census-does-not-process-ingress
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:inline? false})
            ran? (atom false)
            initial {:worlds 1 :runs 0 :pins 0 :watches 0 :handles nil
                     :rows-by-kind nil :complete? false}]
        (v2/send-world! w #(reset! ran? true))
        (is (= initial (diag/census w)))
        (is (false? @ran?))
        (flush!)
        (is (true? @ran?))
        (v2/release-world! w)
        (flush! w)
        (is (= (assoc initial :worlds 0 :complete? true) (diag/census w)))))))

(defn- registered-counts [mode]
  (with-turns
    (fn [flush!]
      (let [w (v2/world {mode true :slice-ms nil})
            s (v2/signal w 0)
            d (v2/deferred w)
            t (binding [v2/*world* w] (task (v2/await d)))]
        (v2/pin! s)
        (v2/pin! s)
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
          (is (= snapshot (v2/host-call! w #(diag/census w))))
          (v2/unpin! s)
          (is (= 1 (:pins (diag/census w))) "a second pin on the same row is one entry")
          (v2/unpin! s)
          (v2/deliver! d :done)
          (flush!)
          (is (= [0 0] ((juxt :runs :pins) (diag/census w))))
          (is (= [1 1] ((juxt :runs :pins) snapshot)))
          (is (= 1 (:run row-kinds))))
        (hs/fence! t)
        (v2/release-world! w)
        (flush! w)))))

(deftest registered-counts-match-internal-census
  (doseq [mode [:verify-rows? :verify?]]
    (registered-counts mode)))

(deftest fork-inherits-verification-without-a-journal
  (with-turns
    (fn [flush!]
      (let [hook-calls (atom 0)
            w (v2/world {:verify-rows? true :hook (fn [& _] (swap! hook-calls inc))})
            s (v2/signal w 0)
            child (v2/fork! w)
            other (v2/world {:verify? true})
            journaled-child (v2/fork! other)]
        (is (= :census (v2/host-call! w
                                      #(try (diag/census child)
                                            (catch #?(:clj Exception :cljs :default) e
                                              (:spindel/invalid (ex-data e)))))))
        (is (= (assoc (diag/census w) :watches 0) (diag/census child)))
        (is (= 2 (:worlds (diag/census w))))
        (is (= 1 (:handles (diag/census child))))
        (let [child-source (v2/signal child 1)]
          (is (= {:scope 1 :source 2} (:rows-by-kind (diag/census child))))
          (is (= {:scope 1 :source 1} (:rows-by-kind (diag/census w))))
          (hs/fence! child-source))
        (doseq [world [w child]]
          (let [family (rw/g world rw/W-FAMILY)]
            (is (every? nil? [(rw/g world rw/W-LOG) (rw/g world rw/W-INTERN)
                              (rw/g world rw/W-HOOK) (:owner-events family) (:close-events family)]))))
        (is (zero? @hook-calls))
        (is (every? v2/logging? [other journaled-child]))
        (is (= {:scope 1} (:rows-by-kind (diag/census journaled-child))))
        (hs/fence! s)
        (doseq [world [child w journaled-child other]]
          (v2/release-world! world)
          (flush! world))
        (is (= {:worlds 0 :runs 0 :pins 0 :watches 0 :handles 0
                :rows-by-kind {:scope 1} :complete? true}
               (diag/census w)))))))

(deftest released-world-census-reports-pending-cleanup
  (with-turns
    (fn [flush!]
      (let [w (v2/world {:verify-rows? true})
            target (v2/fork! w)
            ack (atom nil)
            op (v2/cleanup-operation w target (fn [resolve _] (reset! ack resolve) nil))
            d (v2/deferred w)
            t (binding [v2/*world* w]
                (task (try (v2/await d)
                           (finally (v2/await-finalization op)))))]
        (flush!)
        (v2/release-world! w)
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
      (let [w (v2/world {:verify-rows? true :slice-ms nil})
            publication (atom nil)]
        (v2/install-handlers! w {:site #(reset! publication %)})
        (let [t (binding [v2/*world* w] (task (v2/savepoint :site 0)))]
          (flush! publication some?)
          (let [p @publication
                instance (v2/instantiate p)
                snapshot (diag/census instance)]
            (is (false? (v2/logging? instance)))
            (is (= 1 (:runs snapshot) (get-in snapshot [:rows-by-kind :run])))
            (v2/release-world! instance)
            (flush! instance)
            (is (:complete? (diag/census instance)))
            (is (false? (:complete? snapshot)))
            (v2/dispose! p))
          (v2/release-world! w)
          (flush! w)
          (hs/fence! t))))))

(deftest fork-handle-predicate-distinguishes-worlds-and-handles
  (let [w (v2/world)]
    (is (false? (ygg/fork-handle? w)))
    (is (false? (ygg/fork-handle? nil)))
    (is (false? (ygg/fork-handle? {:world w})))
    ;; Settlement itself is JVM-only. The predicate is portable.
    #?(:cljs (is (true? (ygg/fork-handle? (ygg/->Fork :fixture w (atom {}))))))
    (v2/release-world! w)))

#?(:clj
   (defn- weak-fixture [^ReferenceQueue queue]
     (let [w (v2/world {:verify-rows? true})
           payload (Object.)
           handle (v2/signal w payload)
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
