(ns org.replikativ.spindel.tests.stage-cljc-test
  "Stage transducers (`sp/map` … with one argument fewer, `sp/cat`,
   `sp/comp`) and the staged driver of `sp/sequence`, `sp/transduce` and
   `sp/into`, against clojure.core on both platforms."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.seq :as seq]))

(defn- now
  "The settled outcome of `h`; [:err message data] for an error."
  [h]
  #?(:clj (try (sp/value h 2000 ::timeout) (catch Exception e [:err (ex-message e) (ex-data e)]))
     :cljs (let [a (atom ::pending)]
             (sp/value-async h (fn [v err?] (reset! a (if err? [:err (ex-message v) (ex-data v)] v))))
             @a)))

(defn- in-world [f]
  (let [w (sp/world {:slice-ms 0})]
    (try (sp/with-world w (f)) (finally (sp/release-world! w)))))

(defn- odd-ten [x] (when (odd? x) (* 10 x)))
(defn- some-copies [x] (repeat (mod x 3) x))
(defn- small? [x] (< x 20))
(defn- even-index-sum [i x] (when (even? i) (+ i x)))

(def ^:private units
  "Stage/clojure.core twins from integers to integers."
  [[:inc #(sp/map inc) #(map inc)]
   [:even #(sp/filter even?) #(filter even?)]
   [:keep #(sp/keep odd-ten) #(keep odd-ten)]
   [:copies #(sp/mapcat some-copies) #(mapcat some-copies)]
   [:take3 #(sp/take 3) #(take 3)]
   [:take0 #(sp/take 0) #(take 0)]
   [:drop2 #(sp/drop 2) #(drop 2)]
   [:small #(sp/take-while small?) #(take-while small?)]
   [:halve #(sp/map (fn [x] (quot x 2))) #(map (fn [x] (quot x 2)))]
   [:dedupe #(sp/dedupe) #(dedupe)]
   [:pairs-cat #(sp/comp (sp/partition-all 2) sp/cat) #(comp (partition-all 2) cat)]
   [:triples-count #(sp/comp (sp/partition-all 3) (sp/map count)) #(comp (partition-all 3) (map count))]
   [:remove-even #(sp/remove even?) #(remove even?)]
   [:drop-odd #(sp/drop-while odd?) #(drop-while odd?)]
   [:nth2 #(sp/take-nth 2) #(take-nth 2)]
   [:sep0 #(sp/interpose 0) #(interpose 0)]
   [:plus-index #(sp/map-indexed +) #(map-indexed +)]
   [:even-index #(sp/keep-indexed even-index-sum) #(keep-indexed even-index-sum)]
   [:distinct #(sp/distinct) #(distinct)]
   [:runs-count #(sp/comp (sp/partition-by odd?) (sp/map count)) #(comp (partition-by odd?) (map count))]
   [:replace #(sp/replace {1 100 3 300}) #(replace {1 100 3 300})]])

(defn- compositions
  "Every unit and pair of units, and a fixed spread of longer chains."
  []
  (let [n (count units)]
    (concat (map vector (range n))
            (for [i (range n) j (range n)] [i j])
            (for [k (range 40)] (mapv #(mod (+ (* 7 k) (* 5 % k) %) n) (range (+ 3 (mod k 3))))))))

(defn- build [chain]
  [(map (comp first units) chain)
   (apply sp/comp (map #((nth (nth units %) 1)) chain))
   (apply comp (map #((nth (nth units %) 2)) chain))])

(defn- finite?
  "A chain that ends on an infinite source: its first stage takes."
  [labels]
  (#{:take3 :take0} (first labels)))

(deftest stages-agree-with-clojure-core
  (in-world
   #(doseq [chain (compositions)
            :let [[labels stage xf] (build chain)]
            coll (cond-> [[] [1 2 3 3 4 5 6 7 8 9 10 11] (vec (range 30))] (finite? labels) (conj (range)))
            :let [expected (into [] xf coll)
                  label (str labels " " (if (vector? coll) coll "(range)"))]]
      (is (= expected (into [] stage coll)) (str "host transducer " label))
      (is (= expected (now (sp/into [] stage coll))) (str "sp/into " label))
      (is (= expected (now (sp/into [] (sp/sequence stage coll)))) (str "sp/sequence " label)))))

(defn- recording
  "A reducing function that logs every call; reduced once the sum passes
   `limit`."
  [log limit]
  (fn
    ([] (swap! log conj [:init]) 0)
    ([acc] (swap! log conj [:complete acc]) acc)
    ([acc x] (swap! log conj [:step acc x])
             (let [acc (+ acc (if (vector? x) (count x) x))] (if (> acc limit) (reduced acc) acc)))))

(deftest transduce-matches-clojure-core-call-for-call
  (in-world
   #(doseq [chain (take 60 (compositions))
            limit [5 1000]
            source [identity sp/from-coll]
            :let [[labels stage xf] (build chain)
                  coll [1 2 3 3 4 5 6 7 8 9 10 11]
                  core-log (atom []) sp-log (atom []) host-log (atom [])
                  expected (transduce xf (recording core-log limit) coll)]]
      (is (= expected (now (sp/transduce stage (recording sp-log limit) (source coll)))) (str (vec labels)))
      (is (= @core-log @sp-log) (str (vec labels) " limit " limit))
      (is (= expected (transduce stage (recording host-log limit) coll)) (str "host " (vec labels)))
      (is (= @core-log @host-log) (str "host " (vec labels) " limit " limit)))))

(deftest staging-fixed-cases
  (in-world
   #(do
      (testing "a stop raised during a flush, then a later stage still flushes"
        (let [stage (sp/comp (sp/partition-all 2) sp/cat (sp/take 1) (sp/partition-all 3))
              xf (comp (partition-all 2) cat (take 1) (partition-all 3))
              core-log (atom []) sp-log (atom [])]
          (is (= [[7]] (into [] xf [7]) (now (sp/into [] stage [7]))))
          (is (= (transduce xf (recording core-log 0) [7]) (now (sp/transduce stage (recording sp-log 0) [7]))))
          (is (= @core-log @sp-log))))
      (testing "nil elements and a vector element against an expansion"
        (is (= [nil 1 nil] (now (sp/into [] (sp/map identity) [nil 1 nil]))))
        (is (= [1 nil 2 nil] (now (sp/into [] (sp/mapcat (fn [x] [x nil])) [1 2]))))
        (is (= [[1] [2]] (now (sp/into [] (sp/map vector) [1 2]))))
        (is (= [1 2] (now (sp/into [] (sp/mapcat vector) [1 2])))))
      (testing "an expansion is consumed one item at a time"
        (is (= [:x :x :x] (now (sp/into [] (sp/take 3 (sp/sequence (sp/mapcat (fn [_] (repeat :x))) [1])))))))
      (testing "the identity Stage and sequence without a Stage"
        (is (= [1 2] (now (sp/into [] (sp/comp) [1 2]))))
        (is (= [1 2] (now (sp/into [] (sp/sequence [1 2]))))))
      (testing "(sp/take 0) stops on its first input; an unready source is read once"
        (let [s (sp/stream)
              r (sp/task (sp/await (sp/into [] (sp/take 0) (sp/position s))))]
          (is (= ::pending #?(:clj (sp/value r 50 ::pending) :cljs (let [a (atom ::pending)] (sp/value-async r (fn [v _] (reset! a v))) @a))))
          (sp/append! s 1)
          (is (= [] (now r))))))))

(deftest only-stages-are-admitted
  (in-world
   #(let [calls (atom 0)
          counting (fn [rf] (swap! calls inc) rf)
          unsafe? (fn [f] (try (f) false
                               (catch #?(:clj Exception :cljs :default) e
                                 (= :org.replikativ.spindel.core/unsafe-transducer (:type (ex-data e))))))]
      (doseq [[label x] [["a user fn" counting] ["clojure.core/map" (map inc)] ["clojure.core/cat" cat]
                         ["completing" (completing +)] ["clojure.core/comp of Stages" (comp (sp/map inc) (sp/filter odd?))]]]
        (is (unsafe? (fn [] (sp/comp (sp/map inc) x))) (str label " in sp/comp"))
        (is (unsafe? (fn [] (sp/sequence x [1]))) (str label " in sp/sequence"))
        (is (unsafe? (fn [] (sp/transduce x + 0 [1]))) (str label " in sp/transduce"))
        (is (unsafe? (fn [] (sp/into [] x [1]))) (str label " in sp/into")))
      (is (zero? @calls) "refused before any user function runs")
      (is (= 6 (now (sp/transduce (sp/map inc) (completing +) 0 [0 1 2]))) "completing is a reducer")
      (is (= [2 4] (into [] (comp (sp/map inc) (sp/filter even?)) [1 2 3]))
          "for a clojure.core consumer a Stage is an ordinary transducer"))))

#?(:clj
   (deftest a-forked-sequence-keeps-its-own-stage-state
     (let [w (sp/world)]
       (try
         (let [s (sp/with-world w (sp/stream))
               q (sp/with-world w (sp/sequence (sp/take 2) (sp/position s)))]
           (doseq [x [1 2 3]] (sp/append! s x))
           (let [[v nx] (sp/value q 2000 ::timeout)
                 c (sp/fork! w)]
             (is (= 1 v))
             (is (= [2] (sp/with-world c (sp/value (sp/into [] (sp/in-world c nx)) 2000 ::timeout))) "the child")
             (is (= [2] (sp/with-world w (sp/value (sp/into [] nx) 2000 ::timeout))) "the parent")
             (sp/release-world! c)))
         (finally (sp/release-world! w))))))

(deftest an-edited-stage-is-an-op-or-refused
  ;; not a security boundary: a Stage is plain data, and admission checks only
  ;; that every op is a known name with its arguments
  (in-world
   #(let [refusal (fn [x] (try (sp/into [] x [0 0]) nil
                               (catch #?(:clj Exception :cljs :default) e
                                 [(:type (ex-data e)) (ex-message e)])))
          refused? (fn [x] (= :org.replikativ.spindel.core/unsafe-transducer (first (refusal x))))
          op (first #?(:clj (.-ops ^org.replikativ.spindel.seq.Stage (sp/take 2)) :cljs (.-ops ^seq/Stage (sp/take 2))))]
      (testing "an edit that is not an op is refused"
        (is (refused? (seq/->Stage [{:init (volatile! 0) :step (fn [v _] [v :one (vswap! v inc) false])
                                     :complete (fn [_] [:none nil])}])) "a hand-built descriptor")
        (is (refused? (seq/->Stage [(assoc op 0 :step)])) "an unknown name")
        (is (refused? (seq/->Stage [(conj op (fn [_ x] x))])) "an extra argument")
        (is (refused? (seq/->Stage [(pop op)])) "a missing argument")
        (is (refused? (seq/->Stage nil)))
        (is (refused? (seq/->Stage (list op))))
        (is (re-find #"not a known Stage op: :step" (second (refusal (seq/->Stage [[:step identity]])))) "the hint")
        (let [realized (atom 0)
              tag (map (fn [x] (swap! realized inc) x) [1 2])]
          (is (refused? (seq/->Stage [[tag]])) "a tag that is not a keyword")
          (is (= :org.replikativ.spindel.core/unsafe-transducer
                 (:type (try (sp/comp (seq/->Stage [[tag 1]])) nil
                             (catch #?(:clj Exception :cljs :default) e (ex-data e))))))
          (is (zero? @realized) "is neither looked up nor printed")))
      (testing "an edit that is an op is the op a constructor makes, its state per fold"
        (let [edited (seq/->Stage [(assoc op 1 1)])]
          (is (= (now (sp/into [] (sp/take 1) [5 6])) (now (sp/into [] edited [5 6]))))
          (is (= [5] (now (sp/into [] edited [5 6]))))
          (is (= [5] (into [] edited [5 6])) "and per host application"))
        (is (= [2 3] (now (sp/into [] (seq/->Stage [[:map inc]]) [1 2]))))))))

(deftest the-seed-is-an-arity-not-a-value
  (in-world
   #(let [seeds (atom 0)
          rf (fn ([] (swap! seeds inc) 0) ([acc] acc) ([acc x] (+ acc x)))
          ;; built at run time: no constant pooling can make it identical to a marker
          seed (keyword "org.replikativ.spindel.seq" "init")
          tag (fn ([acc] [:done acc]) ([acc x] (conj acc x)))]
      (is (thrown? #?(:clj Exception :cljs :default) (sp/transduce (map inc) rf [1])))
      (let [fold (sp/transduce (sp/map inc) rf [1 2])]
        (is (zero? @seeds) "(f) runs neither before admission nor before demand")
        (is (= 5 (now fold)))
        (is (= 1 @seeds)))
      (is (= (transduce (map inc) tag seed []) (now (sp/transduce (sp/map inc) tag seed [])))
          "an explicit seed equal to an internal keyword reaches the reducer")
      (is (= (transduce (map inc) tag :org.replikativ.spindel.seq/init [])
             (now (sp/transduce (sp/map inc) tag :org.replikativ.spindel.seq/init [])))))))

(deftest the-host-adapter-passes-the-accumulator-through
  (let [completed (atom nil)
        rf (fn ([acc] (reset! completed (reduced? acc)) (unreduced acc)) ([acc x] (+ acc x)))]
    (transduce (map identity) rf (reduced 7) [])
    (let [core @completed]
      (transduce (sp/map identity) rf (reduced 7) [])
      (is (= core @completed)))))

(deftest stateless-position-demand
  (in-world
   (fn []
     (let [seen (atom [])
           source (sp/aseq [i 0] (do (swap! seen conj i) [i (inc i)]))
           xf (sp/comp (sp/filter odd?) (sp/map inc) (sp/keep identity))
           rf (fn ([a] a) ([a x] (if (= x 4) (reduced (conj a x)) (conj a x))))
           result (sp/transduce xf rf [] source)]
       (is (= [2 4] (now result) (now result)))
       (is (= [0 1 2 3] @seen))
       (is (= [0 1 2 3] (now (sp/into [] (sp/take 4 source))) @seen)))
     (let [seed (reduced 7)
           rf (fn ([a] a) ([a x] [(identical? a seed) x]))]
       (is (= [true 1] (now (sp/transduce (sp/filter odd?) rf seed (sp/from-coll [0 1])))))
       (is (identical? seed (now (sp/transduce (sp/filter odd?) rf seed (sp/from-coll [0])))))))))
