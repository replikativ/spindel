(ns org.replikativ.spindel.tests.dom.unkeyed-children-test
  "Children without keys: the items of a `for` are identified by their
   position, the items of an `ifor-each` by its key fn, also when the item
   root carries no `:key`. Regression: the items of an unkeyed `for` shared
   one address, so every update of the first item was written to the last
   one's element (the first never changed after mount)."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- chip [t] (el/span {:class "c"} t))

(def ^:private steps [["b" "a"] ["q"] ["x" "y"] [] ["w" "x"] ["w"] []])

(defn- spans [ts] (mapv (fn [t] [:span {:class "c"} t]) ts))

(defn- expected-for [ts]
  [[:div {}
    (into [:p {:class "inline"}] (spans ts))
    (into [:p {:class "nested"}] (map (fn [t] [:span {:class "c"} [:i {} t]])) ts)
    (into [:p {:class "str"}] (spans ts))
    (-> [:p {:class "sibling"} [:span {:class "s"} "head"]] (into (spans ts)) (conj [:b {} (str (count ts))]))
    (into [:p {:class "helper"}] (spans ts))
    (into [:p {:class "when"}] (when (seq ts) (spans ts)))
    (into [:p {:class "let"}] (spans ts))]])

(deftest unkeyed-for-items-are-patched-by-position
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin
                 (let [ts (iv/get-new (track texts))]
                   (el/div
                    (el/p {:class "inline"} (for [t ts] (el/span {:class "c"} t)))
                    (el/p {:class "nested"} (for [t ts] (el/span {:class "c"} (el/i t))))
                    (el/p {:class "str"} (for [t ts] (el/span {:class "c"} (str t))))
                    (el/p {:class "sibling"} (el/span {:class "s"} "head") (for [t ts] (el/span {:class "c"} t)) (el/b (str (count ts))))
                    (el/p {:class "helper"} (for [t ts] (chip t)))
                    (el/p {:class "when"} (when (seq ts) (for [t ts] (el/span {:class "c"} t))))
                    (el/p {:class "let"} (let [n (count ts)] (for [i (range n)] (el/span {:class "c"} (nth ts i))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           first-span (fn [] (-> (mock/children discharge :container) first
                                 (->> (mock/children discharge)) first
                                 (->> (mock/children discharge)) first))]
       (is (= (expected-for ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (let [before (first-span)]
           (fx/write! env texts ts)
           (is (= (expected-for ts) (mock/dom discharge :container)) (str "after " ts))
           (when (and before (seq ts))
             (is (= before (first-span)) (str "the first item's element is patched in place, after " ts)))))
       (is (empty? (fx/violations)) "the items of a for have distinct addresses")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(deftest unkeyed-ifor-each-items-are-removed-and-emptied
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin (let [ts (iv/get-new (track texts))]
                        (el/div
                         (el/p {:class "nokey"} (ifor-each identity ts (fn [t] (el/span {:class "c"} t))))
                         (el/p {:class "nokey-nested"} (ifor-each identity ts (fn [t] (el/span {:class "c"} (el/i t))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           expected (fn [ts] [[:div {}
                               (into [:p {:class "nokey"}] (spans ts))
                               (into [:p {:class "nokey-nested"}] (map (fn [t] [:span {:class "c"} [:i {} t]])) ts)]])]
       (is (= (expected ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (fx/write! env texts ts)
         (is (= (expected ts) (mock/dom discharge :container)) (str "after " ts)))
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- shapes-expected [ts]
  (let [none (fn [cls] [:p {:class cls} "none"])
        items (fn [cls] (into [:p {:class cls}] (spans ts)))]
    [(into [:div {}]
           [[:p {:class "let-init"} (into [:span {:class "w"}] (spans ts))]
            (into [:p {:class "when-let"}] (when (seq ts) (spans ts)))
            (if (seq ts) (items "if-let") (none "if-let"))
            (into [:p {:class "when-some"}] (when (seq ts) (spans ts)))
            (if (seq ts) (items "if-some") (none "if-some"))
            (if (seq ts) (items "cond") (none "cond"))
            (if (seq ts) (items "case") (none "case"))])]))

(deftest unkeyed-for-in-control-shapes
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin
                 (let [ts (iv/get-new (track texts))]
                   (el/div
                    (el/p {:class "let-init"} (let [xs (for [t ts] (el/span {:class "c"} t))] (el/span {:class "w"} xs)))
                    (el/p {:class "when-let"} (when-let [_ (first ts)] (for [t ts] (el/span {:class "c"} t))))
                    (el/p {:class "if-let"} (if-let [_ (first ts)] (for [t ts] (el/span {:class "c"} t)) "none"))
                    (el/p {:class "when-some"} (when-some [_ (first ts)] (for [t ts] (el/span {:class "c"} t))))
                    (el/p {:class "if-some"} (if-some [_ (first ts)] (for [t ts] (el/span {:class "c"} t)) "none"))
                    (el/p {:class "cond"} (cond (empty? ts) "none" :else (for [t ts] (el/span {:class "c"} t))))
                    (el/p {:class "case"} (case (count ts) 0 "none" (for [t ts] (el/span {:class "c"} t)))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)]
       (is (= (shapes-expected ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (fx/write! env texts ts)
         (is (= (shapes-expected ts) (mock/dom discharge :container)) (str "after " ts)))
       (is (empty? (fx/violations)) "every shape places its for by position")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- keyed-expected [ts]
  [[:div {}
    (into [:p {:class "keyed"}] (spans ts))
    (-> [:p {:class "keyed-sib"}] (into (spans ts)) (conj [:span {:class "s"} "tail"]))]])

(deftest keyed-items-of-a-for
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a" "b"])
           root (spin
                 (let [ts (iv/get-new (track texts))]
                   (el/div
                    (el/p {:class "keyed"} (for [t ts] (el/span {:class "c" :key t} t)))
                    (el/p {:class "keyed-sib"} (for [t ts] (el/span {:class "c" :key t} t)) (el/span {:class "s"} "tail")))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           item-addrs (fn [] (mapv (fn [p] (mapv :addr (filter :key (:children p))))
                                   (:children (render/committed state))))
           first-els (fn [] (mapv #(first (mock/children discharge %))
                                  (mock/children discharge (first (mock/children discharge :container)))))]
       (is (= (keyed-expected ["a" "b"]) (mock/dom discharge :container)))
       (doseq [[prev ts] (partition 2 1 [["a" "b"] ["a" "c"] ["a"] ["b" "a"] ["b" "a" "d"] [] ["x" "y"]])]
         (let [addrs (item-addrs)
               els (first-els)
               keeps-first? (= (first prev) (first ts))]
           (fx/write! env texts ts)
           (is (= (keyed-expected ts) (mock/dom discharge :container)) (str "after " ts))
           (when (and keeps-first? (seq ts))
             (is (= (mapv first addrs) (mapv first (item-addrs)))
                 (str "a keyed item that keeps its position keeps its address, after " ts))
             (is (= els (first-els)) (str "and its element, after " ts)))))
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- rows [ts] (mapv (fn [t] (el/span {:class "c"} t)) ts))

(deftest eager-component-calls-are-placed-by-order
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin
                 (let [ts (iv/get-new (track texts))]
                   (el/div
                    (el/p {:class "mapv"} (mapv chip ts))
                    (el/p {:class "into"} (into [] (map chip) ts))
                    (el/p {:class "helper"} (rows ts))
                    (el/p {:class "do"} (do (chip "h") (chip (str (count ts))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           expected (fn [ts] [[:div {}
                               (into [:p {:class "mapv"}] (spans ts))
                               (into [:p {:class "into"}] (spans ts))
                               (into [:p {:class "helper"}] (spans ts))
                               [:p {:class "do"} [:span {:class "c"} (str (count ts))]]]])
           addrs (fn [] (mapv #(mapv :addr (:children %)) (:children (render/committed state))))
           first-span (fn [] (-> (mock/children discharge :container) first
                                 (->> (mock/children discharge)) first
                                 (->> (mock/children discharge)) first))]
       (is (= (expected ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (let [before (first-span)
               before-addrs (addrs)]
           (fx/write! env texts ts)
           (is (= (expected ts) (mock/dom discharge :container)) (str "after " ts))
           (when (and before (seq ts))
             (is (= before (first-span)) (str "the first root is patched in place, after " ts))
             (is (= (mapv first (pop before-addrs)) (mapv first (pop (addrs))))
                 (str "a rerun reads the same contexts, after " ts)))))
       (is (empty? (fx/violations)) "the roots of one eager call have distinct addresses")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- keyed-chip [t] (el/span {:class "c" :key t} t))

(deftest eager-keyed-roots-keep-their-addresses-in-any-order
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a" "b"])
           root (spin (let [ts (iv/get-new (track texts))]
                        (el/div (el/p (mapv keyed-chip ts)))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           by-key (atom {})
           record! (fn [] (doseq [c (-> (render/committed state) :children first :children)]
                            (swap! by-key update (:key c) (fnil conj #{}) (:addr c))))]
       (record!)
       (doseq [ts [["b"] ["b" "a"] ["c" "a" "b"] ["a"] []]]
         (fx/write! env texts ts)
         (is (= [[:div {} (into [:p {}] (spans ts))]] (mock/dom discharge :container)) (str "after " ts))
         (record!))
       (is (every? #(= 1 (count %)) (vals @by-key)) "a keyed root's address follows its key, not its order")
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- keyed-components [ks]
  (mapv #(core/with-key % (el/component (el/li (str %)))) ks))

(deftest components-under-with-key-keep-their-places
  (fx/each-world
   (fn [env]
     (let [ids (core/signal [1 2])
           root (spin (let [ks (iv/get-new (track ids))]
                        (el/div (el/ul (core/await-all (keyed-components ks))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           by-text (atom {})
           record! (fn [] (let [lis (-> (render/committed state) :children first :children)]
                            (is (= (count lis) (count (into #{} (map :addr) lis))) "distinct addresses")
                            (doseq [li lis]
                              (swap! by-text update (get-in li [:children 0 :content]) (fnil conj #{}) (:addr li)))))]
       (record!)
       (doseq [ks [[2 1] [2 3 1] [1] [3 1 2]]]
         (fx/write! env ids ks)
         (is (= [[:div {} (into [:ul {}] (map (fn [k] [:li {} (str k)])) ks)]] (mock/dom discharge :container))
             (str "after " ks))
         (record!))
       (is (every? #(= 1 (count %)) (vals @by-text)) "a keyed component keeps its address in any order")
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(deftest computations-in-placed-items-are-adopted
  ;; an item's slot is a scalar, so a computation that captures it is
  ;; adopted when the parent reruns: no rerun for an unchanged item
  (fx/each-world
   (fn [env]
     (let [xs (core/signal [1 2])
           tick (core/signal 0)
           runs (atom {})
           root (spin (let [v (iv/get-new (track xs))
                            t (iv/get-new (track tick))]
                        (el/div {:data-t t}
                                (el/ul (let [hs (for [x v] (spin (swap! runs update [:for x] (fnil inc 0))
                                                                 (el/li (str x))))]
                                         (core/await-all (vec hs))))
                                (el/ol (core/await-all (mapv #(core/with-key % (el/component (swap! runs update [:key %] (fnil inc 0))
                                                                                             (el/li (str %))))
                                                             v))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)]
       (fx/write! env tick 1)
       (fx/write! env tick 2)
       (is (= {[:for 1] 1 [:for 2] 1 [:key 1] 1 [:key 2] 1} @runs) "adopted, not rerun")
       (is (= [[:div {:data-t 2} [:ul {} [:li {} "1"] [:li {} "2"]] [:ol {} [:li {} "1"] [:li {} "2"]]]]
              (mock/dom discharge :container)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(defn- awaiting-chip [d t]
  (el/component (let [v (core/await d)] (el/span {:class "c"} (str t v)))))

(deftest eager-components-resume-at-their-place
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a" "b"])
           d (core/deferred)
           root (spin (let [ts (iv/get-new (track texts))]
                        (el/div (el/p (core/await-all (mapv #(awaiting-chip d %) ts))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           expected (fn [ts] [[:div {} (into [:p {}] (map (fn [t] [:span {:class "c"} (str t "!")])) ts)]])]
       (core/deliver! d "!")
       (fx/settle! env)
       (is (= (expected ["a" "b"]) (mock/dom discharge :container))
           "each component resumes at the context it was created with")
       (doseq [ts [["c" "b"] ["c" "b" "e"] ["c"] []]]
         (fx/write! env texts ts)
         (is (= (expected ts) (mock/dom discharge :container)) (str "after " ts)))
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))
