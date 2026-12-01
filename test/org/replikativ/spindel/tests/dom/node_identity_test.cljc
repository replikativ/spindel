(ns org.replikativ.spindel.tests.dom.node-identity-test
  "DOM node IDENTITY and ORDER — the two things a vdom must never get wrong.

   A SLOT is a position in the source (one child expression); a CHILD is a
   DOM node. A nil slot flattens to zero nodes, an ifor-each slot to many,
   so every write a commit makes must land at the CHILD index the slots
   before it flatten to. The mounted cases below insert, remove and replace
   siblings, fragment items and whole fragments next to nil slots and
   other fragments, and check the physical child list of the mock (which
   models `childNodes`) after each step: the index each write used, and
   that every sibling it did not touch is still the same node.

   A move must MOVE the node, not destroy and recreate it (see
   `v2.dom.browser`'s move-child!: `Element.moveBefore()` keeps an
   <iframe>'s browsing context, a <video>'s srcObject). The last test moves
   a child in both directions through each adapter, the browser adapter on
   jsdom included, and checks that the same node lands at the index asked
   for."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]
            #?@(:cljs [[org.replikativ.spindel.dom.browser :as browser]
                       ["jsdom" :refer [JSDOM]]])))

;; ---------------------------------------------------------------------------
;; The mounted tree
;;
;;   (el/section h1                  slot 0
;;               <mid>               slot 1: nil | p | aside
;;               <items fragment>    slot 2: keyed li (or em) per item
;;               <region>            slot 3: nil | a fragment | p | h2
;;               footer)             slot 4

(defn- root [mid items region ys]
  (spin (let [m (iv/get-new (track mid))
              xs (iv/get-new (track items))
              r (iv/get-new (track region))
              zs (iv/get-new (track ys))]
          (el/section
           (el/h1 "head")
           (when m (if (= m :p) (el/p "mid") (el/aside "mid")))
           (ifor-each :id xs (fn [{:keys [id tag]}]
                               (if (= tag :em) (el/em {:key id} id) (el/li {:key id} id))))
           (when-not (= r :none)
             (if (= r :frag)
               (ifor-each identity zs (fn [z] (el/b {:key z} z)))
               (if (= r :single) (el/p "single") (el/h2 "other"))))
           (el/footer "foot")))))

(defn- section [d] (first (mock/children d :container)))

(defn- label
  "[tag text] of an element child of the section."
  [d el]
  (let [nodes @(:nodes d)]
    [(:tag (get nodes el)) (some #(:text (get nodes %)) (mock/children d el))]))

(defn- children
  "The section's children: [[tag text] node] in DOM order."
  [d]
  (mapv (fn [el] [(label d el) el]) (mock/children d (section d))))

(defn- writes
  "The section's child-list writes since the last call: [op index]."
  [d]
  (let [[ops _] (reset-vals! (:log d) [])
        s (section d)]
    (into [] (comp (filter #(= s (:parent %)))
                   (filter #(#{:insert-child :remove-child :replace-child :move-child} (:op %)))
                   (map (fn [{:keys [op index from to]}] (if (= :move-child op) [op from to] [op index]))))
          ops)))

(defn- check-step
  "After a step: the section's labels in DOM order are `expected`, its
   writes `expected-writes`, and every child labelled in `kept` is the
   same node as in `before` (a map label -> node)."
  [d before expected expected-writes kept]
  (let [now (children d)
        by-label (into {} now)]
    (is (= expected (mapv first now)) "physical child order")
    (is (= expected-writes (writes d)) "child indices the writes used")
    (doseq [l kept]
      (is (= (get before l) (get by-label l)) (str (pr-str l) " is the same node")))
    by-label))

(deftest siblings-and-fragments-keep-their-physical-index
  (fx/each-world
   (fn [env]
     (let [d (:discharge (:mock env))
           mid (core/signal nil)
           items (core/signal [{:id "a"} {:id "b"}])
           region (core/signal :none)
           ys (core/signal ["x" "y"])
           {:keys [state] :as ctl} (fx/render! env (root mid items region ys))
           h1 [:h1 "head"] p [:p "mid"] aside [:aside "mid"] foot [:footer "foot"]
           li (fn [id] [:li id]) em (fn [id] [:em id]) b (fn [z] [:b z])
           s0 (into {} (children d))
           _ (writes d)]
       (is (= [h1 (li "a") (li "b") foot] (mapv first (children d))))
       (let [s1 (do (fx/write! env mid :p)
                    (testing "a sibling inserted into a nil slot"
                      (check-step d s0 [h1 p (li "a") (li "b") foot]
                                  [[:insert-child 1]]
                                  [h1 (li "a") (li "b") foot])))
             s2 (do (fx/write! env mid :aside)
                    (testing "a sibling replaced by an incompatible one"
                      (check-step d s1 [h1 aside (li "a") (li "b") foot]
                                  [[:replace-child 1]]
                                  [h1 (li "a") (li "b") foot])))
             s3 (do (fx/write! env items [{:id "c"} {:id "a"} {:id "b"}])
                    (testing "a fragment item inserted at the head, after a sibling"
                      (check-step d s2 [h1 aside (li "c") (li "a") (li "b") foot]
                                  [[:insert-child 2]]
                                  [h1 aside (li "a") (li "b") foot])))
             s4 (do (fx/write! env items [{:id "c"} {:id "a"} {:id "b" :tag :em}])
                    (testing "a fragment item replaced by an incompatible one"
                      (check-step d s3 [h1 aside (li "c") (li "a") (em "b") foot]
                                  [[:replace-child 4]]
                                  [h1 aside (li "c") (li "a") foot])))
             s5 (do (fx/write! env items [{:id "c"} {:id "b" :tag :em}])
                    (testing "a fragment item removed from the middle"
                      (check-step d s4 [h1 aside (li "c") (em "b") foot]
                                  [[:remove-child 3]]
                                  [h1 aside (li "c") (em "b") foot])))
             s6 (do (fx/write! env region :frag)
                    (testing "a fragment appearing after another fragment"
                      (check-step d s5 [h1 aside (li "c") (em "b") (b "x") (b "y") foot]
                                  [[:insert-child 4] [:insert-child 5]]
                                  [h1 aside (li "c") (em "b") foot])))
             s7 (do (fx/write! env region :single)
                    (testing "a fragment replaced by a single element"
                      (check-step d s6 [h1 aside (li "c") (em "b") [:p "single"] foot]
                                  [[:remove-child 5] [:remove-child 4] [:insert-child 4]]
                                  [h1 aside (li "c") (em "b") foot])))
             s8 (do (fx/write! env region :frag)
                    (testing "a single element replaced by a fragment"
                      (check-step d s7 [h1 aside (li "c") (em "b") (b "x") (b "y") foot]
                                  [[:remove-child 4] [:insert-child 4] [:insert-child 5]]
                                  [h1 aside (li "c") (em "b") foot])))
             s9 (do (fx/write! env mid nil)
                    (testing "a sibling removed into a nil slot, before fragments"
                      (check-step d s8 [h1 (li "c") (em "b") (b "x") (b "y") foot]
                                  [[:remove-child 1]]
                                  [h1 (li "c") (em "b") (b "x") (b "y") foot])))
             s10 (do (fx/write! env region :none)
                     (testing "a fragment removed after a nil slot and a fragment"
                       (check-step d s9 [h1 (li "c") (em "b") foot]
                                   [[:remove-child 4] [:remove-child 3]]
                                   [h1 (li "c") (em "b") foot])))
             s11 (do (fx/write! env region :single)
                     (fx/write! env region :other)
                     (testing "a single element after a nil slot and a fragment, replaced"
                       (check-step d s10 [h1 (li "c") (em "b") [:h2 "other"] foot]
                                   [[:insert-child 3] [:replace-child 3]]
                                   [h1 (li "c") (em "b") foot])))]
         (fx/write! env items [{:id "c"} {:id "b" :tag :em} {:id "d"}])
         (testing "a fragment item appended after a nil slot, before a sibling"
           (check-step d s11 [h1 (li "c") (em "b") (li "d") [:h2 "other"] foot]
                       [[:insert-child 3]]
                       [h1 (li "c") (em "b") [:h2 "other"] foot])))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

;; ---------------------------------------------------------------------------
;; move-child!: the same node lands at `to`, in both directions

(defn- check-moves
  "Moves every child of a 5-child parent to every other index through
   `discharge`; `fresh` makes [parent children-vector-fn nodes]."
  [discharge fresh]
  (doseq [from (range 5)
          to (range 5)
          :when (not= from to)]
    (let [[parent children nodes] (fresh)
          moved (nth nodes from)
          others (vec (concat (subvec nodes 0 from) (subvec nodes (inc from))))]
      (disch/move-child! discharge parent from to)
      (let [after (children)]
        (is (= 5 (count after)) (str "move " from " -> " to " keeps five children"))
        (is (identical? moved (nth after to))
            (str (if (< from to) "right" "left") " move " from " -> " to " lands the same node at " to))
        (is (every? true? (map identical? others (concat (subvec after 0 to) (subvec after (inc to)))))
            (str "move " from " -> " to " keeps the others in order"))))))

(deftest atomic-move-lands-at-the-requested-index
  (testing "the mock"
    (let [d (:discharge (mock/make-mock))]
      (check-moves d (fn []
                       (let [parent (gensym "parent")
                             nodes (mapv (fn [i] (let [el (disch/create-element! d {:tag :i :addr [::move i]})]
                                                   (disch/append-child! d parent el)
                                                   el))
                                         (range 5))]
                         [parent #(mock/children d parent) nodes])))))
  #?(:cljs
     (let [doc (.-document (.-window (JSDOM. "<!DOCTYPE html><html><body></body></html>")))
           d (browser/make-dom-discharge doc)
           fresh (fn [move-before?]
                   (fn []
                     (let [parent (.createElement doc "ul")]
                       (.appendChild (.-body doc) parent)
                       ;; jsdom has no moveBefore: with move-before? the parent
                       ;; gets one with its semantics (insertBefore of a node
                       ;; already in the list moves it, the reference chosen
                       ;; while the node is still present), so the adapter's
                       ;; atomic branch runs; without, its fallback does
                       (when move-before?
                         (set! (.-moveBefore parent) (fn [node ref] (.insertBefore parent node ref))))
                       (dotimes [i 5]
                         (let [li (.createElement doc "li")]
                           (set! (.-textContent li) (str i))
                           (.appendChild parent li)))
                       [parent #(vec (array-seq (.-childNodes parent))) (vec (array-seq (.-childNodes parent)))])))]
       (testing "the browser adapter, moveBefore"
         (check-moves d (fresh true)))
       (testing "the browser adapter, without moveBefore"
         (check-moves d (fresh false))))))
