(ns org.replikativ.spindel.v2.dom.port-regression-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.dom.core :as dom]
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.dom.fragment :as frag]
            [org.replikativ.spindel.incremental.deltaable :as d]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.core :as v2 :refer [await spin track]]
            [org.replikativ.spindel.v2.dom.addressing :as addr]
            [org.replikativ.spindel.v2.dom.cache :as cache]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.v2.dom.mock :as mock]
            [org.replikativ.spindel.v2.dom.render :as render]
            [org.replikativ.spindel.v2.dom.render-fixture :as fx]
            [org.replikativ.spindel.v2.incremental :as inc]))

(deftest a-live-keyed-cache-survives-sibling-removal
  (fx/each-world
   (fn [env]
     (let [show? (v2/signal true)
           ids (v2/signal ["a" "b"])
           root (spin (el/main (when (iv/get-new (track show?)) (el/span "sibling"))
                               (el/ul (ifor-each identity (track ids) (fn [id] (el/li id))))))
           {:keys [state] :as ctl} (fx/render! env root)
           store (render/store state)
           fragment (-> (render/committed state) :children second :slots first :value)
           before (cache/get-keyed-cache store (:addr fragment))]
       (is (= ["a" "b"] (:order before)))
       (fx/write! env show? false)
       (is (= before (cache/get-keyed-cache store (:addr fragment))))
       (fx/write! env ids ["b" "a"])
       (is (= ["b" "a"] (:order (cache/get-keyed-cache store (:addr fragment)))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(deftest root-swaps-retire-addresses-and-call-legacy-refs-with-nil
  (fx/each-world
   (fn [env]
     (let [branch (v2/signal true)
           calls (atom [])
           ref (fn [node] (swap! calls conj node) nil)
           root (spin (if (iv/get-new (track branch))
                        (el/main {:ref ref} (el/p "loading"))
                        (el/aside {:ref ref} (el/p "loaded"))))
           {:keys [state] :as ctl} (fx/render! env root)
           store (render/store state)
           {:keys [discharge elements]} (:mock env)
           sizes (mapv count (vals @store))]
       (doseq [show? (take 10 (cycle [false true]))]
         (let [old (:addr (render/committed state))]
           (fx/write! env branch show?)
           (let [address (:addr (render/committed state))]
             (is (not= old address))
             (is (nil? (disch/get-element discharge old)))
             (is (= (disch/get-element discharge address) (peek @calls)))
             (is (nil? (peek (pop @calls))))
             (is (= 2 (count @elements)))
             (is (= sizes (mapv count (vals @store)))))))
       (is (= 21 (count @calls)))
       (fx/unmount! env ctl)
       (is (nil? (peek @calls)))
       (is (empty? (fx/leftovers env state)))))))

(deftest component-local-state-and-addresses-survive-reactive-await
  (fx/each-world
   (fn [env]
     (let [input (v2/signal 1)
           local-handle (atom nil)
           root-context (atom nil)
           component (fn [x]
                       (el/component
                        (let [local (v2/signal 41)
                              n (iv/get-new (track local))]
                          (reset! local-handle local)
                          (el/section (el/nav (el/span "Menu"))
                                      (el/p (str x ":" n))))))
           root (spin (let [x (iv/get-new (track input))]
                        (reset! root-context (addr/current))
                        (el/main (await (component x)))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge elements]} (:mock env)
           before @elements]
       (is (= [nil nil] @root-context))
       (is (= [[:main {} [:section {} [:nav {} [:span {} "Menu"]] [:p {} "1:41"]]]]
              (mock/dom discharge :container)))
       (fx/write! env @local-handle 42)
       (is (= before @elements))
       (is (= [[:main {} [:section {} [:nav {} [:span {} "Menu"]] [:p {} "1:42"]]]]
              (mock/dom discharge :container)))
       (fx/write! env input 2)
       (is (= [nil nil] @root-context))
       (is (= before @elements) "every shared address still resolves to its first node")
       (is (= "2:42" (get-in (mock/dom discharge :container) [0 2 3 2])))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(deftest addressed-keyed-fragments-keep-the-shared-value-contract
  (let [items [(el/li {:key :one} "One") (el/li {:key :two} "Two")]
        deltas [{:delta :add :path [1] :value (second items)}]
        fragment (frag/keyed-fragment items)
        d (:discharge (mock/make-mock))]
    (is (frag/keyed-fragment? fragment))
    (is (= items @fragment (frag/fragment-items fragment)))
    (is (nil? (frag/fragment-deltas fragment)))
    (is (= deltas (frag/fragment-deltas (frag/keyed-fragment items deltas))))
    (doseq [node (disch/render-initial! d fragment)]
      (disch/append-child! d :container node))
    (is (= [[:li {} "One"] [:li {} "Two"]] (mock/dom d :container)))))

(deftest low-level-discharge-partial-attachment-delivers-only-attached-refs
  (let [events (atom [])
        {:keys [discharge log]} (disch/make-mock-discharge)
        rec (fn [label] (fn [node] (when node (swap! events conj label))))
        first-item (dom/make-vnode :li {:ref (rec :first)}
                                   [(dom/make-vnode :i {:ref (rec :first-leaf)})])
        second-item (dom/make-vnode :li {:ref (rec :second)}
                                    [(dom/make-vnode :i {:ref (rec :second-leaf)})
                                     (dom/make-vnode :b {:data-boom "x"})])]
    (set-validator! log (fn [entries] (not= :data-boom (:attr (peek entries)))))
    (is (thrown? #?(:clj Exception :cljs :default)
                 (disch/with-mount-effects
                   (fn []
                     (disch/apply-child-delta! discharge :list
                                               {:delta :add-fragment :path [0]
                                                :value [first-item second-item]})))))
    (is (= [:first-leaf :first] @events))
    (is (= 1 (count (filter #(= :insert-child (:op %)) @log))))))

(deftest compatible-ref-updates-keep-the-first-setup-until-unmount
  (fx/each-world
   (fn [env]
     (let [s (v2/signal 0)
           events (atom [])
           root (spin (let [n (iv/get-new (track s))]
                        (el/div (el/span {:data-n n
                                          :ref (fn [node] (swap! events conj [n node]) nil)}))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           node (second (first @events))]
       (is (some? node))
       (doseq [n (range 1 51)] (fx/write! env s n))
       (is (= [[0 node]] @events))
       (is (= 50 (:data-n (mock/attrs-of discharge node))))
       (fx/unmount! env ctl)
       (is (= [[0 node] [0 nil]] @events))
       (is (empty? (fx/leftovers env state)))))))

(deftest recorded-vector-edits-are-visible-in-render-track
  (fx/each-world
   (fn [env]
     (let [items (v2/signal [])
           seen (atom nil)
           a {:id "a"} b {:id "b" :done true} c {:id "c"} e {:id "e" :done true}
           root (spin (let [interval (track items)]
                        (reset! seen interval)
                        (el/ul (ifor-each :id interval
                                          (fn [row] (el/li (or (:label row) (:id row))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           edit! (fn [f & args] (fx/call! env #(apply inc/swap! items f args)))
           ops (fn [] (mapv (juxt :delta :path :old-value) (iv/get-deltas @seen)))]
       (is (empty? (iv/get-deltas @seen)))
       (edit! conj a)
       (is (= [[:add [0] nil]] (ops)))
       (edit! conj b)
       (is (= [[:add [1] nil]] (ops)))
       (edit! assoc 0 (assoc a :label "updated"))
       (is (= [[:update [0] a]] (ops)))
       (edit! d/remove-at 1)
       (is (= [[:remove [1] b]] (ops)))
       (edit! conj b c e)
       (edit! #(d/filter-vec (complement :done) %))
       (is (= #{b e} (set (map :old-value (iv/get-deltas @seen)))))
       (is (= [:remove :remove] (mapv :delta (iv/get-deltas @seen))))
       (is (= 7 (render/revision state)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))
