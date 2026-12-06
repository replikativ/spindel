(ns org.replikativ.spindel.tests.world-boundary-matrix-test
  "The world boundary (§8.1 handle lineage, Z#74): every operation that takes
   a handle, a reference or a second world, used from a body or from the
   host, with (a) a handle or world of another family whose world and row
   IDs collide with the target's, and (b) a handle of the same family that
   the target world did not inherit. Each case asserts the refusal, that
   neither world changed, and that no callback ran while another world was
   processed."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.rows :as rw]))

(defn- row [h] (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0))
(defn- rid [h] (aget ^objects (row h) rw/ID))

(defn- refusal [e]
  (if (instance? clojure.lang.ExceptionInfo e)
    (or (:reason (ex-data e)) :refused)
    [:threw (class e)]))

(defn- outcome [f]
  (let [p (future (try (let [v (f)] (if (boolean? v) v :accepted))
                       (catch Throwable e (refusal e))))]
    (deref p 3000 :timeout)))

(defmacro ^:private in-body [w form]
  `(core/with-world ~w
     (core/value (task (try (let [v# ~form] (if (boolean? v#) v# :accepted))
                            (catch Throwable e# (refusal e#))))
                 3000 :timeout)))

(defn- populate
  "The same sources and tasks in `w`, in the same order: in two fresh roots
   their rows get the same IDs."
  [w]
  (core/with-world w
    (let [s (core/signal :s0)
          d (core/deferred)
          m (core/mailbox)
          sem (core/semaphore 1)
          st (core/stream)
          c (spin (iv/get-new (track s)))
          k (task (core/await (core/deferred)))]
      {:s s :d d :m m :sem sem :st st :c c :k k})))

(defn- observe-all!
  "Observes every observable handle of world `w`; a callback that runs while
   another world is processed is recorded in `wrong`."
  [w hs wrong]
  (doseq [k [:s :c]]
    (core/observe! (hs k) (fn [_ _] (when-not (identical? w (core/processing-world))
                                      (swap! wrong conj [k (some-> (core/processing-world) core/world-id)]))))))

(defn- snapshot
  "The observable state of `hs` and the owner of its signal's row: still a
   world of its own family (a fork of it restamps it with a newer epoch of
   that world, never another family's)."
  [hs]
  {:s (core/value (:s hs) 1000 :timeout)
   :c (core/value (:c hs) 1000 :timeout)
   :d (core/value (:d hs) 20 :pending)
   :sem (core/permits (:sem hs))
   :owner (let [e (rw/stamp (row (:s hs)))]
            [(rw/epoch-world e) (rw/epoch-family e)])})

(defn- body-cases
  "Operations of a body of the target world on handles `h` it may not use."
  [target h]
  (array-map
   :write!        #(in-body target (core/write! (:s h) :x))
   :reset!        #(in-body target (reset! (:s h) :x))
   :swap!         #(in-body target (swap! (:s h) (constantly :x)))
   :deliver!      #(in-body target (core/deliver! (:d h) 1))
   :invoke        #(in-body target ((:d h) 1))
   :post!         #(in-body target (core/post! (:m h) 1))
   :release-permit!  #(in-body target (core/release-permit! (:sem h)))
   :permits       #(in-body target (core/permits (:sem h)))
   :append!       #(in-body target (core/append! (:st h) 1))
   :close!        #(in-body target (core/close! (:st h)))
   :observe!      #(in-body target (core/observe! (:s h) (fn [_ _])))
   :value-async   #(in-body target (core/value-async (:c h) (fn [_ _])))
   :pin!          #(in-body target (core/pin! (:c h)))
   :unpin!        #(in-body target (core/unpin! (:c h)))
   :release!      #(in-body target (core/release! (:s h)))
   :rerun!        #(in-body target (core/rerun! (:c h)))
   :cancel-task!  #(in-body target (core/cancel-task! (:k h)))
   :fork-local?   #(in-body target (core/fork-local? (:k h)))
   :detach!       #(in-body target (engine/detach-to! (:k h) (engine/root-scope target)))
   :add-watch     #(in-body target (add-watch (:s h) ::w (fn [& _])))
   :remove-watch  #(in-body target (remove-watch (:s h) ::w))
   :get-watches   #(in-body target (.getWatches ^clojure.lang.IRef (:s h)))
   :await         #(in-body target (core/await (:c h)))
   :await-all     #(in-body target (core/await-all [(:c h)]))
   :await-any     #(in-body target (core/await-any [(:c h)]))
   :track         #(in-body target (track (:s h)))
   :take!         #(in-body target (core/take! (:m h)))
   :acquire!      #(in-body target (core/acquire! (:sem h)))))

(defn- host-handle-cases
  "Host operations that name the target world and a handle it may not use."
  [target h]
  (array-map
   :in-world      #(outcome (fn [] (core/in-world target (:s h))))
   :resolve-ref   #(outcome (fn [] (core/resolve-ref target (core/world-ref (:s h)))))
   :host-item     #(outcome (fn [] (core/host-call! target (fn [] (engine/row-of (:s h))))))))

(def ^:private command-refusals
  "§4.4: within one family a command decides a handle outside the world's
   lineage (the fork-cut relation) in its item: refused, status false (a
   stamped `:lineage` diagnostic). reset!, which cannot return a status,
   throws the refusal it observed. A handle of another family throws at
   the call."
  {:write! false :deliver! false :invoke false :post! false
   :release-permit! false :append! false :close! false :rerun! false :detach! false})

(defn- check-isolated [label run expected before-a before-b a-hs b-hs wrong]
  (testing (name label)
    (is (= expected (run)) "refused")
    (is (= before-a (snapshot a-hs)) "the handle's world is unchanged")
    (is (= before-b (snapshot b-hs)) "the target world is unchanged")
    (is (empty? @wrong) "no callback ran under another world's gate")))

(deftest another-family-with-colliding-ids
  (let [a (core/world) b (core/world)
        ha (populate a) hb (populate b)
        wrong (atom [])]
    (observe-all! a ha wrong)
    (observe-all! b hb wrong)
    (is (= (core/world-id a) (core/world-id b)) "the fixture: colliding world ids")
    (is (= (map rid (vals ha)) (map rid (vals hb))) "the fixture: colliding row ids")
    (let [before-a (snapshot ha) before-b (snapshot hb)]
      (doseq [[label run] (concat (body-cases b ha) (host-handle-cases b ha))]
        (check-isolated label run :lineage before-a before-b ha hb wrong))
      (testing "two-world host operations"
        (doseq [[label run expected]
                [[:merge! #(let [c (core/fork! a {:mergeable? true})]
                             (core/write! (core/in-world c (:s ha)) :merged)
                             (core/seal! c)
                             (core/merge! b c)) :lineage]
                 [:transfer! #(core/transfer! (core/fork! a) b) :lineage]
                 [:fork!-owner #(core/fork! a {:owner b}) :lineage]
                 [:close-world! #(core/close-world! b (core/fork! a)) :close-world]
                 [:cleanup-operation #(engine/cleanup-operation b (core/fork! a) (fn [_ _])) :cleanup-operation]
                 ;; a refused item (logged), as every detach! refusal: status false
                 [:detach!-scope #(engine/detach-to! (:k ha) (engine/root-scope b)) false]
                 [:descendant? #(core/descendant? (core/fork! a) b) false]]]
          (check-isolated label #(outcome run) expected before-a before-b ha hb wrong))))))

(deftest a-row-the-world-did-not-inherit
  (let [r (core/world)
        left (core/fork! r)
        hl (populate left)                  ; made in left after the fork: right never inherited them
        right (core/fork! r)
        hr (populate right)
        wrong (atom [])]
    (observe-all! left hl wrong)
    (observe-all! right hr wrong)
    (let [before-l (snapshot hl) before-r (snapshot hr)]
      (doseq [[label run] (concat (body-cases right hl) (host-handle-cases right hl))]
        (check-isolated label run (get command-refusals label :lineage) before-l before-r hl hr wrong))
      (testing "two-world host operations within the family"
        (doseq [[label run expected]
                [[:merge!-non-parent-above-the-child
                  #(let [c (core/fork! left {:mergeable? true})
                         above (core/fork! r)]      ; after c: first in the gate order is c
                     (core/write! (core/in-world c (:s hl)) :merged)
                     (core/seal! c)
                     (core/merge! above c)) false]
                 [:merge!-non-parent #(let [c (core/fork! left {:mergeable? true})]
                                        (core/write! (core/in-world c (:s hl)) :merged)
                                        (core/seal! c)
                                        (core/merge! right c)) false]
                 [:close-world!-not-owned #(core/close-world! right (core/fork! left)) :close-world]
                 [:cleanup-operation-not-owned #(engine/cleanup-operation right (core/fork! left) (fn [_ _])) :cleanup-operation]
                 [:descendant?-sibling #(core/descendant? left right) false]]]
          (check-isolated label #(outcome run) expected before-l before-r hl hr wrong))))))
