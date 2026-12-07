(ns org.replikativ.spindel.tests.unbound-cljs-test
  "Spec §5.0 on CLJS: a synchronous value or a constructing composite on a
   pending handle from a free caller either runs the creating item in an
   inline turn or refuses with nothing allocated: `::released` for a
   released home first, then `:not-synchronous` for a world that is not
   inline or a turn that misses the item. `router/start!` decides its
   initial write in one item of the signal's home before it installs its
   listener."
  (:require [cljs.test :refer-macros [deftest is testing async]]
            ["jsdom" :refer [JSDOM]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.dom.router :as router]))

(defn- outcome [f]
  (try [:ok (f)]
       (catch :default e
         (let [d (ex-data e)] [:threw [(keyword (name (:type d))) (:reason d)]]))))

(defn- next-id [w] (aget (rw/g w rw/W-NEXT) 0))

(defn- pending? [h] (nil? (aget (.-cell h) 0)))

(defn- queued-behind
  "(f) on inline world w with n trivial items queued ahead: with a budget of
   n the turn of what (f) submits runs only those items, so a creation in
   (f) stays pending."
  [w n f]
  (dotimes [_ n] (core/send-world! w (fn [] nil)))
  (f))

(def ^:private not-sync [:threw [:invalid :not-synchronous]])

(deftest a-composite-on-a-world-that-is-not-inline
  (let [w (core/world {:inline? false})
        h (core/stream w)
        n (next-id w)]
    (is (pending? h))
    (doseq [[op f] [[:map #(core/map inc h)]
                    [:merge #(core/merge h)]
                    [:parallel #(core/parallel h)]
                    [:position #(core/position h)]]]
      (testing (name op)
        (is (= not-sync (outcome f)))))
    (is (= n (next-id w)) "nothing allocated")
    (core/release-world! w)))

(deftest a-composite-whose-inline-turn-misses-the-creation
  ;; the creation's turn runs the item ahead; the composite's turn runs the
  ;; creation and misses the composite's own item. Nothing allocated: the
  ;; same ids as a bare host-call! that misses the same way.
  (let [run (fn [f]
              (let [w (core/world {:budget 1})
                    h (queued-behind w 1 #(core/stream w))
                    p (pending? h)
                    n (next-id w)
                    r (outcome #(f h))
                    d (- (next-id w) n)]
                (core/release-world! w)
                [p r d]))
        [p r d] (run #(core/map inc %))
        [_ r1 d1] (run #(core/host-call! (engine/anchor-world %) (fn [] nil)))]
    (is (true? p))
    (is (= not-sync r))
    (is (= not-sync r1))
    (is (= d1 d) "nothing allocated beyond the creation the turn ran")))

(deftest a-composite-whose-inline-turn-runs-the-creation
  ;; a budget of 2: the composite's turn runs the creation and its own item
  (let [w (core/world {:budget 2})
        h (queued-behind w 2 #(core/with-world w (core/from-coll [1 2])))]
    (is (pending? h))
    (let [[tag v] (outcome #(core/with-world w (core/map inc h)))]
      (is (= :ok tag))
      (is (not (pending? h)))
      (is (core/handle? v)))
    (core/release-world! w)))

(deftest a-released-home-is-released-before-not-synchronous
  ;; at a650ae31 the world that is not inline answered :not-synchronous
  ;; first
  (async done
         (let [w (core/world {:inline? false})]
           (core/release-world! w)
           (js/setTimeout
            (fn []
              (is (core/complete? w))
              (is (= [:threw [:released nil]] (outcome #(core/host-call! w (fn [] 1)))))
              (done))
            20))))

;; ---------------------------------------------------------------------------
;; router/start!

(defn- install-window!
  "A jsdom window as js/window whose addEventListener records popstate
   registrations: [added restore!]."
  []
  (let [dom (JSDOM. "<main></main>" #js {:url "https://app.test/about"})
        win (.-window dom)
        added (atom 0)
        add (.-addEventListener win)
        old (.-window js/globalThis)]
    (set! (.-addEventListener win)
          (fn [type handler]
            (when (= "popstate" type) (swap! added inc))
            (.call add win type handler)))
    (set! (.-window js/globalThis) win)
    [added #(set! (.-window js/globalThis) old)]))

(defn- with-window
  "Runs (f win added) with `install-window!`'s window, restored after."
  [f]
  (let [[added restore!] (install-window!)]
    (try (f (.-window js/globalThis) added) (finally (restore!)))))

(def ^:private routes [["/" :home] ["/about" :about]])

(defn- route
  "Calls (k route-name) with the router's current route."
  [r k]
  (core/value-async (:signal r) (fn [v _] (k (:name v)))))

(deftest start-on-a-pending-signal-of-an-inline-world
  ;; the turn binds the signal, writes the route, then the listener is
  ;; installed
  (async done
         (let [[added restore!] (install-window!)
               w (core/world {:budget 2})
               r (queued-behind w 2 #(router/router routes {:world w}))]
           (is (pending? (:signal r)))
           (let [stop! (router/start! r)]
             (is (= 1 @added))
             (route r (fn [n]
                        (is (= :about n))
                        ;; end outside the world's gate: the callback runs
                        ;; under it
                        (js/setTimeout (fn [] (stop!) (restore!) (core/release-world! w) (done)) 0)))))))

(deftest start-on-a-pending-signal-of-a-world-that-is-not-inline
  (with-window
    (fn [_ added]
      (let [w (core/world {:inline? false})
            r (router/router routes {:world w})]
        (is (pending? (:signal r)))
        (is (= not-sync (outcome #(router/start! r))))
        (is (zero? @added))
        (core/release-world! w)))))

(deftest start-behind-a-queued-release
  ;; T21 queued ahead of the write item, and a budget that reaches it: the
  ;; write is refused in its item and nothing is installed (a pin of the
  ;; r8 order: the decision precedes the listener).
  (with-window
    (fn [_ added]
      (let [w (core/world {:budget 3})
            r (router/router routes {:world w})]
        (is (not (pending? (:signal r))))
        (core/send-world! w (fn [] (core/release-world! w)))
        (is (= [:threw [:released nil]] (outcome #(router/start! r))))
        (is (zero? @added))))))

(deftest start-admits-its-operand-at-entry
  ;; checks 1-5 before the world's synchronous item
  (testing "a released router signal in a live world that is not inline: released (59a94eaa: :not-synchronous)"
    (with-window
      (fn [_ added]
        (let [w (core/world {:inline? false})
              r (router/router routes {:world w})]
          (core/release! (:signal r))
          (is (= [:threw [:released nil]] (outcome #(router/start! r))))
          (is (zero? @added))
          (core/release-world! w))))))

(deftest start-in-an-unrelated-body-is-lineage
  ;; a pending router signal of another family, from a body: the family
  ;; check comes first (59a94eaa: :unbound)
  (async done
         (let [[added restore!] (install-window!)
               w (core/world {:inline? false})
               b (core/world)
               r (router/router routes {:world w})
               t (core/with-world b (core/task (try (router/start! r) :started
                                                    (catch :default e (:reason (ex-data e))))))]
           (is (pending? (:signal r)))
           (core/value-async t (fn [v _]
                                 (is (= :lineage v))
                                 (is (zero? @added))
                                 (js/setTimeout (fn [] (restore!) (core/release-world! w) (core/release-world! b) (done)) 0))))))
