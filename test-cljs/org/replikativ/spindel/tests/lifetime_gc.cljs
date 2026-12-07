(ns org.replikativ.spindel.tests.lifetime-gc
  "Run compiled Node artifact with --expose-gc. Real GC supplements finite tests."
  (:require [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.savepoint :as sp]))

(defn- until [label ready next]
  (letfn [(step [n]
            ;; Collect before dereferencing WeakRefs: deref keeps a surviving
            ;; target alive for the rest of this JavaScript job.
            (js/gc)
            (cond (ready) (do (println "PASS" label) (next))
                  (>= n 200) (do (println "FAIL" label) (js/process.exit 1))
                  :else (js/setTimeout #(step (inc n)) 10)))]
    ;; WeakRef keeps a newly observed target alive until the end of this job.
    (js/setTimeout #(step 0) 0)))

(defn- self-watches [w]
  (core/with-world w
    (let [a (core/atom :value) s (core/signal :value)]
      (add-watch a :self (fn [_ _ _ _] (meta a)))
      (add-watch s :self (fn [_ _ _ _] (core/handle? s)))
      [(hs/weak a) (hs/weak s)])))

(defn- watch-cycles [verify? next]
  (let [w (core/world {:verify? verify?}) refs (self-watches w)]
    (until (str "self-capturing watches, verify=" verify?)
           #(and (every? (comp nil? hs/deref-weak) refs)
                 (empty? (aget w rw/W-ATOMS))
                 (zero? (hs/msize (aget w rw/W-WATCHES))))
           #(do (core/release-world! w) (next)))))

(defn- fork-atoms [p]
  (core/with-world p
    (let [a (core/atom :a) b (core/atom :b)]
      {:refs [(hs/weak a) (hs/weak b)] :worlds [(core/fork! p) (core/fork! p)]})))

(defn- idle-forks [next]
  (let [p (core/world) {:keys [refs worlds]} (fork-atoms p)]
    (until "dead atoms pruned in idle forks"
           #(and (every? (comp nil? hs/deref-weak) refs)
                 (every? (fn [w] (empty? (aget w rw/W-ATOMS))) (cons p worlds)))
           #(do (doseq [w worlds] (core/release-world! w)) (core/release-world! p) (next)))))

(defn- foreign-world [p s]
  (let [c (core/fork! p)]
    (core/with-world c
      (task (add-watch s :foreign (fn [_ _ _ _]))))
    (hs/weak c)))

(defn- foreign-ownership [next]
  (let [p (core/world) s (core/with-world p (core/signal 0))
        wc (foreign-world p s)
        owner (:foreign-owner (aget (.-cell s) 2))]
    (assert (= 1 (hs/msize (:capsules owner))))
    (until "live invoking Handle releases dead foreign-world watches"
           #(and (nil? (hs/deref-weak wc))
                 (zero? (hs/msize (:capsules owner)))
                 (= 1 (hs/msize (:worlds (aget p rw/W-FAMILY)))))
           #(do (assert (core/handle? s)) (core/release-world! p) (next)))))

(defn- empty-tokens [w]
  (core/with-world w
    (dotimes [_ 1000] (core/signal 0))))

(defn- token-churn [next]
  (let [w (core/world)]
    (empty-tokens w)
    (until "empty source-token index has no churn history"
           #(zero? (hs/msize (aget w rw/W-WATCHES)))
           #(do (core/release-world! w) (next)))))

(defn- alias-fixture [w]
  (let [s (core/with-world w (core/signal 0))
        seen (atom [])]
    (add-watch s :k (fn [_ _ _ n] (swap! seen conj n)))
    {:alias (core/in-world w s) :original (hs/weak s) :seen seen}))

(defn- surviving-alias [next]
  (let [w (core/world {:verify? true}) {:keys [alias original seen]} (alias-fixture w)]
    (until "surviving alias preserves watches"
           #(nil? (hs/deref-weak original))
           #(do (reset! alias 1) (assert (= [1] @seen))
                (remove-watch alias :k) (core/release-world! w) (next)))))

(defn- isolated-child [p]
  (let [s (core/with-world p (core/signal :value))
        c (core/fork! p)]
    (add-watch s :self (fn [& _] (core/handle? s)))
    {:child c :alias (core/in-world c s) :parent-source (hs/weak s)}))

(defn- expect-value [handle expected next]
  (core/value-async handle
                    (fn [value failed?]
                      (assert (not failed?))
                      (assert (= expected value))
                      (js/setTimeout next 0))))

(defn- parent-isolation [next]
  (let [p (core/world) {:keys [child alias parent-source]} (isolated-child p)]
    (until "child alias does not retain parent watch cycle"
           #(nil? (hs/deref-weak parent-source))
           #(expect-value alias :value
                          (fn [] (core/release-world! child)
                            (core/release-world! p) (next))))))

(defn- neutral-fixture [p pinned?]
  (let [s (core/with-world p (core/signal :value))]
    (add-watch s :self (fn [& _] (core/handle? s)))
    (when pinned? (core/pin! s))
    {:ref (core/world-ref s) :source (hs/weak s)}))

(defn- neutral-reference [pinned? next]
  (let [p (core/world)
        {:keys [ref source]} (neutral-fixture p pinned?)
        finish #(do (core/release-world! p) (next))]
    (until (str "world-neutral reference releases source watch cycle, pinned=" pinned?)
           #(nil? (hs/deref-weak source))
           (fn []
             (let [alias (core/resolve-ref p ref)]
               (if pinned?
                 (expect-value alias :value finish)
                 (do (assert (= :org.replikativ.spindel.core/released
                                (:type (ex-data (try (core/value-async alias (fn [_ _])) nil
                                                     (catch :default e e))))))
                     (finish))))))))

(defn- static-vnode []
  (el/aside (el/span "static child")))

(defn- constant-placement [next]
  (let [ref (hs/weak (static-vnode))]
    (until "a hoisted placement releases an unreferenced vnode"
           #(nil? (hs/deref-weak ref))
           next)))

(defn- withdrawn-payload [op]
  (let [payload (js-obj)
        withdraw (core/observe-close! op (fn [_] (aset payload "called" true)))]
    (withdraw)
    [(hs/weak payload) withdraw]))

(defn- pending-withdrawal [next]
  (let [owner (core/world {:slice-ms 0}) child (core/fork! owner) native (core/fork! child)
        ack (atom nil)
        operation (engine/cleanup-operation child native (fn [ok _] (reset! ack ok) nil))
        held (core/with-world child (task (try nil (finally (core/await-finalization operation)))))
        op (core/close-world! owner child)
        [payload withdraw] (withdrawn-payload op)]
    (until "withdrawn callback is collected while physical close is pending"
           #(nil? (hs/deref-weak payload))
           #(do (assert (not (core/complete? child)))
                (withdraw)
                (core/observe-close! op (fn [report]
                                          (assert (= [] report))
                                          (hs/fence! held)
                                          (core/release-world! owner)
                                          (next)))
                (@ack nil)))))

(defn- terminal-observation [parent]
  (let [target (core/fork! parent)
        op (core/close-world! parent target)
        payload (js-obj)
        withdraw (core/observe-close! op (fn [_] (aset payload "called" true)))]
    {:target (hs/weak target) :payload (hs/weak payload) :op op :withdraw withdraw}))

(defn- detached-close [next]
  (let [parent (core/world)
        {:keys [target payload op withdraw]} (terminal-observation parent)]
    (until "terminal operation and withdrawal release target and callback"
           #(and (nil? (hs/deref-weak target)) (nil? (hs/deref-weak payload)))
           #(do (withdraw)
                (core/observe-close! op (fn [report] (assert (= [] report))))
                (core/release-world! parent)
                (next)))))

(defn- census-fixture []
  (let [w (core/world {:verify-rows? true})
        payload (js-obj)
        handle (core/signal w payload)
        reg (aget w rw/W-REG)
        row (hs/mget reg (second (hs/mkeys reg)))]
    [(diag/census w) (mapv hs/weak [w handle row payload])]))

(defn- detached-census [next]
  (let [[snapshot refs] (census-fixture)]
    (until "retained census releases world, handle, row and payload"
           #(every? (comp nil? hs/deref-weak) refs)
           #(do (assert (= {:scope 1 :source 1} (:rows-by-kind snapshot)))
                (next)))))

(defn- seeded-child [r s]
  (let [c (sp/fork-world! s r)]
    (sp/next-seed! s c ::k)
    (sp/release-world! s c)
    (hs/weak c)))

(defn- seed-counts-lifetime [next]
  ;; the counts' collection action holds only the counts and the world id:
  ;; nested in next-seed!'s call it shared a V8 context with the world
  (let [r (core/world) s (sp/open! r {:seed 1}) wc (seeded-child r s) counts (.-seed-counts s)]
    (until "next-seed! counts release their world"
           #(and (nil? (hs/deref-weak wc)) (empty? @counts))
           #(do ((sp/close-op s) identity identity) (core/release-world! r) (next)))))

(defn -main []
  (when-not (exists? js/gc) (throw (js/Error. "Run node with --expose-gc")))
  (let [done (fn [] (detached-census (fn [] (seed-counts-lifetime #(println "LIFETIME GC OK")))))
        constant (fn [] (constant-placement (fn [] (detached-close (fn [] (pending-withdrawal done))))))
        neutral (fn [] (neutral-reference false #(neutral-reference true constant)))
        isolated (fn [] (parent-isolation neutral))
        alias (fn [] (surviving-alias isolated))
        churn (fn [] (token-churn alias))
        foreign (fn [] (foreign-ownership churn))
        forks (fn [] (idle-forks foreign))]
    (watch-cycles false (fn [] (watch-cycles true forks)))))

(set! *main-cli-fn* -main)
