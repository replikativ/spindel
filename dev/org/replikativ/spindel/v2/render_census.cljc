(ns org.replikativ.spindel.v2.render-census
  "P11 render/unmount census on JVM and Node. From the repository root:
   clojure -M:bench -m org.replikativ.spindel.v2.render-census
   clojure -M:bench -m cljs.main -t node -O advanced -d target/p11/out -o target/p11/census.js -c org.replikativ.spindel.v2.render-census
   node --expose-gc target/p11/census.js   (requires jsdom from npm ci)"
  (:require [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.rows :as rw]
            [org.replikativ.spindel.v2.host :as host]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.render :as render]
            #?(:clj [org.replikativ.spindel.v2.verify :as verify])
            #?(:clj [org.replikativ.spindel.v2.dom.mock :as mock]
               :cljs [org.replikativ.spindel.v2.dom.browser :as browser])))

(defn- fixture []
  #?(:clj [:container (:discharge (mock/make-mock))]
     :cljs (let [JSDOM (aget (js/require "jsdom") "JSDOM")
                 doc (.-document (.-window (JSDOM. "<main></main>")))]
             [(.-firstElementChild (.-body doc)) (browser/make-dom-discharge doc)])))

(defn- cycle! [w source container discharge i]
  (binding [v2/*world* w]
    (let [root (spin (el/div {:ref (fn [_] (fn [] nil))}
                             (str (iv/get-new (track source)))))
          {:keys [state unmount!]} (render/render! container root discharge)]
      #?(:clj (render/await-revision state 1 5000))
      (v2/write! source i)
      #?(:clj (render/await-revision state 2 5000))
      (when-not (and (= 2 (render/revision state))
                     (= (str i) #?(:clj (last (first (mock/dom discharge container)))
                                   :cljs (.-textContent container))))
        (throw (ex-info "missing update before unmount" {:cycle i})))
      (unmount!)
      (when-not (and (render/clean? state)
                     (empty? @(:elements discharge))
                     #?(:clj (and (empty? (mock/children discharge container))
                                  (every? zero? (vals (mock/live-state discharge))))
                        :cljs (nil? (.-firstChild container))))
        (throw (ex-info "incomplete teardown" {:cycle i})))
      ;; MockDischarge deliberately records operations. Keep only the current cycle.
      #?(:clj (reset! (:log discharge) [])))))

(defn- observation [w i]
  (v2/call-in! w
               (fn []
                 {:cycles i
                  :rows (frequencies (map #(aget ^objects % rw/TYPE)
                                          (host/mvals (aget ^objects w rw/W-REG))))
                  :heap #?(:clj (.getUsed (.getHeapMemoryUsage (java.lang.management.ManagementFactory/getMemoryMXBean)))
                           :cljs (aget (.memoryUsage js/process) "heapUsed"))})))

(defn- check! [w i baseline]
  (let [sample (observation w i)
        total (reduce + (vals (:rows sample)))]
    (println (pr-str sample))
    (when (and baseline (> (abs (- total baseline)) 2))
      (throw (ex-info "row count outside cycle-10 tolerance" {:sample sample :baseline baseline})))
    (or baseline total)))

#?(:cljs
   (defn- settle! [n done]
     (js/gc)
     (js/setTimeout (fn [] (if (= 1 n) (done) (settle! (dec n) done))) 25)))

#?(:cljs
   (defn- check-kept-child! [container discharge]
     ;; A production world has no row registry. Hold the child and controller
     ;; across GC, as in the JVM M4 regression, and witness the actual vnode.
     (let [w (v2/world {:slice-ms nil})
           child (atom nil)
           [ctl weak] (binding [v2/*world* w]
                        (let [root (spin (let [h (spin (el/span "child"))]
                                           (reset! child h)
                                           (let [vn (v2/await h)] (el/div vn))))
                              ctl (render/render! container root discharge)
                              weak (js/WeakRef. (render/committed (:state ctl)))]
                          ((:unmount! ctl))
                          [ctl weak]))]
       (settle! 4 (fn []
                   (when-not (and @child (render/clean? (:state ctl)) (nil? (.deref weak)))
                     (throw (ex-info "held child retained its parent's vnode" {})))
                   (println "held-child vnode collected")
                   (v2/release-world! w)
                   (.close (.-defaultView (.-ownerDocument container))))))))

(defn -main [& _]
  (let [w (v2/world {:verify? true :slice-ms nil})
        ;; Verification's full replay log intentionally holds the workload history.
        ;; Keep its row registry for the census, with recording switched off.
        _ (aset ^objects w rw/W-LOG nil)
        source (v2/signal w 0)
        [container discharge] (fixture)
        run! (fn [from to] (doseq [i (range (inc from) (inc to))]
                             (cycle! w source container discharge i)))
        points [10 1000 10000 50000 100000]]
    #?(:clj
       (try
         (loop [from 0 [to & more] points baseline nil]
           (run! from to)
           (verify/gc-settle! w)
           (let [base (check! w to baseline)]
             (when more (recur to more base))))
         (finally (v2/release-world! w)))
       :cljs
       (letfn [(sample! [to more baseline]
                 (let [base (check! w to baseline)]
                   (if more
                     (step to more base)
                     (do (v2/release-world! w)
                         (check-kept-child! container discharge)))))
               (step [from [to & more :as remaining] baseline]
                 ;; FinalizationRegistry callbacks only run between JS turns.
                 (let [end (min to (+ from 250))]
                   (run! from end)
                   (if (= end to)
                     (settle! 4 #(sample! to more baseline))
                     (js/setImmediate #(step end remaining baseline)))))]
         (step 0 points nil)))))

#?(:cljs (set! *main-cli-fn* -main))
