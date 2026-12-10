(ns org.replikativ.spindel.tests.savepoint-envelope-test
  "B6 (0.2 API cut §5), on both platforms: a savepoint's address travels
   beside its payload. A raw publication carries it as `(:address pub)`, a
   session savepoint as `:savepoint/address`, and with no matching handler
   the effect evaluates to the payload itself, outside a session and
   inside one, also for a payload that looks like the old envelope. A
   registered effect's op is one of the frozen vocabulary; the
   three-element savepoint op publishes with address nil, any other op
   settles `::invalid :effect` in the body."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is async]])
            [org.replikativ.spindel.core :as core :refer [task spin track await]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.savepoint :as savepoint]
            #?(:clj [org.replikativ.spindel.compiler :as compiler])
            #?(:clj [org.replikativ.spindel.testing.verify :as verify]))
  #?(:cljs (:require-macros [org.replikativ.spindel.tests.savepoint-envelope-test :refer [prepared-via-macro]])))

(def ^:private lookalike
  "A payload shaped like the envelope the address used to travel in."
  {::savepoint/payload 1 ::savepoint/address 2})

(core/defeffect ask3 [[site payload] _] [:savepoint site payload])

(core/defeffect ask4 [[site payload id] ctx]
  (savepoint/publish-op site payload (savepoint/address id ctx)))

(core/defeffect returns [[op] _] op)

(core/defeffect prepared-site [[mode x y] ctx]
  (if (= mode :error)
    [:error (ex-info "prepared error" (:prepared ctx))]
    [:value [x y (select-keys ctx [:effect :site :path :prepared])]]))

#?(:clj
   (compiler/register-effect-preparer!
    `prepared-site
    (fn [{:keys [effect site form]}]
      (when (#{:compile :error} (second form))
        {:effect effect :site site :literal 'unbound-in-the-caller}))))

#?(:clj
   (defmacro prepared-via-macro [x y]
     (with-meta `(prepared-site :compile ~x ~y) (meta &form))))

(defn- settle-all
  "Calls `(k results)` with the settled values of `hs`, in order
   (`[:err ex-data]` for an error)."
  [hs k]
  (let [one (fn [h k]
              #?(:clj (k (try (core/value h 5000 ::timeout)
                              (catch Exception e [:err (ex-data e)])))
                 :cljs (core/value-async h (fn [v err?] (k (if err? [:err (ex-data v)] v))))))]
    ((fn step [hs acc]
       (if-let [h (first hs)]
         (one h #(step (rest hs) (conj acc %)))
         (k acc)))
     hs [])))

(defn- eventually
  "Calls `(k (pred))` once `pred` holds, or with false after 5 s."
  [pred k]
  #?(:clj (let [deadline (+ (System/nanoTime) 5000000000)]
            (loop [] (cond (pred) (k true)
                           (> (System/nanoTime) deadline) (k false)
                           :else (do (Thread/sleep 5) (recur)))))
     :cljs (let [deadline (+ (js/Date.now) 5000)]
             ((fn poll [] (cond (pred) (k true)
                                (> (js/Date.now) deadline) (k false)
                                :else (js/setTimeout poll 5)))))))

(defn- in-world
  "Runs `(f w done)` with a fresh world `w`; the test ends at `(done)`.
   JVM: a checked world (Rule R compared after every commit)."
  [f]
  #?(:clj (let [acc (atom [])
                w (core/world {:verify? true :hook (verify/checking-hook acc)})
                p (promise)]
            (try (f w #(deliver p true))
                 (is (true? (deref p 10000 false)) "the test completes")
                 (finally (core/release-world! w)))
            (is (empty? @acc) (str "Rule R divergences: " (vec (take 3 @acc)))))
     :cljs (async done
                  (let [w (core/world)
                        over (atom false)
                        end (fn [] (when (compare-and-set! over false true)
                                     (core/release-world! w) (js/setTimeout done 0)))
                        t (js/setTimeout #(when-not @over (is false "the test completes") (end)) 10000)]
                    (f w (fn [] (js/clearTimeout t) (end)))))))

(deftest without-a-handler-the-effect-is-its-payload
  (in-world
   (fn [w done]
     ;; a handler for another site: the world has handlers, none matches
     (core/install-handlers! w {:other (fn [_] nil)})
     (core/with-world w
       (settle-all [(task (savepoint/savepoint :s 42 {:id :x}))
                    (task (savepoint/savepoint :s 42))
                    (task (savepoint/savepoint :s lookalike {:id :x}))
                    (task (ask4 :s lookalike :x))
                    (task (ask3 :s 42))
                    (task (core/savepoint :s lookalike))]
                   (fn [vs]
                     (is (= [42 42 lookalike lookalike 42 lookalike] vs))
                     (done)))))))

(deftest preparation-follows-resolved-effect-sites
  (in-world
   (fn [w done]
     (core/with-world w
       (let [calls (atom [])
             t (task
                (core/with-path [:probe]
                  [(prepared-via-macro (do (swap! calls conj :left) 1)
                                       (do (swap! calls conj :right) 2))
                   (let [prepared-site vector] (prepared-site :compile 3 4))
                   (prepared-site :ordinary 5 6)
                   (try (prepared-site :error 7 8)
                        (catch #?(:clj Exception :cljs :default) e (ex-data e)))]))
             s (spin (prepared-site :compile :spin nil))]
         (settle-all
          [t s]
          (fn [[[[left right compiled] shadow [x y ordinary] error] [spin-value _ spin-ctx]]]
            (is (= [1 2 [:compile 3 4] 5 6 :spin] [left right shadow x y spin-value]))
            (is (= [:left :right] @calls))
            (is (= [:probe] (:path compiled) (:path ordinary)))
            (is (nil? (:prepared ordinary)))
            (doseq [ctx [compiled spin-ctx]]
              (is (= (select-keys ctx [:effect :site])
                     (select-keys (:prepared ctx) [:effect :site])))
              (is (= 'unbound-in-the-caller (get-in ctx [:prepared :literal]))))
            (is (= (:effect compiled) (:effect error)))
            (is (= 'unbound-in-the-caller (:literal error)))
            (done))))))))

(deftest a-raw-handler-sees-the-address-beside-the-payload
  (in-world
   (fn [w done]
     (let [pubs (atom {})]
       (core/install-handlers! w {:s (fn [pub] (swap! pubs assoc (:payload pub) pub))})
       (core/with-world w
         (let [ts [(task (inc (savepoint/savepoint :s 41 {:id :x})))
                   (task (inc (ask3 :s 40)))
                   (task (savepoint/savepoint :s lookalike {:id :y}))
                   (task (inc (core/savepoint :s 6)))]]
           (eventually
            #(= 4 (count @pubs))
            (fn [ok?]
              (is ok? "four publications")
              (let [ps @pubs]
                (is (= [:x nil :y nil] (map #(:address (get ps %)) [41 40 lookalike 6])))
                (is (= #{:s} (set (map :site (vals ps)))))
                (doseq [[payload pub] ps] (core/resume! pub payload)))
              (settle-all ts (fn [vs]
                               (is (= [42 41 lookalike 7] vs))
                               (done)))))))))))

(deftest in-a-session-the-fallback-is-the-payload-too
  (in-world
   (fn [w done]
     (let [seen (atom [])
           s (savepoint/open! w {:handlers {:s (fn [sp]
                                                 (swap! seen conj [(:savepoint/address sp) (:savepoint/payload sp)])
                                                 (savepoint/resume! sp (:savepoint/payload sp)))}})
           t (savepoint/start! s #(task [(savepoint/savepoint :s 42 {:id :x})
                                         (savepoint/savepoint :other lookalike {:id :z})
                                         (savepoint/savepoint :other 5)
                                         (ask3 :other 6)
                                         (savepoint/savepoint :s lookalike {:id :y})]))]
       (settle-all [t] (fn [[v]]
                         (is (= [42 lookalike 5 6 lookalike] v))
                         (is (= [[:x 42] [:y lookalike]] @seen))
                         ((savepoint/close-op s)
                          (fn [_] (done))
                          (fn [e] (is false (str "close: " e)) (done)))))))))

(deftest an-op-outside-the-vocabulary-is-refused-in-the-body
  (in-world
   (fn [w done]
     (core/with-world w
       (let [bad [[:savepoint :s 1 {:addr 1}] [:savepoint :s 1 {}] [:savepoint :s 1 :x] [:savepoint :s]
                  [:savepoint :s 1 {:address :a} 5] [:value 1 2] [:await] [] :value nil]]
         (settle-all (into (mapv #(task (returns %)) bad)
                           [(task (returns [:savepoint :s 1 nil]))
                            (task (returns [:savepoint :s 2 {:address nil}]))
                            (task (returns [:savepoint :s 3 {:address :a}]))])
                     (fn [vs]
                       (is (= (repeat (count bad) [::core/invalid :effect])
                              (map #((juxt :type :reason) (second %)) (take (count bad) vs))))
                       (is (= [1 2 3] (drop (count bad) vs)))
                       (done))))))))

(core/defeffect ctx-keys [_ ctx] [:value (set (keys ctx))])

(deftest the-context-carries-its-contract-keys
  (in-world
   (fn [w done]
     (core/with-world w
       (settle-all [(task (ctx-keys))]
                   (fn [[ks]]
                     (is (every? ks [:effect :site :frame :key :path]))
                     (done)))))))

(core/defeffect run-token [_ ctx] [:value (:run ctx)])

(deftest the-run-token-is-one-per-run
  ;; the tokens are taken after the read the rerun re-enters at (T11): an
  ;; occurrence before it is not executed again, its value is kept
  (in-world
   (fn [w done]
     (core/with-world w
       (let [s (core/signal w 1)
             seen (atom [])
             c (spin (let [v (iv/get-new (track s))
                           a (run-token)
                           v (await (spin (inc v)))
                           b (run-token)]
                       (swap! seen conj [a b])
                       v))]
         (core/observe! c (fn [_ _]))
         (eventually
          #(= 1 (count @seen))
          (fn [ok?]
            (is ok? "the first run")
            (core/write! s 2)
            (eventually
             #(= 2 (count @seen))
             (fn [ok?]
               (is ok? "the rerun")
               (let [[[a b] [c d]] @seen]
                 (is (some? a) "non-nil")
                 (is (some? c))
                 (is (= a b) "equal throughout one run, across a suspension")
                 (is (= c d))
                 (is (not= a c) "distinct for the rerun of the same frame"))
               (done))))))))))
