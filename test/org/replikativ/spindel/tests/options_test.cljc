(ns org.replikativ.spindel.tests.options-test
  "Q2 option maps and the renamed entry points: each entry point's
   signature, its refusal of an unknown key (an old spelling among them)
   before anything is submitted, and nil as an omitted key."
  (:refer-clojure :exclude [await])
  (:require #?(:clj  [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.dom.render :as render]
            #?@(:clj [[org.replikativ.spindel.impl.engine :as engine]
                      [org.replikativ.spindel.incremental]
                      [org.replikativ.spindel.savepoint :as savepoint]
                      [org.replikativ.spindel.trace :as trace]])))

(defn- refusal
  "The ex-data `(f)` throws, or ::accepted."
  [f]
  (try (f) ::accepted
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e (ex-data e))))

(defn- unknown [op k] {:type ::core/invalid :reason :unknown-option :op op :key k})

(deftest world-options
  (is (= (unknown :world :budgett) (refusal #(core/world {:budgett 1}))))
  (is (= {:type ::core/invalid :reason :world :expected :map} (refusal #(core/world :inline))))
  (testing "a key given as nil is omitted"
    (is (core/world? (core/world {:budget nil :slice-ms nil :inline? nil :executor nil}))))
  (testing "the executor is JVM-only"
    #?(:clj (is (core/world? (core/world {:executor (reify java.util.concurrent.Executor
                                                      (execute [_ r] (.run ^Runnable r)))})))
       :cljs (is (= {:type ::core/invalid :reason :executor :op :world :key :executor}
                    (refusal #(core/world {:executor (fn [f] (f))})))))))

(deftest source-and-fork-options
  (let [w (core/world)]
    (is (= (unknown :fork :mergeable) (refusal #(core/fork! w {:mergeable true}))))
    (is (= (unknown :stream :name) (refusal #(core/stream w {:name :s}))))
    (is (= (unknown :atom :validator) (refusal #(core/with-world w (core/atom 0 :validator pos?)))))
    (let [c (core/fork! w {:mergeable? true :owner nil})]
      (is (core/world? c) "nil :owner is omitted")
      (core/seal! c)
      (is (= (unknown :merge :resolver) (refusal #(core/merge! w c {:resolver (fn [& _] 0)})))))
    (core/release-world! w)))

(deftest pub-and-combinator-options
  (let [w (core/world)]
    (core/with-world w
      (let [s (core/stream)
            d (core/deferred)]
        (testing "the old spelling :multi is refused before the router starts"
          (is (= (unknown :pub :multi) (refusal #(core/pub (core/position s) :to {:multi true})))))
        (is (= (unknown :demand! :on-succes) (refusal #(core/demand! d {:on-succes identity}))))
        #?(:clj (is (= (unknown :blocking :pol) (refusal #(core/blocking (fn [] 1) {:pol nil}))))
           :cljs (is (= {:type ::core/invalid :reason :pool :op :blocking :key :pool}
                        (refusal #(core/blocking (fn [] 1) {:pool :p})))))))
    (core/release-world! w)))

(deftest render-options
  (is (= (unknown :render! :wrld) (refusal #(render/render! nil nil nil {:wrld nil})))))

#?(:clj
   (deftest signatures
     (doseq [[v arglists] [[#'core/instantiate '([pub] [pub opts])]
                           [#'core/consume! '([pub k] [pub k opts])]
                           [#'core/detach! '([h])]
                           [#'engine/detach-to! '([h s])]
                           [#'core/swap-changed! '([h f & args])]
                           [#'core/release-permit! '([h])]
                           [#'core/pub '([src topic-fn] [src topic-fn opts])]
                           [#'savepoint/open! '([w] [w opts])]
                           [#'savepoint/fork! '([sp] [sp opts])]
                           [#'savepoint/copy! '([sp k])]
                           [#'savepoint/resume! '([sp v])]
                           [#'savepoint/abandon! '([sp])]
                           [#'savepoint/dispose! '([sp])]
                           [#'savepoint/close-op '([s])]]]
       (is (= arglists (:arglists (meta v))) (str v)))))

#?(:clj
   (defn- publication
     "A pending publication in a fork of `root`: [source-world task pub]."
     [root]
     (let [pubs (atom []) src (core/fork! root)]
       (core/install-handlers! src {:s (fn [p] (swap! pubs conj p))})
       (let [t (core/with-world src (core/task (* 10 (core/savepoint :s nil))))]
         (loop [n 0] (when (and (empty? @pubs) (< n 400)) (Thread/sleep 5) (recur (inc n))))
         [src t (first @pubs)]))))

#?(:clj
   (deftest instantiate-and-consume-take-option-maps
     (let [root (core/world)
           [src t p] (publication root)]
       (testing "the positional owner is not an options map"
         (is (= {:type ::core/invalid :reason :instantiate :expected :map} (refusal #(core/instantiate p root))))
         (is (= {:type ::core/invalid :reason :consume :expected :map} (refusal #(core/consume! p 1 root)))))
       (is (= (unknown :instantiate :init) (refusal #(core/instantiate p {:owner root :init identity}))))
       (is (= (unknown :consume :init-state) (refusal #(core/consume! p 1 {:init-state identity}))))
       (testing "a refused consume! leaves the publication pending"
         (let [[i] (core/consume! p 1 {:owner root :init-of nil})]
           (core/activate! i 4)
           (is (= 40 (core/value (core/in-world i t) 2000 ::timeout)))
           (core/release-world! i)))
       (let [i (core/instantiate p {:owner root :init-state nil})]
         (is (core/world? i))
         (core/release-world! i))
       (core/release-world! src)
       (core/release-world! root))))

#?(:clj
   (deftest detach-names-no-scope
     (let [w (core/world)]
       (core/with-world w
         (let [d (core/deferred)
               h (core/task (core/await d))]
           (is (thrown? clojure.lang.ArityException (core/detach! h (engine/root-scope w))))
           (core/deliver! d 1))))))

#?(:clj
   (defn- body-refusal
     "The ex-data of the error a task body raises, or its value."
     [w f]
     (try (core/value (core/with-world w (f)) 2000 ::timeout)
          (catch clojure.lang.ExceptionInfo e (ex-data e)))))

#?(:clj
   (deftest effect-options-are-refused-in-the-body
     (let [w (core/world)
           op (fn [resolve _] (resolve :done) nil)]
       (is (= (unknown :await-op :detach) (body-refusal w #(core/task (core/await-op op {:detach true})))))
       (is (= :done (body-refusal w #(core/task (core/await-op op {:detach? true})))))
       (is (= (unknown :offload :pol) (body-refusal w #(core/task (core/offload (fn [] 1) {:pol nil})))))
       (is (= 1 (body-refusal w #(core/task (core/offload (fn [] 1) {:pool nil}))))))))

#?(:clj
   (deftest savepoint-session-options
     (let [w (core/world)]
       (is (= (unknown :open! :handler) (refusal #(savepoint/open! w {:handler {}}))))
       (let [pending (atom nil)
             s (savepoint/open! w {:seed nil :handlers {:choose #(reset! pending %)}})]
         (testing "the effect's options"
           (is (= (unknown :savepoint :ids)
                  (body-refusal w #(core/task (savepoint/savepoint :choose nil {:ids [:x]}))))))
         (savepoint/start! s #(core/task (inc (savepoint/savepoint :choose 1))))
         (loop [n 0] (when (and (nil? @pending) (< n 400)) (Thread/sleep 5) (recur (inc n))))
         (is (= (unknown :fork! :seeds) (refusal #(savepoint/fork! @pending {:seeds 1}))))
         (let [k (savepoint/fork! @pending {:seed 3 :handlers nil})]
           (is (savepoint/pending? k))
           (savepoint/abandon! k))
         (savepoint/abandon! @pending)
         (testing "trace options are refused when the operation is made"
           (is (= (unknown :run :untill) (refusal #(trace/run s (fn [] nil) trace/payload-policy {:untill any?}))))
           (is (= (unknown :replay :sed) (refusal #(trace/replay {} [:a] trace/payload-policy {:sed 1})))))
         (let [closed (promise)]
           ((savepoint/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
           (is (= [:ok nil] (deref closed 2000 ::timeout))))))))

#?(:clj
   (deftest for-keyed-refuses-an-unknown-option-when-expanded
     (is (= (unknown :for-keyed :order)
            (try (macroexpand-1 '(org.replikativ.spindel.incremental/for-keyed [x [] :key :id :order 1] x))
                 (catch Exception e (ex-data #?(:jolt e :clj (ex-cause e)))))))))

#?(:clj
   (deftest a-refused-session-savepoint-takes-no-occurrence
     ;; the options are checked before the occurrence key is allocated, so a
     ;; caught refusal does not shift the default address of the next call
     (let [w (core/world)
           seen (promise)
           s (savepoint/open! w {:handlers {:choose (fn [p] (deliver seen p) (savepoint/resume! p 1))}})
           t (savepoint/start! s #(core/task
                                   (loop [opts {:idd :choice} refusals 0]
                                     (let [r (try (savepoint/savepoint :choose 0 opts)
                                                  (catch Exception _ ::refused))]
                                       (if (= ::refused r) (recur nil (inc refusals)) refusals)))))
           [_ key] (:savepoint/address (deref seen 2000 nil))]
       (is (= 1 (core/value t 2000 ::timeout)) "one call was refused")
       (is (zero? (bit-and key 0xFFFFF)) "the published call is the site's first occurrence")
       (let [closed (promise)]
         ((savepoint/close-op s) #(deliver closed [:ok %]) #(deliver closed [:error %]))
         (is (= [:ok nil] (deref closed 2000 ::timeout))))
       (core/release-world! w))))

#?(:clj
   (defn- expansion-refusal
     "The arity refusal expanding `form` throws, or ::expanded."
     [form]
     (try (eval form) ::expanded
          (catch Exception e
            (some #(when (= :effect (:reason (ex-data %))) (ex-data %))
                  (take-while some? (iterate ex-cause e)))))))

#?(:clj
   (deftest an-extra-effect-argument-is-refused-at-expansion
     (doseq [[form effect n] [[`(core/task (core/await-op (fn [r# _#] (r# 1)) nil {:detach true})) 'await-op 3]
                              [`(core/task (core/savepoint :s 1 {:id :x})) 'savepoint 3]
                              [`(core/task (core/offload (fn [] 1) nil :x)) 'offload 3]
                              [`(core/task (core/await 1 2)) 'await 2]
                              [`(core/task (core/acquire! 1 2)) 'acquire! 2]
                              [`(core/task (core/fork 1)) 'fork 1]]]
       (is (= {:type ::core/invalid :reason :effect :op effect :actual n} (select-keys (expansion-refusal form) [:type :reason :op :actual]))
           (pr-str form)))))
