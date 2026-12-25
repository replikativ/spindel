(ns org.replikativ.spindel.tests.sci.around-test
  "`:around` of spindel.sci: a host function around every activation of
   interpreted code, on the thread that runs it."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.sci :as ssci]
            [org.replikativ.spindel.tests.sci.support :as s :refer [checked ev outcome]]
            [sci.core :as sci]))

(def ^:private ^ThreadLocal scope (ThreadLocal.))

(defn- interpreter
  "`(host/scope)` is the stack of activations open on the thread, a vector of worlds; `calls` gets every
   [world heap-of-the-interpreter]."
  [calls bindings]
  (s/interpreter {:bindings bindings
                  :namespaces {'host {'scope (fn [] (.get scope))}}}
                 {:around (fn [w interpreter run]
                            (swap! calls conj [w (:sci.impl/world interpreter)])
                            (let [outer (.get scope)]
                              (.set scope (conj (or outer []) w))
                              (try (run) (finally (.set scope outer)))))}))

(deftest every-activation-of-a-task-runs-inside
  (checked
   (let [w (s/vworld)
         d (core/with-world w (core/deferred))
         calls (atom [])
         p (interpreter calls {'d d})
         t (ev w p "(task (let [a (host/scope) b (await d) c (host/scope)] [a b c]))")]
     (core/deliver! d :go)
     (is (= [[w] :go [w]] (outcome t)))
     (is (every? #(= [w (:sci.impl/world p)] %) @calls))
     (is (<= 2 (count @calls)) "the body and what follows the effect")
     (is (nil? (.get scope))))))

(deftest it-closes-when-the-code-throws
  (checked
   (let [w (s/vworld)
         calls (atom [])
         p (interpreter calls {})
         t (ev w p "(task (throw (ex-info \"no\" {:a 1})))")]
     (is (= [:failed {:a 1}] (outcome t)))
     (is (nil? (.get scope))))))

(deftest a-fork-is-observed-in-its-own-world-and-interpreter
  (checked
   (let [w (s/vworld)
         calls (atom [])
         d (core/with-world w (core/deferred))
         p (interpreter calls {'d d})
         child-interpreter (volatile! nil)
         _ (ssci/set-resolver! p (fn [world _] (if (identical? w world) p @child-interpreter)))
         t (ev w p "(task (await d) (host/scope))")
         child (core/fork! w)]
     (vreset! child-interpreter (sci/fork p))
     (reset! calls [])
     (core/with-world child (core/deliver! (core/in-world child d) :go))
     (is (= [child] (outcome (core/in-world child t))))
     (is (= #{[child (:sci.impl/world @child-interpreter)]} (set @calls)))
     (core/release-world! child))))

(deftest it-is-a-function
  (is (thrown? clojure.lang.ExceptionInfo
               (ssci/install! (sci/init {:runtime-mode :forkable}) {:around 1}))))
