(ns abi-consumer.facade
  "An external consumer of the public facade alone (`sp`): locals named like
   an effect and a sequence function, the body macros through a macro alias
   of their own (`spm`), sequences, combinators and a custom effect. The ABI
   test runs it on the JVM; bin/run-abi-cljs runs it advanced on Node."
  (:require [org.replikativ.spindel.core :as sp])
  #?(:cljs (:require-macros [org.replikativ.spindel.core :as spm])))

#?(:clj (alias 'spm 'org.replikativ.spindel.core))

(sp/defeffect echo [[x] _ctx]
  [:value [:echo x]])

(defn bodies
  "Handles built through the facade in world `w`; their expected values."
  [w]
  (sp/with-world w
    (let [await (fn [x] [:local x])      ; a local, not the effect
          map (fn [f xs] (mapv f xs))   ; a local, not the sequence function
          d (sp/deferred)
          _ (sp/deliver! d 4)
          t (sp/task [(await 1) (sp/await d) (map inc [1 2])])
          c (spm/spin (count (sp/await t)))
          scoped (spm/task (sp/with-scope (sp/with-path [:p] (sp/await (sp/task :scoped)))))
          keyed (sp/spin (let [h (sp/with-key :k (sp/spin 7))] (sp/await h)))
          xs (sp/aseq [n 0] (when (< n 3) [n (inc n)]))
          walk (spm/task-with {} (loop [p xs acc []]
                                   (if-let [[x nx] (sp/await p)] (recur nx (conj acc x)) acc)))
          folded (sp/into [] (sp/take 2 (sp/from-coll [:a :b :c])))
          both (sp/parallel (sp/spin 1) (sp/spin 2))
          custom (sp/task (echo 5))]
      [[t [[:local 1] 4 [2 3]]] [c 3] [scoped :scoped] [keyed 7] [walk [0 1 2]]
       [folded [:a :b]] [both [1 2]] [custom [:echo 5]]])))
