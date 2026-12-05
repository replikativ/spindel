(ns org.replikativ.spindel.tests.allocation-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [await sleep spin task track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- with-sibling-fork
  "Forces a sibling allocation while an item in the other world is in progress."
  [parent target sibling operation position run]
  (let [entered (promise)
        fork-id (promise)
        original @operation
        pause (fn []
                (deliver entered true)
                (let [id (deref fork-id 5000 ::timeout)]
                  (when-not (integer? id)
                    (throw (ex-info "sibling did not allocate" {:result id})))))
        worker (future
                 (when (deref entered 5000 false)
                   (try
                     (deliver fork-id (core/world-id (core/fork! sibling)))
                     (catch Throwable t
                       (deliver fork-id t)))))]
    (try
      (with-redefs-fn
        {operation (fn [w & args]
                     (when (and (identical? target w) (= :before position)) (pause))
                     (let [result (apply original w args)]
                       (when (and (identical? target w) (= :after position)) (pause))
                       result))}
        #(let [result (run)
               id (deref fork-id 5000 ::timeout)]
           (is (integer? id))
           [result id]))
      (finally
        (deliver entered false)
        (deref worker 5000 ::timeout)
        (core/release-world! parent)
        (is (= true (core/await-complete parent 5000 ::timeout)))))))

(defn- last-item [w kind]
  (core/host-call! w #(last (filter (fn [entry] (= kind (first (:item entry)))) (verify/log w)))))

(deftest resource-ids-stay-contiguous-across-sibling-allocation
  (let [parent (core/world {:verify? true :hook (verify/projecting-hook)})
        a (core/fork! parent)
        b (core/fork! parent)
        [{:keys [item proj]} fork-id]
        (with-sibling-fork
          parent a b #'engine/new-resource! :after
          #(let [h (core/with-world a (task (sleep 1) :done))]
             (is (= :done (core/value h 5000 ::timeout)))
             (last-item a :arm)))
        zid (peek item)]
    (is (= [[(+ zid 2) 0]] (get-in proj [:acts (inc zid) :members])))
    (is (= zid (get-in proj [:edges (+ zid 2) :debtor])))
    (is (< (+ zid 2) fork-id))))

(defn- observe-once [c]
  (let [result (promise)
        stop (core/observe! c #(deliver result [%1 %2]))]
    (try
      (is (= [8 false] (deref result 5000 ::timeout)))
      (finally (stop)))))

(deftest restoration-ids-stay-contiguous-across-sibling-allocation
  (let [parent (core/world {:verify? true :hook (verify/projecting-hook)})
        a (core/fork! parent)
        b (core/fork! parent)
        c (core/with-world a
            (let [s (core/signal 7)
                  d (spin (iv/get-new (track s)))]
              (spin (inc (await d)))))
        _ (observe-once c)
        [{:keys [item proj]} fork-id]
        (with-sibling-fork
          parent a b #'engine/validate! :before
          #(do (observe-once c)
               (last-item a :observe)))
        eid (peek item)]
    (is (< fork-id eid))
    (is (= [eid (inc eid) (+ eid 2)] (vec (keys (:edges proj)))))
    (is (= [:observe :dep :dep] (mapv :kind (vals (:edges proj)))))))

(deftest task-ids-stay-contiguous-across-sibling-allocation
  (let [parent (core/world {:verify? true :hook (verify/projecting-hook)})
        a (core/fork! parent)
        b (core/fork! parent)
        [{:keys [item proj]} fork-id]
        (with-sibling-fork
          parent a b #'engine/new-task! :after
          #(let [h (core/with-world a (task :done))]
             (is (= :done (core/value h 5000 ::timeout)))
             (last-item a :spawn-top)))
        kid (nth item 3)
        run (get-in proj [:tasks kid :run])]
    (is (= (inc kid) run))
    (is (= (+ kid 2) (get-in proj [:runs run :scope])))
    (is (< (+ kid 2) fork-id))))

(deftest body-fork-block-includes-the-child-id
  (let [parent (core/world)
        a (core/fork! parent)
        b (core/fork! parent)
        [child-id fork-id]
        (with-sibling-fork
          parent a b #'engine/new-activation! :after
          #(let [h (core/with-world a
                     (task (let [[role child] (core/fork)]
                             (when (= :parent role) (core/world-id child)))))]
             (core/value h 5000 ::timeout)))]
    (is (integer? child-id))
    (is (< child-id fork-id))))
