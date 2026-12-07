(ns ^:no-doc org.replikativ.spindel.pubsub
  "Publish/subscribe over streams (C0, core.async's structure over
   values). A position is already a tap: every reader holding one sees every
   element, and reading consumes nothing. `pub` routes a source into one
   stream per topic, so a subscriber wakes only for its topic; `sub` returns
   a position at that topic's tail. A subscription is that position plus the
   task walking it: cancelling the task unsubscribes. The router's streams
   and its pending replies are settled by its close obligation (§4.3): at
   the source's end, its failure, or the router's cancellation."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as engine :refer [aseq await await-any body*]])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [aseq body*]])))

(def ^:private end #?(:clj (Object.) :cljs #js {}))   ; never equal to an element

(defn- tagged [tag src]
  (aseq [p src]
        (if-let [[v nx] (when p (await p))] [[tag v] nx] [[tag end] nil])))

(defn- worker
  "The router's worker body over source position `src`, reading control
   elements [topic reply-id] from its private cursor `ctl`. Its tagged catch
   stages the outcome (:ended at the source's end, :failed on a source
   error or a `topic-fn` throw, nil and false throws included), which its
   completion settles."
  [src topic-fn multi? ctl]
  (body*
   (try
     (loop [sp (tagged :src src) cp (tagged :ctl ctl)]
       (let [[[tag x] nx] (await-any [sp cp])]
         (case tag
           :ctl (when-not (identical? end x)
                  (engine/router-serve! x)
                  (recur sp nx))
           :src (if (identical? end x)
                  (engine/router-stage! :ended nil)
                  (do (engine/router-route! x (if multi? (topic-fn x) [(topic-fn x)]))
                      (recur nx cp))))))
     (catch #?(:clj Throwable :cljs :default) e
       (engine/router-stage! :failed e)))))

(defn ^:no-doc pub
  "A router over the source position `src` (nil: an empty source, which
   ends at once): it reads each element once,
   evaluates `(topic-fn v)` once and appends `v` to that topic's stream
   (with `{:multi? true}`, `topic-fn` returns a collection of topics). Topic
   streams are created on the first `sub`. When the source ends they end;
   when it fails, `topic-fn` throws or the router is cancelled (its owner
   closes, the world is released), they fail with that error. Returns an
   opaque router, read only through `sub`. An unknown option is refused
   before anything is made; a key given as nil is omitted."
  ([src topic-fn] (pub src topic-fn {}))
  ([src topic-fn opts]
   (let [{:keys [multi?]} (engine/options :pub #{:multi?} opts)]
     (when-not (ifn? topic-fn)
       (throw (engine/invalid-ex :pub "pub expects a topic function" {:expected :fn :actual (type topic-fn)})))
     ;; §5.0: the source is nil (an empty source) or a position: checked,
     ;; waited for and its kind checked after binding, before anything is made
     (when (some? src)
       (let [[k] (if (engine/handle? src) (engine/preflight-operands! :pub [src]) [(type src)])]
         (when-not (= :link k)
           (throw (engine/invalid-ex :pub (str "pub expects a position, got " (if (keyword? k) (name k) k))
                                     {:expected :link :actual k})))))
     (engine/new-router! (fn [ctl] (worker src topic-fn (boolean multi?) ctl))))))

(defn ^:no-doc sub
  "A deferred of a position at the tail of `topic`'s stream in router `r`:
   the subscriber sees the elements routed after the router served the
   subscription. Subscriptions are served in their order. Once the router
   ended, the position is at its end (or its error). In a body:
   `(await (sub r topic))`."
  [r topic]
  (engine/router-sub! r topic))
