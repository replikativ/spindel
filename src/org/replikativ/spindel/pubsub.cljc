(ns ^:no-doc org.replikativ.spindel.pubsub
  "Publish/subscribe over streams (C0, core.async's structure over
   values). A position is already a tap: every reader holding one sees every
   element, and reading consumes nothing. `pub` routes a source into one
   stream per topic, so a subscriber wakes only for its topic; `sub` returns
   a position at that topic's tail. A subscription is that position plus the
   task walking it: cancelling the task unsubscribes."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as engine :refer [aseq await await-any task]])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [aseq task]])))

(def ^:private end #?(:clj (Object.) :cljs #js {}))   ; never equal to an element

(defn- tagged [tag src]
  (aseq [p src]
        (when p
          (if-let [[v nx] (await p)] [[tag v] nx] [[tag end] nil]))))

(defn ^:no-doc pub
  "A router over the source position `src`: it reads each element once,
   evaluates `(topic-fn v)` once and appends `v` to that topic's stream
   (with `{:multi? true}`, `topic-fn` returns a collection of topics). Topic
   streams are created on the first `sub` and end when the source ends or
   the router's owner closes. Returns the pub. An unknown option is refused
   before the router starts; a key given as nil is omitted."
  ([src topic-fn] (pub src topic-fn {}))
  ([src topic-fn opts]
   (let [{:keys [multi?]} (engine/options :pub #{:multi?} opts)
         ctl (engine/stream)
         ;; the router starts where `pub` returns: a sub issued before its
         ;; first slice is not missed
         ctl-pos (engine/position ctl)
         router (task
                 (loop [sp (tagged :src src) cp (tagged :ctl ctl-pos) topics {}]
                   (if (and (nil? sp) (nil? cp))
                     nil
                     (let [[[tag x] nx] (await-any (filterv some? [sp cp]))]
                       (case tag
                         :ctl (if (identical? end x)
                                (recur sp nil topics)
                                (let [[topic reply] x
                                      s (or (get topics topic)
                                            (let [s (engine/stream)] (when (nil? sp) (engine/close! s)) s))]
                                  (engine/deliver! reply (engine/position s))
                                  (recur sp nx (assoc topics topic s))))
                         :src (if (identical? end x)
                                (do (doseq [s (vals topics)] (engine/close! s))
                                    (recur nil cp topics))
                                (do (doseq [t (if multi? (topic-fn x) [(topic-fn x)])]
                                      (when-let [s (get topics t)] (engine/append! s x)))
                                    (recur nx cp topics))))))))]
     {:ctl ctl :router router})))

(defn ^:no-doc sub
  "A deferred of a position at the tail of `topic`'s stream in pub `p`:
   the subscriber sees the elements routed after the router handled the
   subscription. In a body: `(await (sub p topic))`."
  [p topic]
  (let [d (engine/deferred)]
    (engine/append! (:ctl p) [topic d])
    d))
