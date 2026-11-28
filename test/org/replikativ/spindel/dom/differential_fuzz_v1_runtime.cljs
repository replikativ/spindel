(ns org.replikativ.spindel.dom.differential-fuzz-v1-runtime
  (:require [org.replikativ.spindel.dom.browser :as browser]
            [org.replikativ.spindel.dom.differential-fuzz :as fz]
            [org.replikativ.spindel.dom.differential-fuzz-v1 :as program]
            [org.replikativ.spindel.dom.differential-fuzz-harness :as h]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.engine.context :as ctx]
            [org.replikativ.spindel.engine.core :as ec]
            [org.replikativ.spindel.engine.impl.simple :as simple]
            [org.replikativ.spindel.engine.protocols :as rtp]
            [org.replikativ.spindel.signal :as sig]
            [org.replikativ.spindel.spin.sync :as sync])
  (:require-macros [org.replikativ.spindel.signal]))

(defn settle!
  "Resolve once `c` is quiescent: no event queued or draining, and its state
   value unchanged across a whole event-loop task. Rejects on livelock."
  [c]
  (js/Promise.
   (fn [resolve reject]
     ((fn step [prev n]
        (if (> n h/max-settle-tasks)
          (reject (ex-info "context did not quiesce" {:tasks n}))
          (.then (h/next-task)
                 (fn []
                   (let [now (rtp/get-state c [])]
                     (if (and (simple/events-settled? c) (identical? now prev))
                       (resolve n)
                       (step now (inc n))))))))
      nil 0))))

(defn- mount!
  "Create signals + deferreds in `c` from model `state`, mount `program`.
   Returns {:body :sigs :dfrs :stop!}."
  [c program {:keys [vals delivered]}]
  (set! ec/*execution-context* c)
  (let [sigs (mapv (fn [v] (sig/signal c v)) vals)
        ;; only the deferreds the program awaits: a context that holds a
        ;; Deferred is never collected (regressions ns, defect 4)
        used (fz/deferreds-used program)
        dfrs (mapv (fn [d] (when (used d) (sync/create-deferred c))) (range fz/n-deferreds))
        _ (doseq [[d v] delivered :when (nth dfrs d)] (sync/deliver! (nth dfrs d) v))
        body (h/fresh-body)
        handle (render/render-spin! body
                                    (program/render program {:sigs sigs :dfrs dfrs :vals {} :dvals {}
                                                             :ref h/ref-probe})
                                    (browser/make-dom-discharge (.-ownerDocument body)))]
    {:body body :sigs sigs :dfrs dfrs :stop! (:stop! handle)}))

(def runtime {:world ctx/create-execution-context
              :mount! mount!
              :settle! settle!
              :deliver! sync/deliver!
              :activate! (fn [c] (set! ec/*execution-context* c))
              :close! ctx/stop-context!})
