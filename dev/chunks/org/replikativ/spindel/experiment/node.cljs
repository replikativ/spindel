(ns org.replikativ.spindel.experiment.node
  (:require [is.simm.partial-cps.sequence :as ps]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.experiment.chunks :as c]
            [org.replikativ.spindel.experiment.workload :as workload]))

(defn- check! [ok message]
  (when-not ok (throw (js/Error. message))))

(defn- read! [handle]
  (js/Promise. (fn [ok fail]
                 (sp/value-async handle (fn [v err?] (if err? (fail v) (ok v)))))))

(defn- close! [w]
  (js/Promise. (fn [done _]
                 (sp/on-complete w #(done nil))
                 (sp/release-world! w))))

(defn- pending []
  (let [deliver (atom nil)
        ready (js/Promise. (fn [ok _] (reset! deliver ok)))]
    [ready @deliver]))

(defn- fork-check! []
  ;; Cancel only the child while both worlds have an outstanding read.
  ;; Its late result must neither demand a tail nor settle the parent.
  (let [parent (sp/world)
        [a start-a] (pending)
        [b start-b] (pending)
        calls (atom 0)
        source (reify ps/PAsyncChunkedSeq
                 (achunk-next [_]
                   (fn [ok _]
                     ((if (= 1 (swap! calls inc)) start-a start-b) ok)
                     nil)))
        reader (sp/with-world parent (c/fold-pages conj [] (c/external-pages source)))
        result (read! reader)
        joined? (atom false)]
    (-> a
        (.then (fn [ok]
                 (let [child (sp/fork! parent)]
                   (sp/on-complete child #(reset! joined? true))
                   (sp/value-async (sp/in-world child reader) (fn [_ _]))
                   (.then b (fn [child-ok]
                              (let [closed (close! child)]
                                (check! (not @joined?) "premature child completion")
                                (child-ok [[:late] source])
                                (ok [[nil false :parent] nil])
                                closed))))))
        (.then (fn [_] result))
        (.then (fn [v]
                 (check! (= [nil false :parent] v) "fork result crossed worlds")
                 (check! (and @joined? (= 2 @calls)) "child leaked or read ahead")))
        (.finally #(close! parent)))))

(defn- sample [[label kind f]]
  (let [w (sp/world {:slice-ms 0 :budget 1000000})
        start (js/performance.now)
        finish (fn [v]
                 (let [elapsed (- (js/performance.now) start)]
                   (check! (= workload/expected v) (str label " wrong result"))
                   elapsed))]
    (-> (js/Promise.
         (fn [ok _]
           (let [x (sp/with-world w (f))]
             (ok (if (= kind :handle) (.then (read! x) finish) (finish x))))))
        (.finally #(close! w)))))

(defn- measure [job]
  (letfn [(run [n samples]
            (if (= n 40)
              (prn (first job) (nth (sort samples) 7) :median-ms)
              (.then (sample job)
                     #(run (inc n) (if (< n 25) samples (conj samples %))))))]
    (run 0 [])))

(defn -main [& _]
  (let [timer (js/setTimeout (fn [] (println "chunk run timed out") (js/process.exit 1)) 120000)]
    (-> (reduce (fn [p job] (.then p #(measure job))) (fork-check!) workload/cases)
        (.then #(js/clearTimeout timer))
        (.catch (fn [err] (js/console.error err) (js/process.exit 1))))))

(set! *main-cli-fn* -main)
