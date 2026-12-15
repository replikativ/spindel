;; clojure -J-Xmx1g -J-XX:ActiveProcessorCount=3 -M:bench dev/chunks/compare.clj [size warmup repeats]
;; Append :bench-alpha to :bench for the latest core.async prerelease.
;; Same ordered outputs. Timings include construction and complete consumption,
;; excluding input vector, world creation/cleanup and validation. No external I/O.
(ns compare
  (:require [clojure.core.async :as a]
            [missionary.core :as m]
            [org.replikativ.spindel.core :as sp]))

(load-file "dev/scripts/weekly-perf/common.clj")
(require '[weekly-perf.common :as perf])

(defn value [h] (sp/value h 10000 ::timeout))

(defn sp-handoff [xs capacity]
  (let [c (sp/mailbox {:capacity capacity})
        n (count xs)
        sender (sp/task (loop [i 0]
                          (when (< i n)
                            (sp/put! c (nth xs i))
                            (recur (inc i)))))
        receiver (sp/task (loop [out []]
                            (if (< (count out) n)
                              (recur (conj out (sp/take! c)))
                              out)))]
    (value sender)
    (value receiver)))

(defn m-handoff [xs]
  (let [c (m/rdv)
        n (count xs)]
    (m/? (m/join (fn [_ out] out)
                 (m/sp (loop [i 0]
                         (when (< i n)
                           (m/? (c (nth xs i)))
                           (recur (inc i)))))
                 (m/sp (loop [out []]
                         (if (< (count out) n)
                           (recur (conj out (m/? c)))
                           out)))))))

(defn async-handoff [xs capacity]
  (let [c (if (zero? capacity) (a/chan) (a/chan capacity))
        n (count xs)
        sender (a/go-loop [i 0]
                 (when (< i n)
                   (a/>! c (nth xs i))
                   (recur (inc i))))
        receiver (a/go-loop [out []]
                   (if (< (count out) n)
                     (recur (conj out (a/<! c)))
                     out))]
    (a/<!! sender)
    (a/<!! receiver)))

(defn async-xf [xs xf]
  (let [c (a/chan 32 xf)
        sender (a/onto-chan! c xs)
        receiver (a/into [] c)]
    (a/<!! sender)
    (a/<!! receiver)))

(defn sp-push [xs]
  (let [s (sp/stream {:capacity 32})
        receiver (sp/into [] (sp/position s))
        sender (sp/task (loop [i 0]
                          (if (< i (count xs))
                            (do (sp/append! s (nth xs i))
                                (recur (inc i)))
                            (sp/close! s))))
        out (value receiver)]
    (value sender)
    out))

(defn cases [xs]
  (let [xf (comp (filter odd?) (map inc))]
    [[:pipeline :lazy #(into [] (map inc (filter odd? xs)))]
     [:pipeline :for #(into [] (for [x xs :when (odd? x)] (inc x)))]
     [:pipeline :transducer #(into [] xf xs)]
     [:pipeline :missionary #(m/? (m/reduce conj [] (m/eduction xf (m/seed xs))))]
     [:pipeline :missionary-ap #(m/? (m/reduce conj [] (m/ap (let [x (m/?> (m/seed xs))]
                                                               (if (odd? x) (inc x) (m/amb))))))]
     [:pipeline :async-channel-32 #(async-xf xs xf)]
     [:pipeline :sp-stages #(value (sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) xs))]
     [:pipeline :sp-for #(value (sp/into [] (sp/for [x xs :when (odd? x)] (inc x))))]
     [:pipeline :sp-chain #(value (sp/into [] (sp/map inc (sp/filter odd? xs))))]
     [:pull :lazy #(into [] (map identity xs))]
     [:pull :missionary #(m/? (m/reduce conj [] (m/seed xs)))]
     [:pull :sp-position #(value (sp/into [] (sp/from-coll xs)))]
     [:handoff :sp-stream-32 #(sp-push xs)]
     [:handoff :missionary-rdv #(m-handoff xs)]
     [:handoff :async-0 #(async-handoff xs 0)]
     [:handoff :sp-0 #(sp-handoff xs 0)]
     [:handoff :async-32 #(async-handoff xs 32)]
     [:handoff :sp-32 #(sp-handoff xs 32)]]))

(defn trial [n expected warm reps [kind label f]]
  (let [sp? (.startsWith (name label) "sp-")
        m (perf/measure
           {:operations n :warmup warm :repeats reps
            :setup #(when sp? (sp/world {:slice-ms 0 :budget 10000000}))
            :cleanup (fn [w] (when w (sp/release-world! w)
                                   (assert (true? (sp/await-complete w 10000 ::timeout)))))
            :validate (fn [_ out] (assert (= (expected kind) out) (str label)))}
           (fn [w] (if w (sp/with-world w (f)) (f))))]
    (prn kind label (/ (:median-elapsed-ns m) 1e6))))

(let [[n warmup repeats] (map parse-long (concat *command-line-args* (drop (count *command-line-args*) ["5000" "30" "15"])))
      xs (vec (range n))
      expected {:pipeline (into [] (comp (filter odd?) (map inc)) xs) :handoff xs :pull xs}
      all (cases xs)]
  (prn :size n :warmup warmup :repeats repeats :unit :ms :java (System/getProperty "java.version"))
  (doseq [c all] (trial n expected warmup 1 c))
  (prn :measured)
  (doseq [order [all (reverse all) all] c order]
    (trial n expected 5 repeats c)))
(shutdown-agents)
