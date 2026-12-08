(ns examples.portable-cart
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :refer [signal spin track task await]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn cart []
  (let [prices (signal [3 5])
        subtotal (spin (reduce + (iv/get-new (track prices))))
        total (spin (+ 2 (await subtotal)))]
    {:prices prices :total total}))

(defn quote-once [total ready]
  (task
    (await ready)
    (await total)))

(defn read-in-order [handles]
  (spin
    (loop [xs (seq handles) values []]
      (if xs
        (let [v (await (first xs))]
          (recur (next xs) (conj values v)))
        values))))
