(ns examples.portable-cart
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as s :refer [spin track task await]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn cart [world]
  (binding [s/*world* world]
    (let [prices (s/signal [3 5])
          subtotal (spin (reduce + (iv/get-new (track prices))))
          total (spin (+ 2 (await subtotal)))]
      {:prices prices :total total})))

(defn quote-once [world total ready]
  (binding [s/*world* world]
    (task
      (await ready)
      (await total))))

(defn read-in-order [world handles]
  (binding [s/*world* world]
    (spin
      (loop [xs (seq handles) values []]
        (if xs
          (let [v (await (first xs))]
            (recur (next xs) (conj values v)))
          values)))))
