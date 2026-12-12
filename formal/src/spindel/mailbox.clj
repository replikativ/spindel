(ns spindel.mailbox
  "Executable mailbox transitions for journal replay. They use the layer-1
  world, run tokens, wait edges, activation resumption and Rule R. The
  kernel-checked Item theorems do not cover these additional transitions."
  (:require [spindel.engine :as en]
            [spindel.rule :as r]
            [spindel.state :as s]
            [spindel.step :as st]))

(defn capacity
  "Mailbox max encodes unbounded as 0, bounded as one plus capacity."
  [source]
  (when (pos? (:max source)) (dec (:max source))))

(defn pending-put?
  "A wait edge has no dependency baseline. For a put its base fields hold
  a presence bit and the opaque payload, including 0 (nil)."
  [edge]
  (and (= s/ek-wait (:kind edge)) (:has-base edge)))

(defn- waiter [w source put?]
  (reduce (fn [best edge]
            (if (and (= put? (boolean (pending-put? edge)))
                     (en/waiter-ok w source edge)
                     (or (nil? best) (< (:id edge) (:id best))))
              edge
              best))
          nil (:edges w)))

(defn- send-target [w source]
  (let [bound (capacity source)]
    (or (waiter w (:id source) false)
        (when (or (nil? bound) (< (count (:queue source)) bound))
          :buffer))))

(defn- send [w x value target]
  (let [w (s/source-upd w x en/source-bump)]
    (if (= :buffer target)
      (s/source-upd w x #(en/source-enqueue value %))
      (st/fire-edge (s/->RunResult s/res-ok value) w (:id target)))))

(defn- take-ready? [source sender]
  (or (seq (:queue source)) sender (not (:open source))))

(defn- take-message [w source sender]
  (let [x (:id source)
        buffered? (seq (:queue source))]
    (cond
      buffered? (let [w (s/source-upd w x en/source-consume)]
                  (if sender (s/source-upd w x #(en/source-enqueue (:base-value sender) %)) w))
      sender (s/source-upd w x en/source-bump)
      :else w)))

(defn- receive [w source sender]
  (let [w (take-message w source sender)]
    (if sender (st/fire-edge (s/->RunResult s/res-ok 1) w (:id sender)) w)))

(defn- park [w run arms k mode]
  (let [aid (:next-id w)
        n (count arms)
        member-ids (range (inc aid) (+ aid n 1))
        act (s/->ActRow aid (:id run) mode
                        (mapv s/->Member member-ids (range n))
                        (vec (repeat n en/none-result)) n k [])
        w (s/bump (s/act-ins w act))
        w (reduce (fn [world [op x value]]
                    (let [edge (en/take-edge run aid x)
                          edge (cond-> edge (= op :put) (assoc :has-base true :base-value value))]
                      (en/insert-edge-checked world edge)))
                  w arms)]
    (s/run-upd w (:id run) en/run-tick-park)))

(defn- tick [w run n]
  (nth (iterate s/bump (s/run-upd w (:id run) st/run-tick)) (inc n)))

(defn- ready-arm [w [op x value]]
  (let [source (s/source-find w x)]
    (case op
      :take (let [sender (waiter w x true)]
              (when (take-ready? source sender)
                #(receive % source sender)))
      :put (if (:open source)
             (when-let [target (send-target w source)]
               #(send % x value target))
             identity))))

(defn- close-mailbox [w x]
  (let [source (s/source-find w x)]
    (if (and (= s/sk-mailbox (:kind source)) (:open source))
      (let [w (s/source-upd w x r/source-close-row)
            waiters (sort-by :id (filter #(and (= (:debtor %) x) (= (:kind %) s/ek-wait)) (:edges w)))
            w (reduce (fn [world edge]
                        (st/fire-edge (if (pending-put? edge)
                                        (s/->RunResult s/res-ok 0)
                                        (s/->RunResult s/res-err st/closed-code))
                                      world (:id edge)))
                      w waiters)]
        (st/accept (r/t10-finalize-debtor w x)))
      (st/refuse w))))

(defn raw
  "Replay one mailbox item. The recorded selection index is checked against
  the first ready arm. Candidate arms are probed before any of them can
  enter the wait-edge table, so arms in one selection cannot match."
  [w [op & fields]]
  (case op
    :mailbox-close (close-mailbox w (first fields))
    :mailbox-post (let [[x value] fields
          source (s/source-find w x)]
      (if-let [target (and (= s/sk-mailbox (:kind source)) (:open source) (send-target w source))]
        (st/accept (send w x value target))
        (st/refuse w)))
    (let [[run-id arms k fresh winner] fields
          run (st/tok-run w run-id)
          select? (= op :select)
          take? (= op :mailbox-take)]
      (if (and run (en/run-normal run) (not (en/in-cleanup w run-id))
               (or take? (en/run-of-task w run))
               (= fresh (:next-id w)) (seq arms)
               (every? (fn [[_ x]] (= s/sk-mailbox (:kind (s/source-find w x)))) arms))
        (let [ready (when (or (not take?) (st/run-current w run-id))
                      (first (keep-indexed (fn [i arm]
                                            (when-let [step (ready-arm w arm)] [i step]))
                                          arms)))
              [i step] ready]
          (if (and select? (not= winner i))
            (st/refuse w)
            (st/accept (if ready
                         (tick (step w) run (count arms))
                         (park w run arms k (if select? s/am-any s/am-one))))))
        (st/refuse w)))))
