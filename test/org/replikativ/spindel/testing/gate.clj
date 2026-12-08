(ns org.replikativ.spindel.testing.gate
  "Holding a world's gate in a test, as a host item would, so that host
   operations of other threads queue behind it. Every hold is released by
   `with-held-gate`: a raw unlock skips the hand-off every gate holder owes
   (H2), so a drainer that lost the gate to the hold leaves the queued work
   stranded."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]))

(defn held-gate*
  "See `with-held-gate`."
  [w release f]
  (let [lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [v (try (f)
                 (catch Throwable t
                   (#'engine/unlock-gate! w lk)
                   (throw t)))]
      (case release
        :handoff (#'engine/unlock-gate! w lk)
        ;; a bounded turn on this thread, then the engine's release
        :turn (#'engine/process-held! w lk)
        :strand (hs/unlock! lk))
      v)))

(defmacro with-held-gate
  "Runs `body` holding world `w`'s gate (this thread's host operations on
   `w` run inline, other threads' queue), then releases it and returns the
   body's value. `(with-held-gate [w] ...)` releases through the engine's
   release, which hands off (H2): queued work gets a drainer.
   `(with-held-gate [w :turn] ...)` first runs a turn of `w` on this thread
   (the queued items, as `process!` would after the release), and throws
   what the turn throws. `(with-held-gate [w :strand] ...)` releases without
   a hand-off, leaving queued work with no drainer, the state a drainer
   leaves that has not started yet: the test owes the drain (its own call's
   turn, or `process!`). A throw of `body` always releases with the hand-off."
  [[w release] & body]
  `(held-gate* ~w ~(or release :handoff) (fn [] ~@body)))
