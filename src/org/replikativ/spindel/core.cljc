(ns org.replikativ.spindel.core
  "Spindel's public API, used as `sp`:

   ```clojure
   (:require [org.replikativ.spindel.core :as sp])
   ```

   Worlds, sources, computations and tasks, the body macros and effects,
   sequences, combinators and pub/sub. Each name here is the implementation's
   own function (the same object, so a call costs what a direct call costs)
   or a macro forwarding the call unchanged to the implementation's macro, so
   a body compiles and gets its site ids exactly as if written against the
   implementation. The name table is `org.replikativ.spindel.impl.cps/exports`.

   The world host operations act on is selected with `with-world` and read
   with `current-world`; there is no `*world*` here.

   Several names shadow `clojure.core`: use this namespace through an alias."
  (:refer-clojure :exclude [await atom map filter keep mapcat take drop take-while partition-all
                            dedupe concat merge reduce into reductions sequence transduce cat comp for
                            remove drop-while take-nth interpose map-indexed keep-indexed distinct
                            partition-by replace partition take-last drop-last interleave cycle
                            first last count some every? group-by])
  (:require [org.replikativ.spindel.impl.engine]
            [org.replikativ.spindel.seq]
            [org.replikativ.spindel.combinators]
            [org.replikativ.spindel.pubsub]
            #?(:clj [org.replikativ.spindel.impl.cps :as ms]))
  #?(:cljs (:require-macros [org.replikativ.spindel.core]
                            [org.replikativ.spindel.impl.cps :as ms])))

(ms/export-api)
