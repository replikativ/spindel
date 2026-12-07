(ns org.replikativ.spindel.diagnostics
  "Immutable snapshots for runtime diagnostics and retention tests
   (engine-spec §10, Diagnostics). Nothing here runs unless called."
  (:require [org.replikativ.spindel.impl.engine :as engine]))

(defn census
  "Counts for world `w`, read under its gate, as an immutable map:

   :worlds        entries in the family's weak world registry (every live
                  world of `w`'s family, parent and siblings included; may
                  include worlds awaiting finalizer removal)
   :runs          unretired runs of `w`; a fork not yet entered still counts
                  the inherited runs its first entry retires (T28)
   :pins          distinct rows `w` pins
   :watches       entries in `w`'s weak watch index (tokens without
                  callbacks included; may include entries awaiting removal)
   :token-index   the MVCC version index `w` keeps as an owner (§8.1):
                  {:cells n :listed n :versions n}: its forks' token cells
                  not yet pruned, the row entries they list, and the saved
                  versions of those rows. `:listed` exceeds `:versions` at
                  most by stale entries of ended cells whose prune is still
                  queued (one entry per version otherwise); available in
                  every world
   :handles       unended handle generations of the computations, tasks
                  and sources `w` created (an inherited row's count is
                  frozen at the cut and not counted)
   :rows-by-kind  registered rows by :scope, :computation, :task, :run,
                  :source, :edge, :activation, :resource and :router, the
                  root scope included; absent kinds are omitted
   :inherited-rows-by-kind
                  the computations, tasks and sources among them that `w`
                  inherited at its cut (fork = snapshot: kept until T21)
   :copies        inherited rows `w` copied to change them (kept until it
                  finishes)
   :merge-bases   fork-time baselines of a mergeable fork's changed sources
   :saved-versions
                  row versions `w` saved for its live forks
   :lineage-depth ancestors whose cuts `w` reads through
   :complete?     as `complete?`

   :handles, :rows-by-kind and :inherited-rows-by-kind need the row
   registry of a world made with `:verify-rows? true` (or `:verify? true`);
   otherwise they are nil.

   The read submits no item and drains no work, so it samples a released
   world with pending cleanup as readily as a complete one. It may be called
   from the host or from `w`'s own gate, not while processing another world
   (B7)."
  [w]
  (engine/census* w))
