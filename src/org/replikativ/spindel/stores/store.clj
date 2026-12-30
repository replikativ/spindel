(ns org.replikativ.spindel.stores.store
  "What the world-store layer needs of an external store
   (docs/engine-spec.md §9, World stores). Every function blocks until the store
   has physically finished; the layer calls them on threads of its own, which
   nobody interrupts, several at a time.")

(defprotocol Store
  (-identity [store]
    "A value that names the store and its canonical branch, the same after a restart.")
  (-head [store]
    "The version at the head of the canonical branch, nil if there is none.")
  (-view [store version f]
    "`(f view)`, `view` an immutable view of exactly `version`. Throws `gone` if the
     store does not have the version, or `f` failed on a part of it that is missing.")
  (-branch! [store branch version]
    "Makes the private branch `branch`, a string, at `version`.")
  (-write! [store branch f]
    "`(f handle)`, `handle` writing to the private branch `branch`. Returns
     [version value]: what the branch has when all that `f` did is durable, and what
     `f` returned. Throws `incomplete` if that version does not name everything `f`
     did or does not have the branch's former version in its history (V7).")
  (-remove! [store branches]
    "Removes the private branches `branches`. One that does not exist is no error.")
  (-branches [store]
    "The names of all branches."))

(defn gone
  "The exception for a version that the store does not have, or not completely."
  ([version] (gone version nil))
  ([version cause]
   (ex-info "The store does not have this version" {:type :org.replikativ.spindel.stores/version-gone :version version} cause)))

(defn incomplete
  "The exception for a write whose version would not name all of it: `why` is a keyword."
  [why message data]
  (ex-info message (assoc data :type :org.replikativ.spindel.stores/incomplete :why why)))
