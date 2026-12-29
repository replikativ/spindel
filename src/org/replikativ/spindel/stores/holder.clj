(ns ^:no-doc org.replikativ.spindel.stores.holder
  "V9 and V10 (docs/engine-spec.md §9, World stores): who answers for private
   branches and operations, and when they are removed. The state of a holder is
   an immutable value and every change of it a pure function here."
  (:refer-clojure :exclude [remove]))

(defn initial
  "`before` and `after` are the host's actions, functions without arguments, that run
   before the branches are removed and after."
  [{:keys [before after]}]
  {:sealed? false
   :anchor nil              ; the world, from its construction to its completion
   :world nil               ; its id
   :anchor-done? false      ; it has completed, or there will be none
   :children {}             ; id -> holder
   :operations {}           ; id -> what it does
   :stores {}               ; registration -> store
   :branches {}             ; registration -> the names of its branches
   :before before
   :after after
   :working? false          ; a thread has claimed the deletion
   :failure nil             ; {:step :error} of the step that is owed
   :deleted? false})

(defn enter-operation [state id what] (if (:sealed? state) state (assoc-in state [:operations id] what)))
(defn leave-operation [state id] (update state :operations dissoc id))
(defn enter-child [state id child] (if (:sealed? state) state (assoc-in state [:children id] child)))
(defn leave-child [state id] (update state :children dissoc id))
(defn note-branch "An operation in the holder is about to make `branch`." [state registration branch]
  (update-in state [:branches registration] (fnil conj #{}) branch))
(defn add-store [state registration store] (update-in state [:stores registration] #(or % store)))
(defn seal [state] (assoc state :sealed? true))
(defn anchor "Not if the construction was given up." [state world id]
  (if (:anchor-done? state) state (assoc state :anchor world :world id)))
(defn anchor-done "V10.1, for a holder without an anchor from the start." [state]
  (assoc state :sealed? true :anchor-done? true :anchor nil))

(defn give-up "There will be no anchor, unless there is one already." [state]
  (if (:anchor state) state (anchor-done state)))
(defn owes-release? "Whether the world still has to be asked to close, or has not completed." [{:keys [sealed? anchor]}]
  (and sealed? (some? anchor)))

(defn deletable? "The three conditions of V10." [{:keys [sealed? anchor-done? operations children]}]
  (and sealed? anchor-done? (empty? operations) (empty? children)))

(defn claim [state]
  (if (and (deletable? state) (not (:working? state)) (not (:failure state)) (not (:deleted? state)))
    (assoc state :working? true)
    state))

(defn next-step "What the claimed deletion does next." [{:keys [before branches after]}]
  (cond before [:before before]
        (seq branches) (into [:remove] (first branches))
        after [:after after]
        :else [:finish]))

(defn step-done [state [step registration]]
  (case step
    (:before :after) (assoc state step nil)
    :remove (update state :branches dissoc registration)
    :finish (assoc state :deleted? true :working? false :stores {})))

(defn step-failed [state [step registration] error]
  (assoc state :working? false :failure (cond-> {:step step :error error} (= :remove step) (assoc :registration registration))))

(defn retry [state] (assoc state :failure nil))
