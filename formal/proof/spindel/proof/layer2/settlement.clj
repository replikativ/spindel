(ns ^:ansatz/lean spindel.proof.layer2.settlement
  "Adapter-level lifetime of one holder. The pending list records direct child
  registrations. A successful acknowledgement removes one registration, after
  that child's own cleanup and required hooks. A failure, timeout or observation
  makes no transition. The adapter must implement atomic registration/sealing,
  truthful host acknowledgements and the child-to-parent acknowledgement step.
  Fork ids denote unique incarnations. Linking a child witness to the actual
  child history is a refinement obligation. hooksDone records acknowledgement
  once successful cleanup and required hooks have both been observed.
  This abstraction is separate from the engine's World completion relation."
  (:require [ansatz.core :as a]
            [spindel.layer2.settlement :refer :all]))

(a/theorem holder-delete-safe
  [k :- Nat, sealed :- Bool, world :- Bool, host :- Bool, pending :- (List Nat), deleted :- Bool, hooks :- Bool]
  (=> (HolderReach k sealed world host pending deleted hooks) (= deleted true)
      (And (= sealed true) (And (= world true) (And (= host true) (= pending (List.nil Nat))))))
  (intro r)
  (cases r)
  (case [start] (intro h) (cases h))
  (case [register] (intro h) (cases h))
  (case [seal] (intro h) (cases h))
  (case [world] (intro h) (cases h))
  (case [host] (intro h) (cases h))
  (case [ack] (intro h) (cases h))
  (case [hooks] (intro h) (exact (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
  (case [delete] (intro h) (exact (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

;; Construct a successful two-level close, including admission and discharge of
;; a real child entry. This also checks the safe deletion state is reachable.
(a/theorem holder-child-close []
  (HolderReach 1 true true true (List.nil Nat) true true)
  (have leaf := (HolderReach.hooks 2 (HolderReach.delete 2
                   (HolderReach.host 2 true (List.nil Nat) (HolderReach.world 2 false (List.nil Nat)
                     (HolderReach.seal 2 (List.nil Nat) (HolderReach.start 2)))))))
  (have parent := (HolderReach.register 1 (List.nil Nat) 2 (HolderReach.start 1)))
  (have released := (HolderReach.world 1 false (List.cons 2 (List.nil Nat))
                      (HolderReach.seal 1 (List.cons 2 (List.nil Nat)) parent)))
  (have retired := (HolderReach.ack 1 true true false (List.nil Nat) 2 (List.nil Nat) released leaf))
  (exact (HolderReach.hooks 1 (HolderReach.delete 1 (HolderReach.host 1 true (List.nil Nat) retired)))))
