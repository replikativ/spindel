structure Pending where
  value : Nat
  jobs : List Nat

def pendingStep (fuel : List Nat) (w : Nat) (js : List Nat) : Pending :=
  match fuel with
  | [] => ⟨w, js⟩
  | _ :: t => pendingStep t (w + 1) js

def jobsGone : List Nat → Bool
  | [] => true
  | _ :: _ => false

example (w j : Nat) (js : List Nat) :
    jobsGone (pendingStep [] w (j :: js)).jobs = true → False := by
  intro h
  simp [pendingStep, jobsGone] at h
