structure RunRow where
  id : Nat
  alive : Bool

structure RunKey where
  id : Nat
  alive : Bool

def runKey (r : RunRow) : RunKey := ⟨r.id, r.alive⟩

def reachMem (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => (x == h) || reachMem x t

def rowOk (xs : List Nat) (b : Bool) (r : RunKey) : Bool :=
  Bool.or (reachMem r.id xs) b

theorem rowOkOfMem (xs : List Nat) (b : Bool) (r : RunRow) (hk : reachMem r.id xs = true) :
    rowOk xs b (runKey r) = true := by
  have hk2 : reachMem (runKey r).id xs = true := hk
  simp only [rowOk, hk2, Bool.true_or]
