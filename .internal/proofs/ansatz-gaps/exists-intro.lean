example (n : Nat) : ∃ m, m = n := by
  exact Exists.intro n (Eq.refl n)
