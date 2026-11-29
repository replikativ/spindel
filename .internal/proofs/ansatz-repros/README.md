# Ansatz candidate reproductions

## Simplification of a recursive result projection in a hypothesis

The candidate at `5edf4a3e` leaves an open goal after
`(simp [pending-step jobs-gone] at h)`. The remaining hypothesis contains a
list recursor applied to the unresolved projection of
`pending-step [] w (j :: js)`. Lean 4.36.0 reduces that projection and
closes the goal with the same simp set. Both scripts need only Lean Init.

The proof of `l2-measure-cascade-retirement` uses conversion in its empty-fuel
case. The recursive definitions and their computation rules are unchanged.

From the repository root, with the candidate selected by `:ansatz-local`:

```sh
bash .internal/proofs/check-formal.sh -J-Xss16m -M:ansatz-local ../.internal/proofs/ansatz-repros/simp-cascade-hypothesis.clj
lean +leanprover/lean4:v4.36.0 .internal/proofs/ansatz-repros/simp-cascade-hypothesis.lean
```

The [direct existential introduction reproduction](../ansatz-gaps/exists-intro.clj)
from the previous round also applies to the nested witness in the LOC proof.
The checked proof introduces its existential and conjuncts separately.
