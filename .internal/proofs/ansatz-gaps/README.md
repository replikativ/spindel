# Ansatz 0.2.683 regressions

The DSL files use bundled Lean Init only. From the formal project, run a reproduction with the campaign's JVM wrapper.

```sh
bash ../.internal/proofs/check-formal.sh -J-Xss16m -M ../.internal/proofs/ansatz-gaps/projection-simp.clj
bash ../.internal/proofs/check-formal.sh -J-Xss16m -M ../.internal/proofs/ansatz-gaps/exists-intro.clj
bash ../.internal/proofs/check-formal.sh -J-Xss16m -M:ansatz-local ../.internal/proofs/ansatz-gaps/congr-function-universe.clj
```

- `projection-simp.clj` leaves a goal after `simp only [gap-row-ok hk2 Bool.true_or]`. The goal has reduced the key projection to `r.0`. The unapplied local equality still mentions the unreduced projection of `gap-run-key r`. The corresponding Lean 4.36 proof closes. The upgraded model hits the same issue in `dn2-of-ncw` and `old-row-of` in `spindel.v2.inv.i10`. [DSL](projection-simp.clj), [Lean](projection-simp.lean), [ansatz output](projection-simp-ansatz.log)
- `exists-intro.clj` reproduces formal notes issue 25 on 0.2.683. `exact (Exists.intro n (Eq.refl n))` fails to infer the predicate from the expected existential type. Lean 4.36 closes the corresponding proof. This also blocked the LOC1 witness draft. [DSL](exists-intro.clj), [Lean](exists-intro.lean), [ansatz output](exists-intro-ansatz.log)

- `congr-function-universe.clj` fails on `fix/simp-only-projection` at `5edf4a3e`. The elaborator cannot unify the function equality from `congrArg Bool.and h1` with `congr`'s function-equality parameter, whose type level is expressed as `imax`. The corresponding Lean 4.36 proof closes. [DSL](congr-function-universe.clj), [Lean](congr-function-universe.lean), [ansatz output](congr-function-universe-ansatz.log)

The first two DSL failures reproduced on the pinned release. The projection repro passes on the local candidate. All three Lean files type-check with Lean 4.36.0.
