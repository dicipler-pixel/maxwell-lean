# Restart file

State: branch `openmath/maxwell-pmoo` off `b2c95854c48150ab993c1739886475ce7bb12ab8`, working tree
carries the two new modules and the report. `main` untouched (`36251da8…`).

Trap recorded from 12–16 December: `lean`/`lake` on `PATH` were Lean 4.35.0 while the repository's
`.lake` holds 4.36.0-rc2 oleans; running `lake` (4.35) in the repository re-materialises the
dependencies and removes the 4.36 build tree. Install `leanprover/lean4:v4.36.0-rc2` with elan and
call that `lake` explicitly (here: `ELAN_HOME=$PWD/.scratch/elan`).

## Next three actions

1. **Close the diagonal Poisson identity** `∀ C i, ContDiff ℝ ⊤ C → HasCompactSupport C → ∀ x,
   maxwellNabla2 (newtonPotential C i) x = fourPi * C x i` (open; the only input left for
   `NewtonianPotentialSolvesPoisson` and hence for `Art617Uniqueness` and
   `Art616GaugeChoiceAvailable`). Two concrete routes left partial files in the swarm:
   - `m4/HeatNewton.lean`: heat/Gamma mollifier `K_T` with `maxwellNabla2_truncatedNewtonHeat`
     and `integral_newtonHeatMollifier = fourPi`; remaining is the local `L¹` and convolution limit.
   - `m2/Radial.lean` + `m1/Regularized.lean`: regularised kernel `k_ε = (sq z + ε²)^{-1/2}` with
     `maxwellNabla2_regKernel = 3ε²(sq x+ε²)^{-5/2}` and `∫ radialMollifier = fourPi`; remaining is
     the `ε → 0` identification with `newtonPotential` and the diagonal peak limit.
2. **Re-run the full integrated verification** on the new head once the toolchain is restored:
   `lake build`, `bash scripts/check_axioms.sh`, `bash scripts/replay_all.sh`,
   `python3 scripts/check_sources.py`, `python3 docs/reading/test_I.py`, `git diff --check`.
3. **Push the topic branch for review** (`openmath/maxwell-pmoo`) without touching `main`, then
   continue the remaining lanes in source order: Art. 634 weak pairing (distributional current),
   Art. 105 curved surfaces, Art. 329/330 equal-τ and zero-weight edge cases, Art. 659/802–805,
   Art. 377/644, gravity § 82; and the reading lanes: 1881 II errata, page-level reading beyond the
   27 checked pages (see `docs/reading/coverage.csv`).
