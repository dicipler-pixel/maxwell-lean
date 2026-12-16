# Maxwell · Open Math run report (base `b2c95854`)

**Verdict, first page.** On the requested base `b2c95854c48150ab993c1739886475ce7bb12ab8` the local
record is reproduced (22 modules, 311 audited declarations, 5846-job build, full replay, standard
axioms only). Two new modules add 39 audited declarations, bringing the library to **24 modules,
350 audited declarations**:

* **PROVED unconditionally** (Arts. 616–617, kernel): `TruncatedKernelIntegrable`,
  `contDiff_two_newtonPotential` (the `C²` half of `NewtonianPotentialSolvesPoisson`) and
  `NewtonianPotentialIsSolenoidal`.
* **PROVED unconditionally** (Arts. 329–330 and exponential sums): the unique positive-time
  recovery maximum `art329_unique_recovery_maximum`; the zero bounds
  `card_zeros_expSum_succ` (`n+1` distinct decaying exponentials ⇒ at most `n` zeros) and
  `expSum_zero_subsingleton` / `expSum_fin_zero_subsingleton` (one sign change ⇒ at most one zero).
* **Still OPEN**: the single diagonal identity
  `∀ C i, ContDiff ℝ ⊤ C → HasCompactSupport C → ∀ x, maxwellNabla2 (newtonPotential C i) x = 4π C x i`.
  It is now the *only* missing input of `NewtonianPotentialSolvesPoisson` and (through the existing
  reductions) of `Art617Uniqueness` and `Art616GaugeChoiceAvailable`.
* `main` is untouched. Work is on the branch `openmath/maxwell-pmoo` in three commits on top of
  `b2c95854` (one per mathematical result plus the report bundle), pushed as a **fresh topic
  branch** for review only; nothing is merged.

## Base (before editing), reproduced

| Item | Value |
|---|---|
| Commit | `b2c95854c48150ab993c1739886475ce7bb12ab8` (branch `codex/maxwell-absorption-20261212`) |
| `lean-toolchain` / Mathlib | `leanprover/lean4:v4.36.0-rc2` / `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` |
| Modules under `Maxwell/` | 22 (+ root `Maxwell.lean`) |
| Audited declarations | 311 (`scripts/Axioms.lean` 311 `#print axioms`; `docs/reading/Proofs.md` 311 entries) |
| Build | `lake build`: 5846 jobs, exit 0 (`build.txt`) |
| Checks | `check_axioms.sh`, `replay_all.sh` (22/22 PASS), `check_sources.py`, `test_I.py`, `git diff --check`: all exit 0 (`verify.txt`) |

Environment note: the VM's default `lean`/`lake` were Lean 4.35.0 and could not read the 4.36-rc2
oleans; `leanprover/lean4:v4.36.0-rc2` was installed with elan and used explicitly. (Running the
4.35 `lake` in this repository re-materialises dependencies and clears the 4.36 build tree; that
happened during the run, and the cache/build was restored with `lake exe cache get && lake build`.)

## After integrating this round

| Item | Value |
|---|---|
| Modules | 24 (`+ Maxwell/Treatise/NewtonianPotentialKernel.lean`, `Maxwell/Treatise/ExponentialRecovery.lean`) |
| Audited declarations | 350 (= 311 + 11 + 28), `scripts/check_axioms.sh` → `axiom audit passed: 350 theorems, standard axioms only` |
| Build | `lake build`: 18288 jobs, exit 0 (`full-verify.txt`) |
| `scripts/check_axioms.sh` | exit 0, 350 reports, only `propext`, `Classical.choice`, `Quot.sound` (`check_axioms_full.txt`) |
| `scripts/replay_all.sh` | exit 0, 24/24 PASS (`replay_full.txt`) |
| `scripts/check_sources.py` | exit 0; 24 records: 16 OK, 8 PARTIAL (OCR damage; human check), 0 MISS |
| `docs/reading/test_I.py` | exit 0 |
| `git diff --check`, placeholder grep, `^\s*axiom` grep | clean |

All logs are in this directory (`full-verify.txt` holds the single integrated run with the exact
commands and exit codes; `check_axioms_full.txt`, `replay_full.txt` are its full outputs).
Earlier failed attempts caused by the 4.35 `lake` on the default PATH are preserved too
(`build2.txt`, `rebuild.txt`, `verify-integrated.txt`).

## Files changed

| File | Change |
|---|---|
| `Maxwell/Treatise/NewtonianPotentialKernel.lean` | **new**, 11 declarations: kernel integrability, `C²`, solenoidality, and the reductions of `NewtonianPotentialSolvesPoisson` / Art. 617 to the single identity |
| `Maxwell/Treatise/ExponentialRecovery.lean` | **new**, 28 declarations: exponential-sum zero bounds (`ExponentialSums`), one-sign-change uniqueness, the unique Art. 329 recovery maximum |
| `Maxwell.lean` | imports the two new modules |
| `scripts/Axioms.lean` | 39 new `#print axioms` lines (311 → 350) |
| `scripts/check_axioms.sh` | joins pretty-printer continuation lines before parsing (long names wrapped and were mis-parsed) |
| `docs/reading/Proofs.md` | 39 new declaration links (350 entries), sections in path order |
| `docs/reading/README.md`, `README.md` | counts 311 → 350; table rows for the new results; Art. 617 status now "reduced to one identity" |
| `docs/reading/coverage.py`, `coverage.csv`, `scan_meta.json`, `page-checks-616-617.md` | coverage ledger + page-image checks |
| `results/2026-12-12-pmoo/*` | this report, task board, source-to-theorem table, restart file, logs, reading findings |

## Proofs (what the new modules contain)

### `Maxwell/Treatise/NewtonianPotentialKernel.lean` (11 declarations, imports `NewtonianPotentialC1`)

1. `truncatedKernelIntegrable : TruncatedKernelIntegrable` — for every real `R`, the truncated
   Euclidean kernel `z ↦ (1/eNorm z)·1_{eNorm z ≤ R}` is integrable. The statement keeps `eNorm`;
   the integrand is dominated by `1/‖z‖` (using `norm_le_eNorm`) on the sup-norm ball of radius
   `R+1`, and `integrableOn_ball_of_norm_le_rpow` with exponent `−1` (integrable in dimension 3)
   closes it. `R ≤ 0` is included (the support is null).
2. `locallyIntegrable_inv_eNorm` — local integrability of `1/eNorm`, from the truncations.
3. `contDiff_two_newtonPotential` — the potential of a smooth compactly supported source is `C²`
   (convolution with a locally integrable kernel: `HasCompactSupport.contDiff_convolution_left`).
4. `newtonPotential_eq_convolution`, `pd_newtonPotential_of_locallyIntegrable` — first partial
   derivatives with the derivative on the source.
5. `newtonianPotentialIsSolenoidal : NewtonianPotentialIsSolenoidal` — if `div C = 0`, the
   potential is solenoidal. Unconditional.
6. `newtonianPotentialSolvesPoisson_of_poisson_identity` — the `C²` conjunct being proved, the one
   identity `maxwellNabla2 (newtonPotential C i) x = 4π C x i` now implies
   `NewtonianPotentialSolvesPoisson`.
7. `art617_existence_of_poisson_identity` — feeds that into `art617_existence_of_poisson` (with
   `newtonianPotentialIsSolenoidal`), so Art. 617 existence needs only the identity.

### `Maxwell/Treatise/ExponentialRecovery.lean` (28 declarations)

* `ExponentialSums.exists_deriv_zero_finset`, `hasDerivAt_expSum`,
  `card_zeros_expSum_succ` (`a c : Fin (n+1) → ℝ`, `a` injective, `c` pointwise nonzero ⇒ every
  finite zero set has card `≤ n`), `card_le_pred_of_expSum_eq_zero` (with `0 < n`),
  `card_le_pred_of_expSum_eq_zero_of_ne_zero` (function-nonzero form, no `0 < n` side condition;
  the `n = 0` case is vacuous).
* One sign change: `expSum_eq_pos_sub_neg`, `expSum_zero_subsingleton`,
  `expSum_zero_subsingleton_of_pos_slow`, `expSum_fin_zero_subsingleton` (ordered `Fin n` form
  with a cut `p`).
* Art. 329: `art329V`, `art329D`, `hasDerivAt_art329V`, `continuous_art329V`,
  `tendsto_art329V`, `art329D_zero_unique`, `art329_exists_slope_samples`,
  **`art329_unique_recovery_maximum`**: under `s.Nonempty`, `∑ w = 1`, `∑ w τ = m`, all `w i > 0`,
  all `τ i > 0`, some `τ i ≠ m`, there is exactly one `z > 0` with `HasDerivAt V 0 z`; `V′ > 0`
  on `(0, z)`, `V′ < 0` on `(z, ∞)`, `V′ ≠ 0` elsewhere, and `V t < V z` for every positive
  `t ≠ z`. (Existence uses `art329_zero`, `art329_recovery` and the mean value theorem, not
  Jensen/Tauber estimates; uniqueness is the one-sign-change theorem applied to `V′`.)

## Independent review (coordinator)

Each accepted swarm submission was recompiled on 4.36.0-rc2 against the repository oleans
(logs in `checks/`), its `#print axioms` re-read, and its proof re-derived: the kernel proof was
checked by the coordinator from the source text; the Art. 329 proof reduces to `V′ = D(m − A)` with
`D > 0` and `A` strictly increasing (variance identity) and to the one-sign-change bound at the
cut `τ = m`. Statements were compared with `Maxwell/Basic.lean`, `Maxwell/Treatise/NewtonianPotential.lean`
and `Maxwell/Statements.lean`: `eNorm` is kept (no norm swap), `maxwellNabla2 = −Δ` is kept, and no
theorem assumes a solver or a shell limit.

## Failed attempts and refutations (preserved)

* Art. 617 uniqueness alone via an energy/Liouville argument (swarm m1, d5): adds nothing; the
  repo's existing `art617_solution_subsingleton` already proves uniqueness, existence is the gap.
  Direction abandoned.
* Fourier / Hodge–Helmholtz construction of the gauge (m7, d8): Mathlib has no such solver;
  reproduces the full Poisson problem with extra transfer machinery. Abandoned.
* Spherical-average excision and second-difference routes (m2 d4, m1 d6, m7): produced partial
  lemmas (`Radial.lean`: `maxwellNabla2` of the regularised kernel `= 3ε²(sq x + ε²)^{-5/2}`),
  no completion of the diagonal limit; run ended.
* Heat/Gamma mollifier (m4 d9): `HeatNewton.lean` proves the Gamma representation of `1/eNorm`,
  `maxwellNabla2_truncatedNewtonHeat`, and `integral_newtonHeatMollifier = 4π`; the `T → 0`
  convolution limit was not completed.
* Regularised kernel (m1): `Regularized.lean` proves `∫ radialMollifier = 4π`; `ε → 0`
  identification not completed.
* Total positivity / Chebyshev-system route for the zero bound (m3 d3): such a theorem is absent
  from Mathlib and equivalent to the zero bound; abandoned as a duplicate of the Rolle induction.
* Existing refutations retained: `art634_shape_needs_wire_hypothesis` (Art. 634 false as stated),
  `art330_printed_opposite` / `art330_counterexample` (printed Art. 330 sign), `art641_force_needs_art403`.

## Edition corrections (page images, 12–16 Dec 2026)

Details in `reading-findings-1881-1873.md` and `docs/reading/page-checks-616-617.md`.

* **1873 vol. II, p. 235 (leaf n266)**: prints (5) `F′ = (1/μ)∭u/r`, (6) `χ = (4π/μ)∭J/r`,
  (7) `F = F′ + dχ/dx` (plus sign). **Errata leaf n30 (printed p. 1)**: "p. 235, equations (5),
  for 1/μ read μ; and in (6) for 4π/μ read 1/(4π)" (also p. 222 `𝔄 → −𝔄`). Leaf n31 starts at
  p. 277 and has no p. 235 item.
* **1873 vol. II, p. 236 (leaf n267)**: Art. 617 prints `∇²𝔄 = 4πμℭ`, `S.∇𝔄 = 0`, and
  `𝔄 = (1/μ)∭ℭ/r` — inconsistent with its own `4πμℭ`; not corrected on either errata leaf.
* **1881 vol. II, p. 237 (leaf n264)**: (5) `μ∭u/r`, (6) `χ = (1/(4π))∭J/r`, (7) `F = F′ − dχ/dx`
  (minus sign); **p. 238 (leaf n265)**: Art. 617 prints `𝔄 = μ∭ℭ/r`; Art. 618 symbol table starts
  there (Fraktur-G row not on that page; next page unchecked).
* Offset controls: `electricandmagne02maxwrich` printed = leaf − 31 (n236 = p. 205, n266 = p. 235,
  n267 = p. 236); `treatiseonelect02maxwrich` printed = leaf − 27 (n264 = p. 237, n265 = p. 238,
  n267 = p. 240 Art. 619). The earlier note locating 1881 Arts. 616–617 on leaves 267–268 was wrong.
* 1881 vol. II errata: **not checked** (UNREAD).

## Coverage ledger (full table in `docs/reading/coverage.csv`)

* 14 cited scans; Archive metadata `imagecount` sums to 6092 images (not printed pages); 101 index
  entries, 30 + 31 chapter-concordance rows, 162 source entries in total.
* Page-image checks: **27** pages across the 14 scans (previous record: 18). Per scan checked:
  Niven I 3, Niven II 1, Treatise I 1873 2, Treatise II 1873 5, Treatise I 1881 1, Treatise II 1881 8,
  1865 paper 1, Saturn 0, Heat 1, Matter and Motion 0, Elementary Treatise 2, Cavendish 1,
  standards 1, Life 1.
* Reading level: index/survey with selected image checks. **No scan is continuously read**; exact
  unread printed-page ranges (per scan, complement of the checked pages within `imagecount`) are
  the `unread_ranges` column of `coverage.csv` (truncated after 12 ranges per scan there).
* Resumable cursor: start with `treatiseonelect02maxwrich` leaves 266 onward (Art. 618 table
  continuation; printed p. 239+), then the 1881 errata, then `electricandmagne02maxwrich` from
  leaf 268 (printed p. 237, following Art. 617). Untouched: Saturn's Rings, Matter and Motion.
* Source matches: `check_sources.py` reports 24 records, 16 OK, 8 PARTIAL (OCR damage needing a
  human: `art111_energy, art105_1881, art645, art636, art574_575, art590, dyn1865_s57_58,
  art616`), 0 MISS. `atreatiseonelec02thomgoog` is still cited in essays but absent from
  `sources.csv`.

## Open dependencies

1. Diagonal Poisson identity (above), equivalently `NewtonianPotentialShellLimit`.
2. Art. 616 gauge choice and Art. 617 existence/uniqueness in their `Statements.lean` form: both
   now depend only on 1 (`art616GaugeChoiceAvailable_of_poissonSolver`,
   `poisson_solvable_of_gaugeChoiceAvailable`, `art617Uniqueness_of_exists`,
   `art617_existence_of_poisson_identity`).
3. Art. 634 current side (distributional current/wire limit); Art. 105 curved surfaces (surface
   measure missing in Mathlib); Art. 329/330 edge cases (equal `τ`, zero weights, perfect
   insulator, altered preparation); Art. 377 vs 644; gravity § 82; Arts. 331–332, 659, 802–805.
4. Remaining reading lanes (section 3–4 of the orders): see `task-board.md` and `restart.md`.

## Restart

See `restart.md` (next three actions) and `task-board.md` (assignee/file/status per lane).
