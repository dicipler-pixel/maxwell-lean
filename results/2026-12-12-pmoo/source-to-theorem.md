# Source-to-theorem table

Every row names the printed source, the Lean declaration, and the status label:
PROVED / CONDITIONAL / REFUTED AS STATED / EMPIRICAL / HISTORICAL / OPEN / UNREAD.

## New in this round (16 December 2026)

| ID | Source (edition, article, printed page, scan) | Claim in original notation | Translation / units | Assumptions | Lean declaration | Status | Failure mode / reviewer |
|---|---|---|---|---|---|---|---|
| N1 | Treatise II 1873, Art. 616, p. 235 (leaf n266) and 1881, p. 237 (leaf n264), eq. (5) | `F′ = μ ∭ (u/r) dx dy dz` (errata 1873: `1/μ → μ`) | Newtonian potential of the current component, Euclidean `r`, Gaussian units | compactly supported `C^∞` source | `Maxwell.truncatedKernelIntegrable`, `Maxwell.locallyIntegrable_inv_eNorm` | PROVED | none; reviewer coordinator (recompiled, axioms) |
| N2 | Treatise II 1873/1881, Art. 616–617 | potential is `C²` | convolution regularity | `ContDiff ℝ ⊤ C`, `HasCompactSupport C` | `Maxwell.contDiff_two_newtonPotential` | PROVED | none |
| N3 | Treatise II 1873, Art. 617, p. 236 (leaf n267); 1881, p. 238 (leaf n265) | `S.∇𝔄 = 0` | `div A = 0` | `div C = 0` | `Maxwell.newtonianPotentialIsSolenoidal` | PROVED | none |
| N4 | Treatise II 1873, Art. 617, p. 236; 1881, p. 238 | `∇²𝔄 = 4πμℭ` | `maxwellNabla2 P = 4π C` (his sign `∇² = −Δ`) | smooth compact support | `newtonianPotentialSolvesPoisson_of_poisson_identity` | CONDITIONAL on the diagonal identity | the singular integral at `x = y` is not in Mathlib; open |
| N5 | same | existence of 𝔄 | `art617_existence_of_poisson` applied | `div C = 0` | `art617_existence_of_poisson_identity` | CONDITIONAL on N4 | as N4 |
| N6 | Treatise I 1873, Arts. 329–330, pp. 377–381 | recovery voltage `∑ wᵢ(τᵢ−m)e^{−t/τᵢ}` rises once to a maximum then decays | `art329V s w τ m t` | finite nonempty `s`, `∑w=1`, `m=∑wτ`, `wᵢ>0`, `τᵢ>0`, some `τᵢ≠m` | `Maxwell.art329_unique_recovery_maximum` | PROVED | equal `τ`, zero weights excluded by hypotheses (see edge-case table) |
| N7 | 1866 / Niven II paper on the Constitution of Bodies (exponential sums) | a sum of `n+1` distinct real exponentials has at most `n` real zeros | `∑ cᵢ e^{−λᵢ t}` | `λ` injective, `c` pointwise nonzero | `ExponentialSums.card_zeros_expSum_succ` | PROVED | `n=0` edge case needs `c ≠ 0` as a function or `0<n`; both wrappers provided |
| N8 | same | one sign change ⇒ at most one zero | ordered coefficients | ordered rates, one cut | `Maxwell.expSum_zero_subsingleton`, `expSum_fin_zero_subsingleton` | PROVED | none |
| N9 | Treatise II 1873, Art. 617 footnote / 1881 Art. 616 (3) | `∇² = −(d²/dx²+d²/dy²+d²/dz²)` | sign convention | — | `Maxwell.maxwellNabla2` | HISTORICAL (verified on page) | — |
| N10 | Treatise II 1873 errata leaf 30 (printed p. 1) | `p. 235, eq. (5), for 1/μ read μ; and in (6) for 4π/μ read 1/(4π)` | correction of Art. 616 (5), (6) | — | `Maxwell/Statements.lean` docstring; this table | HISTORICAL (page image) | OCR would not show this; page image checked |
| N11 | Treatise II 1881, pp. 237–238 | eq. (5) `μ∭u/r`, (6) `χ = 1/(4π)∭J/r`, (7) minus sign, Art. 617 `𝔄 = μ∭ℭ/r` | second edition already corrected | — | `Maxwell/Statements.lean` wording | HISTORICAL (page image) | earlier record wrongly located these on leaves 267–268; correct leaves are 264–265 |

## Carried over (base b2c95854, unchanged by this round)

| ID | Source | Lean declaration | Status |
|---|---|---|---|
| B1 | Treatise II 1873, Art. 617 | `Maxwell.art617_solution_subsingleton`, `Maxwell.liouville_maxwellNabla2` | PROVED (uniqueness) |
| B2 | Treatise II 1873, Art. 634 eq. (16) | `Maxwell.art634_shape_needs_wire_hypothesis` | REFUTED AS STATED (needs wire hypothesis) |
| B3 | Treatise I 1873, Arts. 329–330 | `Maxwell.art329_zero`, `art329_center`, `art329_recovery`, `art330_signed`, `art330_printed_opposite`, `art330_counterexample`, `art330_negative`, `dynamical90_balance`, `dynamical90_missing_resistance` | PROVED / REFUTED (printed 330 sign) |
| B4 | Treatise I 1881, Art. 105; 1873 Art. 108 | `art105_directAction`, `art105_boxComplex`, `art105_staircase` | PROVED on boxes/polycubes (curved surfaces OPEN) |
| B5 | 1865 Dynamical Theory §§ 38–41, § 90 | `circuit_*`, `dynamical90_*` | PROVED |
| B6 | Theory of Heat XVIII pp. 263–264 | `heat_fundamental_limit` | PROVED (finite, conditional on supplied spectrum) |
| B7 | Cavendish Note 16 | `cavendish16_capacity_*` | PROVED |
| B8 | Treatise II Art. 659, 735, 334 | `art659_*`, `art735_*`, `art334_*` | PROVED |

## Open dependencies

1. **Diagonal Poisson identity** `∀ C i, ContDiff ℝ ⊤ C → HasCompactSupport C → ∀ x, maxwellNabla2 (newtonPotential C i) x = fourPi * C x i`.
   Equivalently `NewtonianPotentialShellLimit` (already reduced by `maxwellNabla2_newtonPotential_of_shellLimit`).
2. Art. 616's gauge-choice existence (`Art616GaugeChoiceAvailable`), equivalent to 1 by
   `art616GaugeChoiceAvailable_of_poissonSolver` / `poisson_solvable_of_gaugeChoiceAvailable`.
3. Art. 617 uniqueness+existence (`Art617Uniqueness`), reduced to 1 by
   `art617Uniqueness_of_exists` + `art617_existence_of_poisson_identity`.
4. Art. 634 current side (needs distributional current); Art. 105 curved surfaces (needs surface measure);
   Art. 329/330 edge cases: equal `τ` (excluded by `∃ τᵢ ≠ m`), zero weights (excluded by `wᵢ > 0`),
   perfect insulator `k→0` (not formalized), altered preparation (not formalized); Art. 377 vs 644;
   gravity § 82.
