# Maxwell in print and in Lean

Jeromie Beasley · Research record · 12 December 2026

**Where does the past survive?** In *Theory of Heat* XVIII, pp. 263–264, Maxwell gives a direct answer for cooling. After removing the final temperature, a distribution can be expanded into modes. Each loses a fixed proportion in equal time. If a slow component is present, the faster ones eventually become negligible beside it. The next paragraph runs time backward. The details that vanish first are the ones that become most sensitive to errors in the present measurement.

[Read the page](https://archive.org/details/theoryofheat00maxwrich/page/264/mode/1up) · [Check the finite version](../../Maxwell/Heat.lean) · [See every audited declaration](Proofs.md)

The formalization takes one observation of a finite sum. After factoring out the slow exponential, the limit is its coefficient. A zero coefficient is allowed. A thermometer on a node, a symmetric difference that cancels the first mode, or an initial state missing that mode can hide the expected leader. A slow rate alone cannot predict a particular reading.

## Reading routes

| Source | What to look for |
|---|---|
| [Scientific Papers I](niven1.md) | Entries I–XXVI and two unnumbered problems. Geometry, optics, colour, elasticity, stability, gases, field theory and frames |
| [Scientific Papers II](niven2.md) | Entries XXVII–CI. Viscosity, feedback, persistence, graphical statics, thermodynamics, history and harmonic analysis |
| [Treatise I](treatise1.md) | Preliminary discussion and 25 chapters, 1873 and 1881. Includes the 1892 check on absorption |
| [Treatise II](treatise2.md) | 31 chapters in both editions. Magnetism, current systems, energy, sheets, light and rival models |
| [Five books and separate printings](books.md) | Heat, mechanics, elementary electricity, Saturn and the 1865 field paper |
| [Experiments, editorial work and life](archive.md) | Electrical standards, the Cavendish edition and Campbell and Garnett’s biography and letters |

[Scan and transcript hashes](sources.csv) · [101 opening locations](index.csv) · [Volume I comparison](concordance_I.csv) · [Volume II comparison](concordance_II.csv)

These notes cover the structure of 14 downloaded volumes, with selected continuous readings, chapter surveys, computer comparisons and page checks. The books include overlapping editions and works by other authors. Each essay records its own scope. Entries that propose a proof are plans unless the exact theorem appears in the [register](Proofs.md). The collection still needs continuous reading and image-level verification of the remaining derivations, tables and plates. The [Foundation bibliography](https://clerkmaxwellfoundation.org/PUBLISHED_SCIENTIFIC_PAPERS.pdf) also identifies material outside Niven. The [Harman correspondence](https://content.www.wellcomecollection.org/works/vq5tfrvw), uncollected reports, letters and manuscripts remain open. A reference to a paper is not a completed reading.

## What survived a proof check

The new modules add 27 named results (12 December 2026); the 16 December additions in `NewtonianPotentialKernel.lean` and `ExponentialRecovery.lean` add 39 more, for 350 audited declarations. Read the hypotheses of each declaration before using its conclusion. Maxwell’s models and experiments provide the inputs. The proofs check consequences and, in two cases, identify incompatible intermediate formulas.

| Source and file | Count | Scope of the result |
|---|---:|---|
| [Theory of Heat XVIII](../../Maxwell/Heat.lean) | 1 | The finite leading-mode limit, conditional on the supplied spectrum |
| [1865 coupled circuits](../../Maxwell/Circuits.lean) | 3 | The discriminant, negativity and two distinct decay rates for passive positive-definite circuits with nonzero coupling |
| [Arts. 329–330 and §90](../../Maxwell/Treatise/Absorption.lean) | 9 | Zero initial voltage, centering, strict recovery, sign and counterexample, and the internal resistance in the earlier balance |
| [Two-run comparison](../../Maxwell/Treatise/RecoveryArea.lean) | 3 | Integration of the voltage curve, variance formula and relation to loaded discharge |
| [Art. 334](../../Maxwell/Treatise/Release.lean) | 3 | The halving protocol implies each discharge, exact remaining budget and limiting total |
| [Art. 659](../../Maxwell/Treatise/CurrentSheet.lean) | 3 | Boundary derivative, time dependence and receding image for a single separated mode |
| [Art. 735](../../Maxwell/Treatise/TurningPoints.lean) | 2 | Three alternating readings determine a fixed centre under a common attenuation ratio |
| [Cavendish edition, Note 16](../../Maxwell/Cavendish.lean) | 3 | A distant grounded condenser increases the model capacity when the coupling is nonzero and the stated inequalities hold |
| [Arts. 616–617, Newtonian kernel](../../Maxwell/Treatise/NewtonianPotentialKernel.lean) | 11 | Euclidean truncation integrability, `C²` potential, solenoidality from `div C = 0`, and the reduction of Art. 617 to the one diagonal Poisson identity |
| [Arts. 329–330, exponential sums](../../Maxwell/Treatise/ExponentialRecovery.lean) | 28 | At most `n` zeros for `n+1` distinct decaying exponentials, one-sign-change uniqueness, and the unique positive-time recovery maximum |

## One measurement predicts another

Prepare identical stratified capacitors twice. Charge each to steady voltage V, then apply the same instantaneous short. In the first run leave the terminals open. In the second immediately connect the external resistance. Exclude the short itself from the signed charge Q and call the combined internal and external resistance D.

For positive layer times τᵢ and positive weights wᵢ proportional to reciprocal capacitance, normalized to sum to one, write m = Σ wᵢτᵢ. The new theorem chain gives

    ∫₀∞ V_open(t) dt = (V/m) Σ wᵢ(τᵢ−m)² = −D Q.

The equality compares two preparations of the same model. It is a modern deduction. It assumes (24) and the normalized final-state balance from (29). No raw trace was fitted. A failure of the equality in data would call for checking the charge preparation, leakage, loading, lost tail and layer model. A match alone cannot identify the internal mechanism.

For two unit capacitances and resistances 1 and 4, take V = 1 and load resistance 5. The area is 0.9. Total resistance is 10 and the signed Q is −0.09. In 1873 and 1881 equation (30) has the opposite sign to the substitution into (29). Equation (31) agrees with (29). In the 1892 edition the sign changes. The same later edition contains a pairwise argument in an editorial note. Its printed coefficient is examined separately in [the exact arithmetic comparison](test_I.txt). There is no priority claim for the pairwise idea.

## Still open or outside a mathematical proof

- [Statements](../../Maxwell/Statements.lean) retains the five named targets. Gauge choice and vector-potential existence need further analysis. The uniqueness half of Art. 617 is established. Art. 634 needs a relation between the volume current and actual wires. Magnetic neutrality and a universal lower energy bound need source or field assumptions.
- An infinite heat expansion, arbitrary sheet uniqueness, and the single-peak property have no formal proof here. No result about rulers is imported into Maxwell's claims.
- The wire reversal, apparent resistance ratios and electrode measurements are historical reports. The reconstruction in Art. 735 tests a fixed equilibrium. A moving centre calls that assumption into question.
- The [verification record](../../results/2026-12-12/README.md) distinguishes compiler checks, kernel replay, textual matching and exact arithmetic. Each answers a different question.
