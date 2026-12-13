# Maxwell’s Treatise, volume II • Where a measurement can hide a state

I compared the [1873 printing](https://archive.org/details/electricandmagne02maxwrich) and [1881 second edition](https://archive.org/details/treatiseonelect02maxwrich) across all 31 chapters, Arts. 371–866. I read the article inventories and selected arguments, compared sequences of words across every chapter body and checked additional passages where the editions diverged. This is chapter-level coverage. The OCR loses equations, signs and diagrams. I have not close-read all 496 numbered articles, checked every page image or independently reconstructed every derivation. A large block after the 1881 index is publisher material. Reading addresses below are one-based lines in the supplied OCR, counting blanks. Article and printed page numbers take precedence.

## A correction that changes how to prove the moving-image formula

**Art. 659, 1873 p. 267 and 1881 p. 271.** On an infinite uniformly conducting plane with external action removed, the magnetic effect on the positive side recedes as if a maintained source moved away at speed R. In Maxwell’s notation, with horizontal variables suppressed,

    P(z,t) = P(z+Rt,0).

The 1881 bracketed note on [p. 271](https://archive.org/details/treatiseonelect02maxwrich/page/271/mode/1up), lines 16595–16602, checked against PDF page 299, says the derivation of equations (20) and (22) holds only **at the surface**. The proposed solution passes a stronger test by satisfying (22) away from it too. Imposing the transport law everywhere at the outset would bypass the interesting step.

I checked the note’s reference against [Niven II, paper XLIX, §§24–25, pp. 294–295](https://archive.org/details/scientificpapers02maxwuoft/page/295/mode/1up), lines 15075–15110. Maxwell’s earlier argument discounts freely decaying currents from the distant past. For an initial-value problem the initial amplitude needs to remain explicit. In particular a perfect conductor, R = 0, has no such forgetting. The note following paper XLIX also asks why electrodes can collect current in a plane with no scalar potential differences. The remainder of the measuring circuit can itself undergo induction, lines 15144–15155.

### What the Lean result proves

Assume one separated positive-side profile P(z,t) = A(t) exp(−κz) with horizontal factor suppressed. The smooth extension on the positive side has normal derivative −κA(t) at zero. Assume continuity on nonnegative time and a right derivative A′(t) = R ∂zP(0,t). Consequently the right derivative of A(t) exp(Rκt) vanishes. Constancy on [0,t] gives

    A(t) = A(0) exp(−Rκt)
    P(z,t) = P(z+Rt,0).

The three Lean names are Maxwell.art659_normal, Maxwell.art659_amplitude and Maxwell.art659_image. The physical attenuation interpretation requires R>0 and κ>0. The equalities themselves also hold in the zero-rate cases. For a planar Fourier component of a harmonic extension in the upper half-space, the normal profile solves f″=|k|²f. The decaying branch has κ=|k|. This last identification, the Fourier decomposition and general PDE uniqueness sit outside these Lean results.

**A useful further test.** A phase-resolved single mode measured at two heights separated by d has ratio exp(−κd). At a fixed height its time ratio after an interval h is exp(−Rκh). If d=Rh the ratios agree. Use nonzero amplitudes and a common calibration. With several modes the translation law still adds linearly, but taking the logarithm of a sum need not give a constant decay rate. The heights test translation even when the modal mixture changes.

**Bulk contrast.** At Art. 803 Maxwell says greater conductivity lengthens the time required for a fixed stage of diffusion and doubling length quadruples it. A threshold-based apparent velocity varies with the threshold. An unforced sheet mode at half the wavenumber survives twice as long, while a bulk diffusion mode survives four times as long. See 1873 lines 23617–23644. These predictions refer to different geometries and different equations.

## Six edition checks before extending the formalization

1. **Art. 566, positivity.** Read 1873 lines 12069–12095 alongside the errata at 1608–1611 and 1881 lines 12120–12156. The first text uses all principal minors. Its erratum offers a shortcut using nonnegative leading determinants. That shortcut fails for general singular symmetric matrices. For example take the rows (1,1,2), (1,1,2), (2,2,1). All diagonal entries are positive. Leading minors are 1, 0, 0. Yet (1,0,−1) yields quadratic form −2. If invertibility is required separately this witness is excluded. The 1881 text uses strict positivity and successive deletion, confirmed from its p. 194 image (PDF page 222). A formal development should distinguish semidefinite energy from the strictly positive case where momentum and velocity can be interconverted without a nullspace.
2. **Art. 616.** The 1873 printed errata at scan PDF page 31 explicitly instruct the reader to change the coefficient 1/μ to μ in p. 235 equation (5), and 4π/μ to 1/(4π) in (6). I checked the page image. This is stronger evidence than dimensional reconstruction alone. The erratum names p. 235. Direct image comparison shows that [1873 p. 236](https://archive.org/details/electricandmagne02maxwrich/page/236/mode/1up) (PDF page 268) prints 1/μ in Art. 617. [1881 pp. 237–238](https://archive.org/details/treatiseonelect02maxwrich/page/237/mode/2up) (PDF pages 265–266) print μ in Art. 616 equation (5), χ = (1/(4π))∫ J/r dV in (6), and μ multiplying the vector integral in Art. 617. Thus the second edition already supplies the corrected normalization. Both printings define J = div A and use the sign convention ∇² = −Δ. Equation (7) changes from **plus** in 1873 p. 235 to **minus** in 1881 p. 237. In the second printing A = A′ − grad χ, so the solenoidal representative is A′ = A + grad χ. Indeed div A′ = J + Δχ = 0. The printed decomposition and the operation of gauge fixing go in opposite directions. The handwritten marginal note in the scan is separate from the print.
3. **Arts. 389 and 632.** A bracketed 1881 Appendix I to IV.XI, lines 15967–16027, derives a note from a Maxwell letter to Chrystal. The two reciprocal cross terms each carry one half. Rigid self terms are held constant. In the weak induced case the magnetization itself fades as the magnet moves away. For scalar m=χH, the work magnitude from H₀ to zero is χH₀²/2, compared with χH₀² for a moment fixed at χH₀. These are distinct preparations at the same initial reading.
4. **Arts. 639–640.** Appendix II, 1881 lines 16030–16085, raises an objection to transferring a scalar-potential derivation to a region carrying current. It adds face forces using the tangential jump from Art. 653. Verify the component convention and these jump terms before extending the local force formula to nonsmooth fields. Both appendices are bracketed material.
5. **Art. 755.** The 1881 addition at lines 22790–22843, from Fleming’s notes of Maxwell’s last lecture, distinguishes zero total charge through the galvanometer from no current at any time. The second demands another relation involving inductance. A simple modern witness is exp(−t)−2exp(−2t) for t≥0. It integrates to zero but starts at −1. The notes also exchange battery and galvanometer relative to the text.
6. **Arts. 788–791.** The added Hopkinson note, 1881 lines 24760–24767, reports glass measurements exceeding the predicted square of refractive index. Using the extrapolated long-wave index gave agreement for hydrocarbons in the second report, with animal and vegetable oils still discrepant. Preserve the negative cases. Any theorem relating optical and static response must expose its material and frequency assumptions.

## Chapter reading map

The accompanying collate_II.py and concordance_II.csv compare sets of consecutive triples of alphabetic words with two or more letters per word. A matching triple is a locator, never a verification of a mathematical expression. The seven selected page images retain the original typography for the edition checks.

The two numerical columns give the start of the first article in each chapter. A few OCR headings misread numerals, especially Art. 604 in the second edition. The readings identify the argument to follow and, in places, suggest modern checks.

### Part III • Magnetism

| Chapter and articles | 1873 | 1881 | Argument to follow |
|---|---:|---:|---|
| I · 371–394 | 1701 | 1585 | Breaking a magnet produces further two-ended magnets. A dipole’s moment keeps information absent from its net pole sum. Match volume and surface terms when representing a finite magnet. |
| II · 395–406 | 2779 | 2627 | An elongated cavity and a thin disk sample different fields. The disk faces supply the extra 4π times magnetization. Solenoidal induction and the circulation of magnetic force concern separate fields. |
| III · 407–423 | 3278 | 3163 | A shell’s potential is organized by solid angle. Art. 421 restricts the path used in choosing its branch. A local potential derivative cannot authorize a global single-valued choice around every circuit. |
| IV · 424–430 | 4022 | 3905 | A surrounding medium affects apparent magnetization. Maxwell distinguishes negative susceptibility from negative permeability. The claim about known substances belongs to the historical sample. |
| V · 431–441 | 4664 | 4540 | Spheres and ellipsoids expose geometry in the induced response. In 1881 lines 4868–4886 requiring a complete rotation to supply no net work leads to an exact differential and reciprocal linear coefficients. |
| VI · 442–448 | 5713 | 5656 | Saturation and a remanent state challenge a single linear response. The 1881 note at 6038–6072 flags a changed third term and table values for X=6,7,8. The mechanical twist and magnetization observations in the 1873 text around 6383 concern a different experiment from the three-hold wire. |
| VII · 449–464 | 6468 | 6496 | Deflection and vibration give complementary information about moment and field. Reversing arrangements reduces centring bias, while combining observations still requires an error model. See 1881 lines 7093–7210. |
| VIII · 465–474 | 8227 | 8216 | Gauss’s first four degrees require 3+5+7+9=24 coefficients. Horizontal observations constrain surface potential. Vertical variation helps distinguish the radial laws of internal and external sources. |

### Part IV • Electromagnetism

| Chapter and articles | 1873 | 1881 | Argument to follow |
|---|---:|---:|---|
| I · 475–501 | 8636 | 8622 | Compare the circulation around a current with a shell’s solid angle. At 1881 lines 8950–8967 the two pole trajectories differ in whether they embrace the current. Keeping the path matters. |
| II · 502–527 | 9547 | 9583 | Closed active currents leave part of the elemental force law undetermined. Lines 10431–10458 of 1873 give alternative choices. A circuit-level observation cannot resolve every local decomposition. |
| III · 528–545 | 10481 | 10552 | Felici’s integrated induction tests require both the inducing and receiving circuits. Compare a change of flux linkage with the charge recorded after the transient has settled. |
| IV · 546–552 | 11398 | 11467 | Self-induction motivates inertia-like energy. In 1873 lines 11539–11555 Maxwell deliberately leaves the location and mechanism of motion open while proceeding to Lagrange’s method. |
| V · 553–567 | 11575 | 11644 | Energy as a quadratic form relates momenta and velocities. Singular and invertible coefficient matrices warrant distinct theorems. See Art. 566 above. |
| VI · 568–577 | 12154 | 12210 | Cross terms between ordinary velocities and currents would have observable effects. The historical null test limits those terms within an apparatus and its sensitivity. |
| VII · 578–584 | 12749 | 12797 | At fixed currents, the battery can supply both mechanical work and growth in field energy in addition to heat. For a passive secondary integrate its equation and retain the two endpoint flux linkages. See 1873 lines 12883–12934. |
| VIII · 585–603 | 13024 | 13069 | Shared oriented edges cancel in a sum of loops. The 1881 addition at 13956–14008 separates field variation from moving arcs sweeping out areas, with adjacent artificial rail currents cancelling. |
| IX · 604–619 | 13953 | 14017 | Conduction plus displacement gives the total current. Before deriving a decaying solenoidal vector potential, check the source’s divergence and the sign convention for the Laplacian. |
| X · 620–629 | 14649 | 14764 | Once the electrical base unit is chosen, mechanical dimensions constrain the others. The conversion ratio has dimensions of velocity. Its empirical comparison to light belongs to the later measurement chapters. |
| XI · 630–646 | 15098 | 15183 | Compare integrated field energies with localized source expressions. A stress yielding the required force does not single out a microscopic mechanism. The 1881 additions revisit reciprocity and current-bearing elements. |
| XII · 647–681 | 15913 | 16094 | Track the isolated sheet, sudden introduction of an external system, then a continuously varying source and its succession of images. Art. 659 assumes the drive is absent. |
| XIII · 682–693 | 17507 | 17678 | The parallel-conductor calculation averages logarithms of distances. Combining pieces then uses area-weighted log sums. A point singularity needs an integrability argument for self terms. See 1873 lines 17971–18004. |
| XIV · 694–706 | 18241 | 18443 | The circular case connects solid angle, energy and elliptic integrals. Close circles require separate approximations. The 1881 appendices include numerical tables, a coaxial quadrature attributed to Purkiss and a rectangular-section formula at 20508–20562. |
| XV · 707–729 | 19027 | 20575 | A standard coil prioritizes known geometry. Symmetry in a four-coil design cancels even orders in Maxwell’s indexing. Two additional equations target G₃ and G₅, 1873 lines 19324–19342. |
| XVI · 730–751 | 20121 | 21657 | Estimate the equilibrium from three consecutive turning points, then the logarithmic decrement. This separates decaying oscillation from motion of the centre if the centre is nearly fixed during each fit. |
| XVII · 752–757 | 21060 | 22593 | Buried windings may be deformed by outer ones. Calibrate by comparison with a standard. Compare the two types of electrical null in the 1881 lecture note. |
| XVIII · 758–767 | 21374 | 22958 | Electromotive force is harder to calibrate directly than current. The damping method compares open and closed conditions. A revolving coil has a dying transient as well as a forced response. |
| XIX · 768–780 | 21937 | 23511 | Compare capacitance across systems through switched charging and bridge measurements. At excessive switching speed the assumption that each cycle completes its transfer must be checked. |
| XX · 781–805 | 22753 | 24333 | The chapter distinguishes propagation from diffusion and admits empirical tests against optical data. Retain the approximation under which conduction dominates displacement. |
| XXI · 806–831 | 23724 | 25362 | A return pass doubles magnetic rotation but cancels ordinary optical rotation in the stated ideal geometry. Maxwell also records an exception to a simple sign rule for diamagnetic materials at 1873 lines 23830–23871. |
| XXII · 832–845 | 24779 | 26411 | In an ideal resistanceless loop the sum of self and externally linked flux is conserved. At 1873 lines 24910–24931 the primitive current remains an integration constant. |
| XXIII · 846–866 | 25196 | 26834 | Energy conservation tests competing direct-action theories. Maxwell closes by asking where transmitted energy resides during travel. His medium is a proposed account of that interval. |

## A compact follow-up proof suggested by the wire

Art. 735, 1873 lines 20323–20344, gives a useful calibration. Suppose three consecutive turning-point readings are x₁=a+b, x₂=a−br, x₃=a+br². Expansion gives

    x₁x₃−x₂² = a(x₁−2x₂+x₃),     x₁−2x₂+x₃ = b(1+r)².

Recover the equilibrium a by dividing only when the denominator is nonzero. Under a constant centre and constant geometric attenuation every successive triple returns the same value. Systematic movement of that estimate rejects at least one assumption. The test alone cannot distinguish a moving centre, changing damping, extra modes or measurement errors. The companion file TurningPoints.lean proves the algebraic identity and the nondegenerate reconstruction in Maxwell.art735_turning_identity and Maxwell.art735_equilibrium.
