# Maxwell, Treatise I • Two editions and the third-edition correction

The most useful discovery is that the residual charge calculation can be cross-checked against a different experiment in the very next article. There is a sign conflict on the printed page in 1873 and 1881. The 1892 edition changes the sign and adds an earlier precedent for the pairwise positivity argument. That addition has a coefficient problem of its own.

## Sources and limits

A means [1873, volume I](https://archive.org/details/electricandmagne01maxwrich). B means [1881, volume I](https://archive.org/details/treatiseonelectr01maxwrich). C means [1892, volume I](https://archive.org/details/atreatiseonelec02thomgoog), used for a targeted check. Line addresses refer to the one-based Archive OCR transcripts, including blank lines.

I processed every line of A and B for a chapter-by-chapter lexical comparison. I read both tables of contents, sampled arguments from each chapter across the editions, followed A Part II Chapter X from beginning to end and examined B's parallel discussion in detail. I checked the key signs against page images. C was sampled at the editorial preface and the disputed passage. This is full chapter coverage with selective close reading. A word-by-word double reading, proofs of every calculation and a complete check of plates are outstanding. Some OCR formulas are illegible.

[Concordance](concordance_I.csv) gives chapter boundaries for both texts. [Collation script](collate_I.py) counts identical runs of eight alphabetic words with multiplicities, after lowercasing and joining line-end hyphens. This is a navigation aid. OCR damage depresses the match rate and retained expressions may have different mathematical contexts. Run with Python 3.10 or newer. B's second preface, lines 468–528, identifies extensive revision through the first nine chapters, editorial notes in square brackets and unfinished plans for network theory and coil induction. The first volume's spherical harmonics chapter has just 582 common windows among A's 7,462 and B's 10,018. Its article numbers require careful remapping.

## The source chain for recovery

**Art. 325–327.** In a homogeneous isotropic linear leaky material with spatially constant properties, bulk charge relaxes with time Kr/(4π). This depends on the assumed laws continuing to hold. Maxwell allows disruptive discharge to break the model. A single leaky capacitor returns no voltage after a complete instantaneous short. Art. 53 had already warned that holding the discharge contact closed too long can overestimate capacity and early leakage can overestimate conductivity. See A 4314–4341 and 22218–22361.

**Art. 328.** The total current, including changing displacement, is shared by every layer. The conduction currents alone may differ while the surface charges vary. In A 22412–22478 Maxwell eliminates the layer variables and observes that the order of the layers is immaterial. Layers with the same relaxation time can be combined. In modern terms the zero-initial-state impedance is Σ Rᵢ/(1+sτᵢ). A terminal trace cannot recover the spatial ordering in this model.

**Art. 329.** Use Maxwell's unit area and positive finite layer parameters. Let aᵢ be thickness, rᵢ specific resistance, kᵢ the reciprocal of specific inductive capacity. Define

    Rᵢ = aᵢrᵢ                 R = Σ Rᵢ
    C = 1/(4π Σ aᵢkᵢ)        wᵢ = 4π C aᵢkᵢ
    τᵢ = rᵢ/(4πkᵢ)           m = Σ wᵢτᵢ = CR
    eᵢ = exp(−t/τᵢ)          Σ wᵢ = 1.

A long steady hold at E₀, then an instantaneous short, then an open circuit yields equation (24),

    E(t)/E₀ = Σ (Rᵢ/R − wᵢ)eᵢ
            = Σᵢ<ⱼ wᵢwⱼ(τᵢ−τⱼ)(eᵢ−eⱼ)/m.

Expand the pair sum and use Σw=1. This proves strict positivity at positive time if any two times differ and E₀>0. At equal times the response vanishes. The full signed coefficients need not descend in order of τ. For τ=(5,4,1) and w=(0.01,0.49,0.50) the coefficient at 5 is smaller than the coefficient at 4. The pair proof avoids this premise. Infinite resistances need the separate limit discussed near equation (25).

**A historical qualification.** The [1892 page 456](https://archive.org/details/atreatiseonelec02thomgoog/page/456/mode/1up) footnote inside braces is an editorial addition under J. J. Thomson's convention, given in his third-edition preface at OCR lines 601–640. It already pairs differences of rates with differences of exponentials. Do not claim priority for that strategy. Reading the scanned fraction literally, the printed pair contribution after taking out 4πC/R is

    (aₚa_q / (rₚr_q)) (k_q/r_q − kₚ/rₚ) (eₚ − e_q).

Expansion of (24) instead gives

    aₚa_q rₚr_q (k_q/r_q − kₚ/rₚ) (eₚ − e_q)
    = aₚa_q (rₚk_q − r_qkₚ) (eₚ − e_q).

For a=(1,1), r=(1,4), 4πk=(1,1), the amplitude of the slow term should be 3/10. The printed expression gives 3/160 counting the pair once. The sign reasoning survives this positive rescaling. The identity fails. Check by enlarging the bottom of the scanned page.

**Art. 330.** Compare [A p. 380](https://archive.org/details/electricandmagne01maxwrich/page/380/mode/1up), [B p. 418](https://archive.org/details/treatiseonelectr01maxwrich/page/418/mode/1up) and [C p. 457](https://archive.org/details/atreatiseonelec02thomgoog/page/457/mode/1up). A's [first errata page](https://archive.org/details/electricandmagne01maxwrich/page/n34/mode/1up) and [second errata page](https://archive.org/details/electricandmagne01maxwrich/page/n35/mode/1up) omit p. 380. The [online transcription](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_2/Chapter_10) carries the same sign conflict as A.

Use the initial condition immediately after the impulse specified below (29), fᵢ=E₀(τᵢ/R−C), and fᵢ′=0 at the end. The sign convention takes charging current positive. The residual discharge through a wire R₀ then obeys

    (R+R₀)Q = Σ Rᵢ(fᵢ′−fᵢ)
             = E₀ CR − E₀/(4πR) Σ aᵢ rᵢ²/kᵢ
             = −E₀ Var_w(τ)/m
             = −∫₀∞ E_open(t) dt.

The last equality follows by integrating (24) term by term. The finite sum avoids all exchange-of-limit questions. The two protocols begin in the same post-impulse state. The open trace and the loaded current are measured on separate runs. The initial impulse −CE₀ is excluded from Q. Connecting the load directly to the long-charged stack without a preliminary short gives a different initial state and removes the positive E₀CR term in this derivation.

A and B print equation (30) with both signs reversed relative to the substitution into (29). Equation (31) agrees with (29) because the variance is Σᵢ<ⱼ wᵢwⱼ(τᵢ−τⱼ)². In C the minus and plus are in the expected positions but the first numerator appears as E where consistency requires E₀. State the correction explicitly. At equal times the residual Q is exactly zero, qualifying the prose about a negative discharge. At E₀=1 for the two-layer example above, (29) gives −9/10, A's (30) gives +9/10 and (31) gives −9/10, each for the product (R+R₀)Q.

[Exact arithmetic script](test_I.py) and [output](test_I.txt) verify the two examples and the coefficient identities on 19,683 triples of layers. Each aᵢ, rᵢ and 4πkᵢ ranges over 1,2,3. For 18,144 triples the literal C footnote disagrees coefficient by coefficient. This count concerns unsummed coefficients, which need not be identifiable observationally at repeated rates. The two-layer example has distinct rates and is decisive by itself.

**Arts. 331–334.** In A 22644–22737 and B 24771–24865 the condenser ladder has neutral isolated outer plates in one experiment and a common reference in the other. Only the latter produces the charging delay in this idealization. The discrete continuity equation is C dvᵢ/dt=(vᵢ₋₁−2vᵢ+vᵢ₊₁)/R. The cable equation in Art. 332 follows from cv=−∂ₓQ and −∂ₓv=k∂ₜQ. Adding radial leakage gives ck∂ₜv=∂ₓₓv−(k/k₁)v. At fixed spatial frequency the leakage adds 1/(ck₁) to the decay rate. This offset guards against inferring a pure length-squared law from a leaky cable. Art. 333 warns that a successful equation can arise from a mistaken account of what stores the charge. Art. 334's piston and stopcock yield successive halves under an alternating protocol. The exact finite check is Σⱼ₌₁ⁿ 2⁻ʲ=1−2⁻ⁿ. True through-conduction needs another route in the model. See B 24865–25120.

## Map of the remaining chapters

### Preface and preliminary

A 352–382 compares successful theories having different physical assumptions. A 2358–2389 formulates field components as negative directional derivatives of potential. Arts. 18–20 make domain topology matter for global potentials. The A errata at 1435–1482 replace an argument on pp. 26–27 with explicit coordinate assumptions and cancellation at the seam. For formalization make the boundary and orientation hypotheses explicit.

### Part I • Electrostatics

| Chapter | Evidence and mathematical consequence |
|---|---|
| I · Phenomena | A 4314–4341 distinguishes instantaneous and prolonged discharge. A capacity measurement requires a time protocol. |
| II · Elementary mathematical theory | A 5910–5934 treats continuity of potential across a charged surface under finite one-sided derivative assumptions. B 5750–5772 adds the modified Cavendish arrangement. Grounding the retained hemispheres trades signal for shielding. |
| III · Conductor systems | A 6451–6478, Art. 88, derives equality of reciprocal potential coefficients from a common energy term. B 6976–7003, Art. 86, develops reciprocal induction and mixed cases. Distinguish unit charge from unit potential. |
| IV · General theorems | A 7179–7196, Art. 98, fixes normal data in a variational argument. B 8590–8610 shifts to Thomson's theorem at 100 following a potential minimization. Green's theorem moves from A 100 to B 96. Prescribed flux and prescribed potential are different constraint sets. |
| V · Mechanical action | A 8813–8830 connects polarization to surface charge and identifies induction as 4π times displacement there. B 9863–9875 explicitly handles discontinuous stress. Avoid assigning the value on one side to the other. |
| VI · Equilibria | A 8892–8946 and 8953–8978 distinguish stationary levels from strict extrema and track mergers of sublevel components. A zero gradient alone gives no stability certificate. |
| VII · Equipotentials | A 9585–9606 constructs a summed potential by following equal sums at intersections of two families. The density of drawn lines has meaning only under a flux convention. |
| VIII · Simple configurations | A 10011–10052 treats displacement of nested cylinders by separating length-dependent capacitance from approximately unchanged end corrections. The approximation requires sufficiently long overlap. |
| IX · Spherical harmonics | A 10544–10563 pairs homogeneous degrees ℓ and −ℓ−1. B 11350–11376 retains the specification by poles while revising the exposition. Transfer of a numbered equation here needs a fresh source check. |
| X · Confocal quadrics | A 11375–11405 orders three surface parameters and obtains squared coordinates by elimination. Recovering coordinates needs an octant choice. Degenerate equal axes need separate limits. |
| XI · Images | A 12018–12048 contrasts two series of opposite homogeneity for the conducting sphere. Recovering the same boundary potential by a single image still requires exterior uniqueness. |
| XII · Conjugate functions | A 14100–14129 justifies reduction to two dimensions using translation invariance or negligible end effects. Arbitrary finite conductors need a quantified error estimate. |
| XIII · Instruments | B 19040–19077, Art. 220, explains charge sharing with the electrometer. In the stated two-capacitance model measured potential is (KV+K′V′)/(K+K′). Matching V′ to V suppresses uncertainty in K′. |

### Part II • Electrokinematics

| Chapter | Evidence and mathematical consequence |
|---|---|
| I · Current | A 17617–17643 introduces Daniell's cell, then considers its action on insulated conductors. Terminal charging and maintained flow require different boundary conditions. |
| II · Resistance | A 18001–18040 tests the heat analogy with an inner suspended conductor. Raising common potential differs from supplying heat to the object. |
| III · Contact | B 20317–20338 expresses equal-temperature metal junction voltages as differences relative to a reference metal. Such differences telescope on a closed cycle. |
| IV · Electrolysis | A 18526–18548 distinguishes the proposed drivers of diffusion and ion motion and introduces Clausius's molecular hypothesis. This historical model should be tagged as such. |
| V · Polarization | A 19177–19222 compares Ritter's secondary pile to a Leyden jar under short charging times and weak dissipation. Recovery is only approximate when leakage persists. |
| VI · Networks | A 19940–19969 must be read with the p. 336 erratum at A 1543–1554. B 22116–22138 separates reciprocity for equal current injection and measured potential from equal EMF and measured current. A 19972–20046 proves minimum heat at fixed supplies and no internal EMFs by cancelling the cross term. |
| VII · Three-dimensional flow | A 20410–20447 assigns unit flux to tubes and expresses transverse sheet current as a stream-function difference. The sign depends on crossing orientation. |
| VIII · Conductivity | A 20762–20807 separates symmetric and skew response. In modern linear algebra xᵀSx=0 for a real skew S, so a dissipation measurement alone cannot determine it. |
| IX · Heterogeneous media | A 21998–22048 and B 24184–24213 obtain maximal resistance normal to isotropic layers. Along layers conductivities average arithmetically, through layers harmonically. |
| X · Dielectrics | Detailed above, A 22218–23039 and B 24349–25121. |
| XI · Resistance measurements | A 23593–23638 distinguishes cancellation in a differential galvanometer from a vanishing bridge current. B 26014–26024 includes Heaviside's optimization, an insertion requested by A's errata. |
| XII · Materials | A 25190–25250 and B 27115–27120 report Hooper insulation's apparent resistance relative to one minute as fourfold at ten minutes and twenty-threefold at nineteen hours. Reversing EMF lowers the reading then it rises again. A 25268–25318 reports further temperature lag in gutta-percha. Historical observations do not supply raw time series or a unique mechanism. |

## Further formal targets

1. Art. 281 admits a two-branch control. With resistances 1 and 2 and EMF 3, swapping the source gives equal current magnitudes of 1, while the passive branch voltage magnitudes are 2 and 1. A theorem preserving the original uncorrected voltage statement would be false.
2. Art. 284 has a finite identity. For incidence matrix B, positive resistances R and a current i satisfying Ri=Bᵀv with R diagonal, any increment h with Bh=0 has power difference hᵀRh, since vᵀBh=0. Strict positivity gives uniqueness.
3. Art. 328 admits a simple permutation and merging lemma for the series impedance, under nonzero denominators. Art. 329 admits both the covariance identity and the strict-positivity criterion. Art. 330 needs explicit distinction of the printed expressions from the signed discharge derived from (29).
4. Art. 332 admits an energy check on a path with grounded endpoints. Summation by parts gives Σ vᵢ(vᵢ₋₁−2vᵢ+vᵢ₊₁)=−Σ(vᵢ₊₁−vᵢ)². Positive leakage only adds dissipation. Individual signed voltage differences need not decay monotonically.
