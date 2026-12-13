# Maxwell’s Scientific Papers I — 26 numbered entries and two unnumbered problems

[W. D. Niven’s 1890 volume](https://archive.org/details/scientificpapers01maxwuoft) · [downloaded OCR](https://archive.org/download/scientificpapers01maxwuoft/scientificpapers01maxwuoft_djvu.txt)

**Coverage.** The reading below tracks the full sequence from I through XXVI. I divided the OCR into blocks, selected prose across each article and revisited key passages. I read several short pieces and the frame argument continuously. The long mathematical papers received selected close readings. I checked printed images at the 1865 paper p. 496, Niven I pp. 546, 575, 576 and 602 and both editions of Treatise Art. 330. This is a survey of every entry with selected image checks. A continuous reading of all 604 printed pages, tables, plates and derivations remains outstanding. All line numbers are one-based in the downloaded OCR, counting blanks. Headings use abbreviated names. Formalization ideas below are modern reconstructions, with no claim of historical priority or machine verification in this note.

The memorial committee says that the editor’s footnotes have square brackets, lines 149–166. Niven’s preface distinguishes the shorter textbook’s Faraday-first approach from the historical methods retained in the large treatise, lines 1115–1146. The errata near 1235 flag p. 40 equation (12) and a number on p. 153. The equation correction disappears in OCR. The contents list *Solutions of Problems* separately on p. 74, between III and IV. This matters because the fish-eye construction supplies a condition missing from the usual shorthand description of perfect imaging.

## A source discrepancy worth resolving before formalization

Four witnesses give a useful cross-check on the discharge calculation.

- [Niven I p. 575](https://archive.org/details/scientificpapers01maxwuoft/page/575/mode/1up), XXV §§88–89, gives the open-circuit voltage and states that splitting identical material into thin strata and interleaving them leaves the result unchanged.
- [Niven I p. 576](https://archive.org/details/scientificpapers01maxwuoft/page/576/mode/1up), §90 equations (59)–(61), takes a **connected** external resistance R. With r the sum of the individual resistances rᵢ, equation (60) reads Σrᵢqᵢ = Rq. The next lines give qᵢ as a cumulative charge minus q. Substitution contributes −rq on the left, so moving it across requires (R+r)q. The printed result uses R alone. The preceding definitions do not announce any change in R. A footnote credits related work by Gaugain. The [1865 printing p. 496](https://archive.org/details/dynamicaltheoryo00maxw/page/496/mode/1up) shows the same denominator, visually confirmed at equation (61).
- [1873 I p. 380](https://archive.org/details/electricandmagne01maxwrich/page/380/mode/1up) and [1881 I p. 418](https://archive.org/details/treatiseonelectr01maxwrich/page/418/mode/1up), Art. 330, use total resistance R+R₀. Their Q is positive in the charging direction. Equation (29) uses final minus initial displacement, and the final displacement is zero. Direct substitution gives the **negative** of the printed right side of (30). Equation (31) restores the negative sign, agreeing with (29) and the next page’s prose. Both printed editions show the same discrepancy. This check concerns these witnesses only. Later editions remain to be verified.

### A single equation relating the two experiments

Use fresh notation. Let each series layer have resistance Rᵢ and parallel capacitance Cᵢ, all positive finite. Let S=ΣRᵢ and X be the external resistance. Define H=Σ(1/Cᵢ), wᵢ=1/(HCᵢ), τᵢ=RᵢCᵢ and m=Σwᵢτᵢ=S/H. After the long hold at V₀ and instantaneous short, the remaining layer voltages are bᵢ=V₀(Rᵢ/S−wᵢ). In the open case each bᵢ decays independently. In the connected case count positive current I in the discharge direction. Kirchhoff’s law and layer charge balance give ΣVᵢ=XI and τᵢVᵢ′+Vᵢ=−RᵢI. If all voltages approach zero and the relevant integrals exist, integration and summation yield

    (X+S) q = Σ τᵢ bᵢ = ∫₀∞ V_open(t) dt
             = V₀ (Σ wᵢτᵢ² − m²)/m
             = V₀ Σᵢ<ⱼ wᵢwⱼ(τᵢ−τⱼ)²/m.

Here q excludes the instantaneous short. The two preparations after the short differ, so the integrand is **open** voltage while the discharge q is measured with a **load**. In the Treatise convention Q=−q. For C=(1,1), R=(1,4), X=5, V₀=1, the residual b=(−3/10,3/10) gives area 9/10, q=9/100 and Q=−9/100. An external-only denominator instead gives 18/100. The example separates the formulas without a fit.

**Lean plan.** Prove the finite algebra first, taking integrated internal voltages Uᵢ as variables with Uᵢ=τᵢbᵢ−Rᵢq and ΣUᵢ=Xq. Summing gives the bridge without needing ODE theory. Prove the pair identity with half the sum over all ordered pairs. For the split-layer theorem, a fractional thickness h gives R′=hR and C′=C/h, so τ stays fixed while its w contribution scales by h. Split fractions sum to one. This proves a genuine obstruction to inferring the order of layers or their number from the entire ideal recovery trace.

## Reading through the volume

### I · Oval curves — 1251–1374

Forbes reports Maxwell’s thread-and-pins construction. A doubled segment contributes twice its length. Coincident focal pins therefore represent integer weights in a fixed sum of distances. Forbes identifies the two-focus optical case with a Cartesian oval and specifies a 3-to-2 example for refraction. He reserves judgment on a physical interpretation for three or more foci. A small Lean target is invariance of the sum under merging coincident foci. Its geometric consequence is equality of the entire level sets, even when the traced curve has a singularity.

### II · Rolling curves — 1375–2666

The common tangent at contact and the equal arc swept by rolling give the local kinematics, around 1559–1650. Maxwell investigates how involution interacts with rolling a logarithmic spiral and how to reconstruct a rolling curve from a desired trace. The inverse problem on a circle can have two branches because the normal to the trace can meet the circle twice, around 1927–2018. The examples include a parabola generating a catenary. In a formal proof of the inverse method require transverse intersection before choosing either branch and treat a tangent contact separately.

### III · Equilibrium of elastic solids — 2667–5234

The two independent elastic responses are particularly clear in the summary at 5158–5182. Sums of principal pressures track sums of compressions. Differences of principal pressures track differences of compressions. The jelly and cork comparison near 3127 shows why a single fixed ratio between the moduli is risky. In a liquid-compression experiment the tube measures the difference between the liquid volume change and the vessel’s capacity change. Equal internal and external pressure does not guarantee an unchanged vessel, 3863–4140. A second experiment can supply missing information. The optical inverse problem at 4967–5060 uses equal tint and equal inclination curves. Near 5217 the proposed link to double refraction remains a conjecture.

For principal components, if pᵢ−pⱼ=B(xᵢ−xⱼ) and Σp=AΣx, then pᵢ=B xᵢ+(A−B)Σx/3. The measured differences alone cannot recover the common hydrostatic term.

### Unnumbered · Solutions of Problems — 5235–5491, pp. 74–79

1. Two particles successively projected at equal speed on a vertical circle determine a moving chord tangent to a second circle. The proof uses the radical axis to convert speed ratios into geometry. It explicitly assumes the particles do not interfere. Closure from one starting tangent leads to a geometric closure statement, 5335–5343.
2. A radial refractive index keeps each ray in a plane. The product of the index and the distance from the centre to the tangent is conserved in the concentric-shell argument, 5346–5380. The circular rays from an off-centre point converge to an opposite point at reciprocal radius, 5410–5445. A formal fragment is that the radial map x ↦ −a²x/‖x‖² is an involution for x≠0 and a≠0. The optical hypotheses are additional work. See XVII.

### IV · Bending surfaces — 5495–7258

Maxwell works through developable surfaces, conjugate directions and quadrilateral facets. At 6507–6599 the angle defect around a vertex is invariant because the individual face angles stay fixed. Around 6783–6875 he introduces a continuous family of shapes to follow the actual bending. At 7151–7258 a change spreads to adjacent solid angles through shared edges. The finite invariant is straightforward. Local preservation of angle defects alone does not construct a global flex.

### V · A descending slip of paper — 7262–7426

The phenomenon is lateral drift of a rotating rectangle. The launch can determine the rotation sense even with symmetric paper. Maxwell assumes normal resistance quadratic in the normal speed, while the resultant acts off centre depending on tangential motion. The imbalance over a revolution maintains rotation and a mean horizontal drift. The discussion at 7390–7421 extends to a helical path when symmetry is broken. The clean first test is reflection of the initial state and drift. A convergence claim would require a full force law.

### VI · Colour blindness — 7430–7718

At 7532–7572 Maxwell separates many spectral variables from three assumed sensory coordinates. He represents normalized colour as a barycentre and retains the sum for intensity. Signed coefficients arise when standards are moved across a matching equation. At 7620–7686 the examined observer class leads to lines of confusion through a common point or parallel lines. Maxwell explicitly says some experimental results were recalled from memory. These numbers should be tagged separately from tabulated measurements.

### VII · Colour experiments — 7722–9160

The two rotating discs match inner and outer tints. Equal appearance is observer-dependent even for physically different lights, around 7827. The comparison near 8037 reports better accuracy for neutral results. Around 8247 he describes the experimental advantage when the operator cannot see the subject’s match. The closing spectral comparisons leave the complete homogeneous-colour curve undetermined. A formal metamerism test takes a linear response map T and proves T(x)=T(y) exactly when x−y is in its kernel. Allowing intensity normalization changes equality into a proportionality test.

### VIII · Faraday’s lines of force — 9163–12827

Maxwell starts from an imaginary incompressible fluid, 9163–9478. Flow tubes and pressure steps form cells with unit dissipation per unit time, around 9583. A difference of solutions argument gives uniqueness under the specified source and boundary conditions. He distinguishes evidence from closed circuits from assumptions about isolated elements at 10423 and 10948. Around 11578 the integral through surfaces with a common boundary is independent of surface choice. A finite counterpart is cancellation of opposite face incidences in a closed box complex.

The transient discussion at 12572–12631 is important for the survival hypothesis. Weber’s equivalent uniform pulse matches the signed current integral A and squared-current integral B. For A≠0 and B>0 the pulse amplitude B/A and duration A²/B reproduce both moments. A bipolar current with A=0 and B>0 has no such single constant pulse. Two distinct measurements already identify a failure of a one-number summary.

### IX · Platometer — 12831–13206

The generating line sweeps area and the wheel integrates a component of motion. Maxwell examines lateral slipping coupled to bearing resistance, 12936–13146. The ideal device and its systematic error deserve separate statements. A finite polygon target is cancellation of the base-point contribution in the signed sum of swept triangular areas along a closed walk.

### X · Elementary optics — 13210–13298

Two experiments supply image information without disassembling the instrument. The construction uses a beam decomposed into pencils, two principal foci and focal centres with signed lengths. The final exception matters. A telescope mapping parallel rays to parallel rays cannot be handled by dividing through a finite focal parameter. Separate the afocal case first.

### XI · Drawing force lines — 13302–13333

Maxwell combines planar level functions. Overlay equally spaced lines of a uniform field and circles in geometric progression from a perpendicular current. At crossings where the component levels are i and j, the summed level is i+j. Connecting equal totals gives the combined family. This proof concerns scalar level functions. Drawing arbitrary curves between intersections would discard the essential labels.

### XII · Retinal sensitivity — 13337–13363

An apparent dark spot follows the moving eye and stays confined to blue. A yellow interval restores visibility after fading. The moving-bar timing suggestion is explicitly tentative. The useful control separates position on the retina from position in the spectrum before fitting any relaxation time.

### XIII · Blue and yellow — 13367–13575

At 13400–13451 several ways of combining light differ from weighing and mixing powders. An initial addition of yellow decreases brightness for the tested blue pigment. A negative ultramarine coefficient records failure of a match inside the nonnegative cone of the three chosen standards. It gives a cue to rearrange the experiment. No physical negative light source is needed.

### XIV · Poinsot apparatus — 13579–13628

Four coloured quadrants localize the instantaneous axis on the spinning top. The nut and bolts let the operator centre the trace, reverse the colour sequence, produce an ellipse or force the instrument axis between the other principal moments. In the last case the trace escapes. The same readout displays several regimes, depending on how the inertia is set.

### XV · Dynamical top — 13632–14333

The expanded treatment connects a body-frame trace to angular momentum in space. At 14205–14257 Maxwell uses upper and lower Polaris transits. The half-sum estimates co-latitude while the difference removes the common displacement. He treats the apparent period near 325.6 solar days as a model prediction and the Greenwich evidence as very doubtful. This is an example of subtracting away precisely the mode one wishes to measure.

### XVI · Colour perception — 14337–15467

Six combinations observed six times produce 36 observations. At 14477–14543 Maxwell weights equations, combines them into two and eliminates each colour in turn. The positive and negative coefficients each sum to 600 in a six-observation group. This is a repeatability and internal consistency check since the data inform the two fitted equations. A future reproduction should hold out one group before computing weights and check the scanned tables for decimal points.

### XVII · Laws of optical instruments — 15471–16205

The whole instrument replaces a cascade of fractional coordinate substitutions. Near 15725 a telescope receives separate treatment. At 16153–16205 the fish-eye medium returns. Both object and image lie within the variable material. The earlier restriction to straight exterior ray paths prevents a contradiction. Make the domain of the object and image explicit before formalizing the perfect-imaging claim.

### XVIII · Theories of Saturn — 16209–16274

Maxwell distinguishes a uniform rigid ring, a heavily loaded rigid ring, a fluid ring and disconnected masses. The stated narrow stability window for extreme loading is tied to that rigid model. Undistorted visibility of Saturn’s limb through the inner ring supplies a separate observational argument. The four wave families belong to a disturbance model of discrete material. The short communication says its mathematical details are deferred.

### XIX · Stability of Saturn’s rings — 16275–20908

Around 16895–17050 exact steady motion and stability under perturbation become separate requirements. At 17360–17670 Maxwell decomposes disturbances by Fourier order. At 17825–18135 he distinguishes out-of-plane propagation from the strong in-plane effect of alternating displacements between neighbours. For an even number of equally spaced particles the alternating vector maximizes neighbour contrast. A clean finite lemma is Σ(xᵢ₊₁−xᵢ)² ≤ 4Σxᵢ² on a cycle, by subtracting the sum of squared adjacent sums. Equality requires alternation.

The coupled-ring argument at 19375–19840 considers the feedback of the induced wave on its driver. The sign of the coupling can change the character of the roots. Friction then has its own estimate. Independent stability tests of two rings do not settle the coupled problem. A modern root test should also exclude defective imaginary eigenvalues before inferring bounded motion.

### XX · Dynamical gases — 20912–22601

Proposition IV, 21042–21081, multiplies the three component densities. Orthogonal coordinates do not by themselves imply probabilistic independence. A uniform distribution on a fixed-speed sphere is an isotropic counterexample because fixing two components constrains the magnitude of the third. Maxwell develops collision, viscosity, diffusion and heat-conduction comparisons. At 22452–22593 he returns to exchange between translation and rotation. His account explicitly records the heat-capacity conflict for the proposed hard bodies when collisions excite all rotations. Preserve both the transport comparisons and the adverse test.

### XXI · Compound colours and spectra — 22605–25099

At 22915 the addition of colour quantities is compared with force vectors. At 23070–23535 slit widths are adjusted against a reference white, with attention to spectral locations where small position errors matter less. Around 23845 the two observers J and K differ systematically. Near 24000 the extremities of the spectrum are too dim for the same procedure. At 24775 a missing response is treated as equivalent to black in reducing equations. This is a way to estimate a direction hidden from one observer, conditional on the model. A modern test would fix the reduction on one set of contrasts and predict another.

### XXII · Three primaries — 25100–25335

The discussion distinguishes optical combinations from successive absorption by pigments, including particle size. Near 25294 the coloured ribbon projection is explicitly limited by weak red and green recording compared with blue. In the demonstration near 25320 the particular blue and yellow lights produce a pale pink. Attach the result to the chosen spectra and observer, since generic colour names discard the inputs.

### XXIII · Physical lines of force — 25339–28564

In Part I axial stress and equal transverse pressures organize the picture, 25486–25927. In Part II motion of intermediate particles carries current, and a change of vortex motion requires work, 26221–26662. Around 26809 the terms from relative motion, changing electrotonic state and potential need separate treatment. Part III introduces elastic displacement and corrects the current relations, 27234–27691. In the later optical discussion at 28132–28426 the senses of rotation, different wave speeds, and unknown medium parameters remain important. A finite formal test can verify that composing two opposite rolling ratios preserves direction while leaving the hypothesized medium undecided.

### XXIV · Reciprocal figures — 28570–29081

Incidence in the original and closure in the reciprocal encode equilibrium. The count of vertices, edges and polygons at 28570 requires the appropriate closed topology. Around 28864 the text links existence and determinacy to the construction. The final alternative construction near 29011 warns against rejecting a mechanically possible case merely because one drawing procedure fails. A useful algebraic fragment sums the directed edge vectors of a closed polygon by telescoping.

### XXV · Dynamical field — 29084–32757

The field account develops coupled currents, motion, electromotive force and energy. Sections 38–41 at 29982–30054 distinguish a galvanometer impulse from a squared-current measurement. The image of p. 546 gives the characteristic polynomial

    (LN−M²)n² + (RN+LS)n + RS.

With L,N,R,S positive and LN>M² the discriminant is (RN−LS)²+4RSM². Both roots are real and negative by their sum and product. At M=0 the measured induced current vanishes, even if a slow free mode exists. This is an especially direct example of the difference between a rate and its observability. In the forced step experiment with nonzero coupling, the equivalent pulse duration printed on p. 546 is 2(L/R+N/S), independent of M. The amplitude does depend on M.

Sections 57–58 distinguish momentum components at a point from the circuit integral. Near 30848 the equations are grouped into different physical roles. The argument near 31289 on gravitational energy raises a bound problem for an offset density. Sections 86–90 at 31426–31605 give the earlier layered-condenser calculation discussed above. The optical and conducting discussions then diverge. By §115 at 32588 even the current density across a wire changes during a transient. A single circuit current can obscure internal redistribution.

### XXVI · Stiffness of frames — 32761–33088

Niven flags that the paper belongs chronologically before XXV. Maxwell distinguishes ordinary stiffness from exceptional configurations at extrema of length. The generic counts 3s−6, 2s−3 and s−1 are only counts. In the linear regime, a member with extensibility e and force F stores eF²/2. Under the paper’s tension convention the contribution to cross displacement is −Fepq, with p and q the two unit-load responses. Summing over members proves symmetry. For redundant bars the additional loads obey a symmetric linear system.

The [image of p. 602](https://archive.org/details/scientificpapers01maxwuoft/page/602/mode/1up) really does compare an extension with a “tension” in the reciprocal clause. The preceding symmetric products and the following displacement calculation support comparing two **extensions** per unit load. Record the printed wording separately from this mathematical reconstruction. In modern notation, if K is symmetric with Ku=f and Kv=g, then fᵀv=uᵀg by transposition. This conditional equality needs neither invertibility nor a generic rank claim. Existence and uniqueness of displacements are separate issues.
