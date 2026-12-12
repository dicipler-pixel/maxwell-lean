# Maxwell as experimenter, editor and correspondent

Three source maps for Jeromie Beasley. Numbers below refer to one-based lines of the historical OCR in the Maxwell reader. Page numbers refer to the printed books. The headings are editorial. I surveyed the organization and headings across the three transcripts, then read selected primary passages, numerical examples and counterexamples closely. This is a section-level investigation. It leaves a large body of letters, laboratory tables, apparatus descriptions and verse without line-by-line review. I mark some promising mathematical consequences. Experimental readings, recollections and the adequacy of a physical model remain questions of evidence.

## The strongest connection to the slow-mode question

In the [sixth electrical standards report, p. 190](https://archive.org/details/reportscommitte00maxwgoog/page/190/mode/1up), Maxwell explicitly worried that absorption in solid condensers could make capacity-based estimates of the ratio of the electrical units too high. Read that signed report beside his later editorial **Note 26** on glass. In both places the time taken for the measurement can change the quantity inferred.

A simple modern check uses an ideal capacitor C with a parallel leakage conductance G. Holding voltage V for time h after a step from zero requires total charge Q = CV + GVh from the source. Counting all of it as stored charge gives an apparent capacitance C + Gh. A purely ohmic leakage term disappears from that estimate as h tends to zero. A distribution of relaxing polarizations gives a different time dependence. Record both charging current and open-circuit recovery over several hold times. A single reading cannot separate the two mechanisms. This example gives a possible bias in C. Establishing the sign or size of the bias in a particular historical estimate of v additionally requires that experiment's reduction formula.

A second connection comes from Maxwell's own essay of 11 February 1873 in [Life, p. 440](https://archive.org/details/lifeofjamesclerk00camprich/page/440/mode/1up), lines 19604–19648. He separates propagation forward under diffusion from recovery of the past. For a single measured mode y(t) = a exp(−λt) with uncertainty δ, inversion permits initial amplitudes in an interval of width 2δ exp(λt). Two candidate initial amplitudes separated by Δ cannot be distinguished by a worst-case error tolerance δ if |Δ| exp(−λt) ≤ 2δ. **The fast mode disappears from the usable record first, even while its exact mathematical coefficient remains nonzero.** For finitely many modes and exact data the map is invertible. With unbounded rates, the inverse multipliers have no uniform bound for t > 0. Distinguish ill-conditioning from nonuniqueness.

## The electrical standards reports

[British Association committee reports, 1873 reissue](https://archive.org/details/reportscommitte00maxwgoog). Lines 94–185 name Thomson, Joule, Maxwell and Jenkin as revisers. Fleeming Jenkin edited this compilation. It re-expresses lengths in centimetres alongside metres. A 19th-century designation of resistance in velocity units belongs to the historical electromagnetic convention.

| Location | Finding and attribution | Mathematical status |
|---|---|---|
| First report, 199–3620, especially 247–281 | The committee separates practical size, stability, reproducibility and the definition of a unit. The long discussion of wire, alloy, mercury and comparison methods concerns the physical realization of a scale. | One can formalize consistency of conversion ratios around a closed comparison loop. Whether instruments maintain the ratio is empirical. |
| Second report, 3621–9531, especially 3660–3683 | The committee delayed issue of standard coils pending further experiments. It credits Thomson's method and the work of Maxwell, Balfour Stewart and Jenkin. | A reproducibility decision, with failed earlier agreements retained. |
| Appendix C, 5548–8621 | Maxwell and Jenkin jointly connect magnetic, electromagnetic and electrostatic measurement. Read parts at 5551, 5749, 5970, 6797, 7227 and the synopsis at 8390. The conversion v enters in the comparison of systems. | Dimensional consistency of a velocity can be proved separately from agreement with a measured optical speed. |
| Appendix D, 8622–9531 | Maxwell wrote I, III and IV. Jenkin wrote II on the apparatus. The coil reverses its orientation as the current reverses, so a steady component of the deflection survives. Induction and magnetic restoring torque share the terrestrial field scale. See 8675–8696. | The common factor cancels in the simple model for nonzero field. Corrections use further data. |
| Third report, 9532–13247 | The 1864 comparison varies the winding, speeds and other elements. Lines 9575–9645 distinguish simple inputs from torsion, magnetism, resistance drift and optical corrections. Maxwell and Jenkin with Hockin report the repeat at 10135–10365. | The stated difference is 0.16%, with probable errors 0.24% and 0.10% under different grouping conventions. They give the second mean fivefold weight. Preserve each group's definition. |
| Fourth report, 13248–13647 | Matthiessen with Hockin prepared pairs of standards in four wire materials and mercury. Lines 13257–13286 describe temperature control and the connection geometry. | Correlated calibration errors can survive agreement among copies. |
| Fifth report, 13648–20064 | Dundee, 1867. Joule's electrical and frictional heat equivalents differ. The discussion at 13658–13686 explicitly questions a previous close agreement. The technical appendices include Siemens's instrument and other investigators' electrometers and heat experiments. | A shared scale error is a possible systematic effect. No assignment of cause follows from a discrepancy alone. |
| Sixth report, 20065–20302 | Exeter, August 1869. W. F. King describes Thomson's experiment. Maxwell signs a separate account beginning at 20193. | Experimental unit ratio, with important rejected measurements and qualifications below. |
| 20303–21103 and 21104 onward | Jenkin's own account of the new resistance unit and his Cantor lectures on submarine telegraphy. Read the conductor and insulator distinction, the catenary discussion at 23639 and the bridge appendix at 26400. | Comparison material for cable theory. Attribution belongs to Jenkin. |

### Three page checks against the actual print

The Internet Archive PDF numbers differ from the printed pagination. I inspected printed pages 109, 186, 188 and 190 in the [scan](https://archive.org/download/reportscommitte00maxwgoog/reportscommitte00maxwgoog.pdf).

- **Printed page 109, PDF 120.** At OCR 9440–9490 the undisturbed reading looks like 691.54. The image gives **591.54**, which agrees with 931.48 − 591.54 = 339.94. The displayed time 14.464 times the displayed deflection is 4916.89216. The page gives 4916.90. The last displayed adjusted product is 4979.75. Using 101.28/100 as a normalized factor gives 4979.828379648 from the displayed inputs. Preserve this small unresolved difference. More precise unprinted observations or another correction would be needed to reproduce the last digits.
- **Printed page 186, PDF 199.** The heading identifies Exeter in 1869. Garnett's account in Life, lines 24776–24792, assigns the 1869 report to Dundee. The committee volume identifies Dundee with report five in 1867. Use Exeter for report six.
- **Printed pages 188 and 190, PDF 201 and 203.** In the signed account Maxwell balances the attraction of disks against repulsion of coils, with another coil compensating terrestrial magnetism. He observes at zero and calls the equilibrium unstable. The micrometer and shunt are adjusted simultaneously. Fluctuating batteries and leakage spoiled trials. Of twelve he retained, nine fell between 28.68 and 28.91 in the stated units. The full range was 28.4–29.4 and the printed mean 28.798, translated there to approximately 288,000,000 m/s. He reports a larger Weber–Kohlrausch value and explicitly raises electric absorption. The twelve raw values are absent from this short account. A full numerical reconstruction needs the longer paper.

### Mathematical reading of the spinning coil

Lines 8978–9028 distinguish work used in dissipation and in changing the current. As a stripped-down model consider L i′ + R i = E cos(ωt), L,R>0. A particular response is E(R cos(ωt)+Lω sin(ωt))/(R²+L²ω²). Any initial mismatch falls as exp(−Rt/L). Multiplication by cos(ωt) and averaging the periodic part over a period leaves ER/[2(R²+L²ω²)]. The quadrature term averages out. This is a concrete way for a signed alternating quantity to make a steady contribution. It omits the suspended magnet's own field and other corrections. It does not justify dropping them from a fit.

## Cavendish's electrical researches and Maxwell's own additions

[1879 edition](https://archive.org/details/electricalresear00caveiala). The author of the historical manuscripts is Henry Cavendish. Maxwell supplied the introduction, editorial apparatus and endnotes. The reported experiments span both investigators and other contributors. Attribution changes within individual pages.

### What belongs to Cavendish

| OCR location | Section and use |
|---|---|
| 1840–3669 | Maxwell's introduction identifies historical sources, orders the manuscripts and reconstructs the experiments. At 2930–2970 the graduated capacities 1, 3, 9 and 27 and repeated contact method show how ratios can be transferred across scales. |
| 3673–6598 | Cavendish develops the electric fluid hypothesis, induction, surface charge and attraction or repulsion, then compares his account with phenomena including the Leyden vial. His material assumptions belong to the historical theory. |
| 6599–8833 | Preliminary propositions, coated plates, the trial-plate experiment and early thoughts. See Maxwell's Note 18 before treating manuscript order as the order in which the ideas arose. |
| 8834–10796 | Globe and hemispheres, alternative shapes, connection points and charges of conductors. Arts. 291–293, lines 10686–10717, report charge near the surface and the influence of shape and thickness. Finite precision limits the inferred force law. |
| 10797–13971 | Coatings, changes within glass, glass plate tables, cylinders and the test of force versus charge. Lines 12456, 12922, 13492 and 13718 separate these questions. |
| 13972–17634 | Torpedo analogy, electrometers, wires, jars and early conductivity measurements. A model discharge can mimic one observation without reproducing the animal's mechanism. |
| 17635–24623 | Coated plates, spreading, different materials, hot and cold trials, electrometer comparisons and thickness. See 18006, 19280, 20426, 20897, 22159 and 23940. The measurement system itself is part of the record. |
| 24624–28291 | Further artificial-torpedo work, resistance, salt solutions, tube calibration and metals. At 26916–26955 one estimate of the exponent is about 0.976. Keep it alongside the proportionality claim. A historical sensory comparison supplies limited quantitative precision. |
| 28292–31081 | Compilations on charge comparisons, spreading, simple conductors and resistance of solutions. Check for duplicate measurements before averaging. Note 35 explicitly identifies repeats. |

### Maxwell's 35 editorial notes

The numbers in parentheses are starting OCR lines. Where OCR has lost exponents or fractions, use the scan before transcribing a theorem.

| Notes | What to recover |
|---|---|
| 1 (31082), 2 (31408), 3 (31774) | Meanings of fluid and weight, equilibrium in a sphere or ellipsoid with a variable force exponent, and the difficulty of justifying the canal argument. |
| 4 (31947), 5 (32018), 6 (32069) | Close parallel disks, the earth as potential reference and Newton's molecular model of air. The earth reference needs a physical approximation as well as a mathematical convention. |
| 7 (32181), 8 (32226), 9 (32285), 10 (32379) | Sign terminology, two-sphere forces, exchange with air and Thomson's breakdown measurements. Charge sign alone can miss redistribution in extended conductors. |
| 11 (32462), 12 (32766), 13 (33178), 14 (33267) | Distant disks, a long finite cylinder, two cylinders and opposed plates. Maxwell explicitly marks the problem of finite-cylinder charge distribution as unfinished in his discussion. Record the domains of the approximations. |
| 15 (33286), 16 (33445), 17 (33542), 18 (33735) | Dielectric constitution, mutual loading by a second condenser, charge bookkeeping through successive trial-plate operations, and manuscript development. At 33593–33643, opposite readings are combined to compare nearly equal capacities. |
| 19 (34195) | Repeated shell experiment, sensitivity control, analysis of the exponent and the stronger ideal problem. |
| 20 (34508), 21 (34633), 22 (34689), 23 (34786) | Finite disk thickness, two circles, an approximate square capacity, and a circular approximation to square plates. Keep the geometry change visible. |
| 24 (34874), 25 (34934), 26 (34971), 27 (35067), 28 (35091) | Finite surroundings, cylinder and wires, thermal change of leakage, comparison across substances and cylindrical condensers. |
| 29 (35198), 30 (35409), 31 (35429) | Electrical fishes, imbalance of opposed charges, and competing factors behind a perceived shock. Maxwell questions simple identification of a sensation with one circuit variable. Treat these historical records as observational evidence only. |
| 32 (35784), 33 (35834), 34 (35958), 35 (36250) | Iron and brine, salt concentration, uncertain chemical identifications and the globe-to-disk ratio. The final note is an explicit record of incompatible estimates. |

### Note 16 and the accompanying Lean calculation

[Pages 404–406](https://archive.org/details/electricalresear00caveiala/page/405/mode/1up). With first-condenser coefficients L,M,N set B=L+M and T=L+2M+N. With distant grounded condenser coefficients l,m,n set S=l+2m+n. Represent the induced common potential correction by y. Under the distant-conductor approximation the equations reduce to

    y R² = (B+Ty)S
    C = L+By

Eliminate y by multiplication. The useful identity is

    (C−L)(R²−TS) = B² S.

For S≥0 and R²>TS, the corrected capacity is at least L. For S>0 and B≠0 the inequality is strict. The three results are expressed in the companion Lean source as cavendish16_capacity_identity, cavendish16_capacity_ge and cavendish16_capacity_gt. Check the project's build log for their verification status. The proof begins with the two reduced equations. It supplies neither a derivation from the field equations nor an error estimate for neglecting variation across each conductor.

At R²=TS the identity forces B²S=0 for any solution. Dividing first would hide the compatibility condition. Physical interpretations near that boundary require a new model because the original separation assumption can fail.

### Three checks that deserve to stay alongside the proofs

1. **Note 19, 34195–34506.** Maxwell describes maintaining nearly equal potentials at the support, grounding the enclosing shell while leaving it in place and checking sensitivity via a separate induction signal. Charge creeping along a support and returning after discharge had been an interfering history-dependent signal. His introduction at 2960–2970 reports sensitivity to an exponent change of about 1/72,000. The derivation expands near an inverse square and drops quadratic terms. A finite null does not select a unique function of distance. The ideal theorem for every spherical shell is a stronger problem. One useful sublemma from 34459 onward is that f″(a+b)=f″(a−b) for every a>b>0 implies f″ is constant on the positive axis. For any u>v>0 set a=(u+v)/2 and b=(u−v)/2.
2. **Note 26, 34971–35066.** Maxwell contrasts glasses with different compositions and brings together conductivity, residual charge and apparent dielectric capacity. He doubts whether the apparent increase in capacity is intrinsic. His discussion of wax allows a different outcome around melting. Cross-check Art. 329 before interpreting a time-dependent capacitance.
3. **Note 35, 36250–36309.** Maxwell compares the ideal globe-to-disk ratio π/2 at equal diameter with Cavendish's mature 1.57, a reconstruction near 1.5054 from verbal comparisons, 1.56 versus 1.554 on recalculation and even 1.37 among later entries. Some figures are estimates supplied by Maxwell and some entries duplicate others. The transcription needs a row for the original witness, confidence and origin of each number. A pooled mean would erase those distinctions.

### A discrepancy that survives inspection of the print

I checked the [Cavendish PDF](https://archive.org/download/electricalresear00caveiala/electricalresear00caveiala.pdf), PDF pages 55, 481, 495 and 524. The first gives **one in 72,000** in the introduction. The second confirms the displayed expression for the corrected capacity on printed p. 405. The third, printed p. 419, gives **one in 21,600** for the exponent offset in Note 19. The last confirms the spread of ratios in Note 35.

On p. 419 let d be the largest undetectable deflection and D the positive calibration deflection. Maxwell uses D > 300d. His printed first-order relations compare |q| × 0.1478 with d/(486D). Multiplying 486 by 0.1478 gives 71.8308. Rounding that to 72 gives the published 21,600 denominator. Carrying the displayed decimals instead gives 21,549.24. The neglected nonlinear terms and approximate calibration preclude claiming a sharp exact bound from these figures. A ratio near 1,000 instead of 300 would produce the introductory scale. The displayed lower bound of 300 alone cannot establish it. The introduction and detailed note may address differing sensitivities. Keep both witnesses available. In Life at 24906–24919, Garnett credits Mr. MacAlister of St John's College with conducting the laboratory experiments and identifies Maxwell as the author of their mathematical account.

## Life, letters, essays, scientific retrospective and poems

[Campbell and Garnett, The Life of James Clerk Maxwell, 1882](https://archive.org/details/lifeofjamesclerk00camprich). The preface at 72–133 assigns most of Part I to Lewis Campbell, with extensive help from William Garnett in the later chapters, and the account of scientific work in Part II to Garnett. The father's diary, family albums, letters, essays and editors' recollections are distinct witnesses. Stokes read much of Part II in manuscript. These distinctions matter whenever the narrative switches between the first person, a letter addressed to Maxwell and prose by Maxwell.

### Part I, chapters I–XIV

| Chapters and OCR anchors | Reading path |
|---|---|
| I–III, 370, 1278, 2050 | Family history, Glenlair and school years. Use the preface to identify the basis for claims about childhood. These accounts provide context for the interest in mechanisms and drawing. |
| IV–V, 2933, 4591 | Early curves and the oval and meloid supplement near 4030. Around 5349–5352 a problem about rolling curves reverses which curves are given. Preserve the distinction between constructing a family and solving an inverse problem. |
| VI–VII, 6508, 8799 | Undergraduate and Trinity correspondence. Around 8448–8463 a discussion of Faraday's work on table turning offers an instructive control. Mechanical detection of unconscious pressure can explain a result without requiring the observer to be dishonest. |
| VIII, 9933 | Cambridge essays on decision, design, beauty, development of ideas, morality, language, analogies and autobiography. For the relational atlas read 10500–10896, especially 10832–10860. |
| IX–X, 10998, 12229 | Father's death, Aberdeen appointment and marriage. At 12902–12936 the letter of 13 November 1857 is **from Faraday**. The adjacent note quotes Maxwell's preface to his shorter treatise. They must be attributed separately. |
| XI, printed p. 314, especially 14978–15001 | King's College and Glenlair. In the letter of 21 April 1862 Maxwell describes a large optical box with adjustable slits and repeated alignment when one part is misplaced. The reliability of a match depends on instrument alignment. |
| XII, 15579 | Cambridge laboratory, teaching and correspondence. Compare the laboratory account near 15697 with the science retrospective at 24776–24839. |
| XIII, 18189 | Illness and recollections, including different named witnesses near 18559 and 18744. Preserve their voices in any chronology. |
| XIV, 19341 | Later essays including the 1873 question about determinism, the discussion of pain near 19824 and psychophysics around 20592. The diffusion passage at 19604–19648 is especially relevant to observability. |

**The atlas connection.** In the 1856 essay on analogies Maxwell asks whether apparently common principles reflect an interdependence in nature or the structure of thought. He points out that if relations within two pairs correspond, a relation to something outside the pairs can distinguish them. Lines 10653–10682 separate cancellation of physical effects from the logic of reasons. Lines 10832–10860 show how an attractive analogy can mislead when extended to a less understood subject. A practical reading rule follows. Write down a proposed correspondence, the quantities it preserves, and a measurement outside that correspondence that could distinguish the systems. For the RC stack and ladder that measurement can be the time scale under a controlled size change.

### Part II, all seven scientific groups

1. **Colour and optics, 20770–21919.** At 20985–21012 Garnett counts three matching conditions plus two disc-fill requirements. A modern linear algebra model can count independent equations. Nonnegative sector sizes, feasibility and the response of an actual observer require further conditions. The historical description of colour blindness is too broad to apply indiscriminately.
2. **Elastic solids, 21920–22117.** The hollow cylinder example quotes a retardation difference varying as inverse radius squared and principal directions at 45 degrees. For a linear elastic annulus with azimuthal displacement Ar+B/r, the engineering shear is its radial derivative minus displacement divided by radius, hence −2B/r². The optical conclusion also requires a constitutive relation.
3. **Geometry, 22118–22224.** A string unwinding from a catenary illustrates a tractrix. Compare the exhibited surface with the abstract problem of bending while preserving intrinsic distances.
4. **Mechanics, 22225–22359.** The discussion at 22293–22313 distinguishes small polhodes near the two extreme axes from large excursions near the intermediate axis. Stability around both extremes prevents a universal inference that the lowest eigenvalue must dominate every kind of motion.
5. **Saturn, 22360–22911.** At 22632–22662 short undulations can grow while long ones remain stable in a particular ring model. At 22848–22875 a mechanism preserves phase offsets of the satellites while translating a fivefold pattern. Pattern speed, individual motion and growth rate are separate quantities.
6. **Electricity and light, 22912–24964.** At 24517–24544 the excerpt on possible transmission mechanisms warns about nonuniqueness. The standards and Cavendish accounts at 24766–24919 connect directly with the two volumes above. At 24920–24944 the glass between jar coatings participates in a closed displacement account. Keep conduction and displacement current separate.
7. **Molecular physics, 24965–25696.** At 25267–25301 the footnote qualifies the reported proportionality of gas viscosity to absolute temperature. At 25539–25569 selective sorting motivates the demon discussion. At 25640–25662 tangential stresses undermine a pressure-only account of radiometer motion, bringing the gas–solid boundary condition into the explanation. At 25668–25685 the clay and plaster realization of Gibbs's surface uses shadow boundaries to indicate thermodynamic relations. A model of a surface and its optical projection are distinct contributions.

### Part III and the index

Part III begins at 25702 and ends at 29843, followed by an index beginning at 29846. Juvenile translations, occasional verse and serio-comic poems occupy separate groups. For examples consult the Sophocles translation at 26496, the telegraph clerk's valentine at 28661, units and molecular motion at 28755–28797, and the reply to Tait near 29488. These pieces document language, humour and disciplinary culture. Their scientific imagery should not silently become propositions attributed to Maxwell.

### Remaining work

This map does not exhaust the letters in Part I or replace a critical edition. I have not checked all names, mathematical symbols, plates, observational tables or discrepancies against the images. The exact date and provenance of every note still need manuscript comparison. Among the high-value checks are a transcription of the grouped 1863–64 trials, the original 1868 paper on v and any surviving calibration data behind the shell experiment. The two printed precision claims and the mismatched meeting location should remain in the evidence record.
