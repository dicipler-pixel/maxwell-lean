# Zero Hour · What the recovery curve determines

Independent working note for Jeromie Beasley, 13 December 2026

The [finite integral](../../Maxwell/Modern/RecoveryWindow.lean) has a [Lean 4.36.0 check](https://github.com/dicipler-pixel/maxwell-lean/actions/runs/49105303026). The inverse results here are written arguments with executable checks. No priority claim is made.

## M1 · Which quantity is zero?

Use the finite stratified model in Maxwell, *Treatise* I (1873), [Chapter X, Arts. 328–330](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_2/Chapter_10), especially (24). Unit area. In the notation in [Absorption.lean](https://github.com/dicipler-pixel/maxwell-lean/blob/94fe3cd/Maxwell/Treatise/Absorption.lean), each layer has weight wᵢ = 4π C aᵢ kᵢ and relaxation time τᵢ = rᵢ/(4π kᵢ). The weights are positive, sum to one and have weighted mean time m = Σwᵢτᵢ = C R_dc. Assume all times finite and strictly positive. Divide terminal voltage by its positive charging voltage. The resulting recovery after the ideal instantaneous short is

    R(t) = Σ wᵢ(τᵢ/m − 1) exp(−t/τᵢ).

The existing Lean results Maxwell.art329_zero and Maxwell.art329_recovery give R(0)=0 and, unless all times coincide, R(t)>0 for every t>0. Subtract exp(−t/m) inside the exponential sum. Every resulting product has matching signs and at least one is positive. [RecoveryArea.lean](https://github.com/dicipler-pixel/maxwell-lean/blob/94fe3cd/Maxwell/Treatise/RecoveryArea.lean) proves the area law in Maxwell.art329_area. In this normalization ∫R dt over positive time is Var_w(τ)/m. Its units are time. It is not energy. The signed loaded discharge in Maxwell.art330_two_runs assumes the balance (29). With the stated charging sign the unnormalized open area is −D Q. That comparison repeats area information if D is known.

The model predicts terminal readings. Maxwell explicitly allowed other mechanisms. It has no electron-shell index, no quantized optical field and no human observer.

## M2 · Same initial reading and area, different curves

Use arbitrary common time units. The entries below are (time, weight).

| System | Atoms of the distribution | m | Area | R(1) |
|---|---|---:|---:|---:|
| A | (1, 1/2), (3, 1/2) | 2 | 1/2 | 0.08716297 |
| B | (1, 1/3), (2, 1/2), (4, 1/6) | 2 | 1/2 | 0.06848689 |
| C | (1, 3/4), (3, 1/4) | 3/2 | 1/2 | 0.08716297 |
| D | (1, 7/12), (7/4, 1/15), (3, 7/20) | 7/4 | 1/2 | 0.08716297 |

A and B give R_A=(exp(−t/3)−exp(−t))/4 and R_B=(exp(−t/4)−exp(−t))/6. For x=exp(−t/12),

    12(R_A − R_B) = x³(1−x)(x + x² + ⋯ + x⁸ − 2).

The last factor increases strictly on (0,1), with endpoints −2 and 6. Its unique zero is below 9/10 since the first three terms there already sum to more than 2. At t=1, x>11/12. Thus A starts above B after zero and falls below B after their only positive crossing at approximately 4.688673352012. For an exact bracket see [the rational bracket](logs/maxwell.log), which gives rational bounds on x. This is a bad time to probe that pair.

## M3 · A stronger ambiguity survives every time sample

A, C and D produce exactly the same R, including every derivative and integral, even with perfectly resolved time. D has a layer exactly at its own mean. Its coefficient vanishes. A and C have no such layer, yet they still disagree on the weights and mean. Even counting all visible rates would miss this ambiguity.

Here is the full classification for a finite positive model. Combine coincident times and discard zero coefficients. A nonzero exact trace on any interval of positive length determines a unique list of distinct visible times tⱼ and signed coefficients cⱼ. Indeed the difference of two proposed expansions is analytic, and the slowest surviving exponential can be isolated by multiplying by its inverse and taking the limit at infinity. Repeat on the finite remainder. This exact argument can be ill-conditioned in data.

Necessarily Σcⱼ=0. All negative coefficients must occur below all positive ones. Let L be the largest negative-coefficient time and U the smallest positive-coefficient time. A mean μ is admissible precisely when

    L < μ < U,    F(μ) = Σ μ cⱼ/(tⱼ−μ) ≤ 1.

At these visible times use weights μ cⱼ/(tⱼ−μ). Put any leftover weight 1−F at μ itself. These are all solutions up to splitting identical times and permuting the stack. To check the mean, sum wⱼ(tⱼ−μ)=μΣcⱼ=0. Conversely the measured coefficients force these weights. Since F″(μ)=Σ 2 tⱼ cⱼ/(tⱼ−μ)³>0 and F diverges at both ends, the set is empty, a singleton or a closed interval. Only the boundary solutions F=1 have no weight at the mean. A zero curve forces all times to coincide but leaves their common value arbitrary. Knowing one aggregate weight at a known visible time suffices because μ=tⱼ wⱼ/(wⱼ+cⱼ). An unspecified weight or a part of a coincident group does not suffice.

For A, F−1=−(μ−2)(2μ−3)/[2(μ−3)(μ−1)], so every μ in [3/2,2] works. Open Math independently proposed times 7 and 12 with coefficients −1/10,+1/10. Here F=μ/[2(μ−7)(12−μ)], hence [8,21/2]. The hidden weight is zero at the two boundaries and must be omitted there. Both examples check exactly.

## M4 · Where the disk returns

Take an allowed range 0<a<b and let p=b/a. Write Γ(p)=(p−1)/(p+1). For any t>0 the sharp bound is

    0 ≤ R(t) ≤ Γ(√p) [exp(−t/b) − exp(−t/a)].

To prove it, use the positive coefficient mass H = Σ wᵢ(τᵢ−m)₊/m, equal to the absolute negative mass. Bounding the positive and negative parts separately gives R≤H times the exponential range. On [a,b], (τ−m)₊≤(b−m)(τ−a)/(b−a), the straight chord through endpoint values. Therefore

    H ≤ (m−a)(b−m) / [m(b−a)]
      = Γ(√p) − (m−√(ab))² / [m(b−a)].

Both inequalities are sharp for the very same mixture at every positive time. Put mass √b/(√a+√b) at a and the rest at b. For equality these are the only aggregate masses. The lower bound is attained by a single relaxation time. The peak occurs at t=ab log(b/a)/(b−a). The maximum possible normalized recovery is Γ(√p)(1−1/p)p^(−1/(p−1)).

This has a known general explanation. The probabilities wᵢ and wᵢτᵢ/m have total variation distance H (half the L¹ distance) and Hilbert distance at most log p. [Cohen and Fausti, Corollary 5.2.1](https://arxiv.org/pdf/2309.02413) give the sharp tanh(distance/4) bound. Here tanh(log p/4)=Γ(√p). The elementary derivation specifies the extremal stack and time profile for this experiment. The contraction factor has prior literature.

When only a and b occur, a measured coefficient h obeys m²−[a+b−h(b−a)]m+ab=0. The two possible means multiply to ab. After scaling by √(ab) they form a reciprocal pair, with power sums satisfying exactly the recurrence from the disk chart. At the largest h the two roots coalesce. That coalescence is available for every p>1.

At the chart value p=3+2√2, Γ(p)²=1/2, Γ(√p)=√2−1 and the peak bound is about 0.2381923, at t≈2.127824a. There is no singularity at that p. In particular the chart ratio of ionization energies cannot be substituted for the relaxation-time ratio without independent physical evidence. Squaring Γ also loses the direction of a step.

## M5 · A different preparation can separate the aliases

Propose a second run on the unchanged stack, from a relaxed state, with an ideal instantaneous charge to the same voltage, then disconnect immediately. Equation (14) gives the initial layer fields proportional to 4πkᵢQ, and the open-circuit decay used in (24) gives the normalized candidate

    S(t)=Σ wᵢ exp(−t/τᵢ).

This additional preparation and the conclusions below are extensions. They require common weights and time constants, calibrated relative gain, negligible switching time and load, and no prior residual. S is not the loaded discharge from Art. 330. In a real dielectric check C and R_dc independently before attempting any inverse problem.

Termwise differentiation gives (R+S)′=−S/m. For two models with identical R on [0,T] and means m₁<m₂, D=S₂−S₁ satisfies D(0)=0 and D′+D/m₂=(1/m₁−1/m₂) S₁. Thus

    D(T)=(1/m₁−1/m₂)∫₀ᵀ exp(−(T−u)/m₂) S₁(u) du > 0.

Any one positive-time S measurement separates those means in exact arithmetic. Combining it with the exact R curve determines the distribution of relaxation times. Even that cannot recover spatial order or split identical layers.

For different R traces, subtract the differential equations and integrate by parts. The extra term in D(T) is −ΔR(T)+(1/m₂)∫₀ᵀ exp(−(T−u)/m₂)ΔR(u)du. With all times ≥a and pairwise discrepancies ≤ε_R uniformly and ≤ε_S at the S reading,

    |1/m₁−1/m₂| ≤ exp(T/a)[ε_S+(2−exp(−T/m₂))ε_R]/T.

This describes pairwise agreement. Double individual error bounds if both fits lie within the same measurement tolerance. This estimate grows poor for late readings. A sample grid alone cannot certify a uniform discrepancy without a regularity bound.

### A practical alternative with just three quantities

Measure R(T), S(T), and J(T)=the average of S on [0,T]. Integrate the same differential identity to obtain

    m = T J(T) / [1 − R(T) − S(T)].

The denominator equals Σwᵢτᵢ(1−exp(−T/τᵢ))/m and is positive. This recovers the mean without fitting exponentials or differentiating noisy data. One time gate integrates a continuum of readings. Two endpoint voltages alone generally do not replace it. The formula recovers a mean, not a layer list. If absolute errors are e_R,e_S,e_J and d=1−R−S>e_R+e_S, the quotient error is bounded by

    |m̂−m| ≤ [T e_J + m(e_R+e_S)] / [d−e_R−e_S].

Reject runs with inconsistent means at multiple gate lengths after propagating measurement uncertainty. For a known upper bound b use m≤b. For a raw S integrator implemented with uniform trapezoids of step h, the average integration error is at most h²/(12a²) because |S″|≤1/a². Include switch, clock and gain errors separately.

## M6 · Why point samples still need a layer limit

With no upper bound on the number of layers, even finitely many exact R readings plus one S reading do not in general fix m. Fix an interior m in (a,b), n distinct positive sample times uⱼ and one positive S time T. Consider the n+3 functions of τ

    1, τ, (τ/m−1)exp(−uⱼ/τ) for j=1,…,n, exp(−T/τ).

They are linearly independent on every open positive interval. Put x=1/τ and multiply by x. The result is a sum of affine polynomials times distinct exponentials. Strip the slowest polynomial successively as x→∞ after analytic continuation. If T equals one uⱼ the two polynomials 1/m−x and x at that rate remain independent. Choose one evaluation point on each side of m. Their columns are independent by the first two rows. Extend them to a basis of n+3 evaluation columns, possible by functional independence. Assign positive normalized weights of mean m by giving the extra points sufficiently small masses and balancing the original two. Now vary m slightly, keep the support, R samples, S sample and normalization fixed, and vary the required mean in row two. The matrix remains invertible and the exact solution weights stay positive by continuity. This proves the ambiguity. The executable examples in finite.py use times k log 2 for k=1,…,n and τⱼ=1/j, including n=12.

A useful converse holds with at most K distinct visible times per model. The difference of two curves contains at most 2K exponentials. Any nonzero linear combination of N distinct real exponentials has at most N−1 distinct zeros, by dividing by one exponential and applying Rolle’s theorem inductively. Both curves vanish at 0. Thus 2K−1 distinct positive exact matches suffice to establish equality of R, and one S reading then resolves the mean. This is a sufficient count. Closely spaced times can still be extremely ill-conditioned.

## M7 · Numerical scope

In design.py the reference is A. At T=2 and per-reading tolerance 0.001, the 16 R samples admitted 905 of 1,001 candidate means on the chosen grid. Adding one S reading reduced this to 21. Two endpoints plus the S average admitted 19. Read [grid.csv](expected/grid.csv) for other tolerances, times and results. The upper endpoint 2.3 is a search limit. Solver residuals are in [the solver log](logs/profile.log). These are finite numerical comparisons. The identities above and the finite-data counterexamples carry the analytic claims.

The one-million-mixture stress test and eight million endpoint error combinations in envelope.py provide checks to floating precision. They do not imply experimental precision. The tiny excess of the floating worst ratio over 1 is recorded. The exact bound follows from the quotient algebra. A near-invisible split around 2 by ±0.001 with total weight 1/2 gives only about 4.60×10⁻⁸ maximum normalized change on the tested grid. This is why a mathematically distinct layer may be unrecoverable.

## M8 · A third preparation and finite pulse duration

One further consistency check follows from Maxwell’s steady series current. Disconnect after a long steady charge without applying the short. Initial layer voltage fractions are wᵢτᵢ/m. Call the normalized response P(t). Then P=R+S pointwise, and m=∫₀ᵀ S/(1−P(T)), where the integral is over time and the denominator is constant in the integral. Direct P gives a test for an imperfect R or S preparation. It does not provide independent microscopic identification. The derivative at zero of P is −1/m, a different and noise-sensitive estimate.

Test the finite-width assumption explicitly. Replace the instantaneous charging current from rest by a rectangular current of duration d and total charge Q, under the additional assumption of a linear time-invariant stack whose unit impulse kernel is S. Normalize the pulse-end voltage by Q/C to obtain c_d. Each layer gets a factor gᵢ=(τᵢ/d)(1−exp(−d/τᵢ)). The normalized curve after switch-off is S_d(t)=Σ wᵢ gᵢ exp(−t/τᵢ)/c_d, with c_d=Σwᵢgᵢ. Therefore

    d c_d = m [1 − P(d)]
    S_d(t) = [P(t) − P(t+d)] / [1 − P(d)].

The second equation uses only normalized curves. It is a stringent shape check with no fitted m. Its success does not determine m through that equation alone. If c_d is independently calibrated, the first equation gives m. This is the earlier gate integral implemented by a rectangular pulse. Assuming the same finite kernel for a reverse current pulse adjusted to zero terminal voltage at its end, the appropriate recovery is R_d(t)=P(t+d)−P(d) S_d(t). A passive short need not produce rectangular current.

The finite-pulse effect is visible in pulse.csv. With A, T=2 and d=1, substituting S_d for S without adjustment returns 2.07539 instead of 2. In three-runs.csv a separate 1% error in the gain of P alone at T=0.01 gives a spurious negative estimate. Never interpret a near-zero denominator as a negative physical relaxation time. Verify the gains and separately calibrated C and R_dc. All of these figures are dimensionless model calculations in common time units.

There is a familiar probability interpretation. If a waiting time is drawn from an exponential mixture with survival S, its mean is m. P is the equilibrium residual-life survival (integrated tail divided by m), and R is the difference between that survival and S. This observation gives a second derivation of the gate. It does not imply that this waiting-time law governs photons in a given experiment.
