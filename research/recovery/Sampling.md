# What one later reading can settle

Companion to [the recovery derivations](Proofs.md), M5–M8 · Jeromie Beasley research audit · 13 December 2026

**In the ideal finite Maxwell model, pair the two preparations at K−1 distinct positive times. One additional reading from the steady-charge decay, strictly later than the last pair, separates every remaining candidate with at most K distinct relaxation times.** At an earlier time that same reading can fail. The proof also says which trace must be higher.

This extends the sufficient count in M6 in a different direction. M6 uses a bound on visible recovery modes. Here K bounds **all distinct relaxation times**, including a possible time at the mean that disappears from the recovery. Equal time constants are merged. The result concerns identifiability in exact arithmetic. No optical experiment, physical shell assignment, or claim of publication priority follows.

## 1 · Three preparations and an example

Take positive weights w summing to one, positive finite times τ and mean m = Σwτ. Assume the calibrated common linear stack and instantaneous operations of the earlier note. The normalized observables are

    S(t) = Σ w exp(−t/τ)            rapid charge from rest, disconnect
    P(t) = Σ (wτ/m) exp(−t/τ)       long steady charge, disconnect
    R(t) = P(t) − S(t)               long steady charge, instantaneous short, disconnect

Thus P(0) = S(0) = 1 and P′(t) = −S(t)/m. The direct P experiment uses another preparation. If only R and S are available, record both at the final time and add them. Counting P as one scalar assumes it can be measured independently.

Here are two stacks with different means and the same two readings at t = log 2. Units of time are common and arbitrary.

| Stack | (τ, w) | m | P(log 2) | S(log 2) | R(log 2) | P(2 log 2) |
|---|---|---|---|---|---|---|
| A | (1/3, 3/71), (1/7, 68/71) | 75/497 | 3/160 | 29/2272 | 17/2840 | 31/20480 |
| B | (1/5, 85/213), (1/11, 128/213) | 105/781 | 3/160 | 29/2272 | 17/2840 | 19/32768 |

There is another P crossing at approximately 0.3276567441, between zero and log 2. A reading there fails completely. At every time after log 2, P for A exceeds P for B. This is forced by the mathematics below.

## 2 · Why the later reading works

Suppose models 1 and 2 share both R and S at K−1 increasing positive times. They also agree at t₀ = 0 by normalization. Let H = P₁ − P₂. At all K points H vanishes and

    H′(tᵢ) = (1/m₂ − 1/m₁) S(tᵢ).

A nonzero sum of N distinct real exponentials has at most N−1 zeros counting multiplicity on any interval. Divide by a nonvanishing term, differentiate and apply Rolle's theorem with multiplicities. Induction proves the claim. This applies also to sums of polynomials times distinct exponentials, with N equal to the sum of one plus each polynomial degree. After dividing by one exponential the derivative lowers its polynomial degree by one and preserves the others' degrees.

H contains at most 2K different exponentials. When both means coincide, the K zeros have multiplicity at least two. H must vanish identically. Distinct exponentials are linearly independent, so equal P fixes the distribution of rates r = 1/τ and tilted weights p = wτ/m. The inverse map is m = 1/Σpr and w = mpr.

When the means differ, all K derivatives have the same strict sign since S is positive. Each successive pair of zeros forces at least one additional zero strictly between them. That accounts for K + (K−1) = 2K−1 zeros. There can be no others. In particular, beyond the last pair

    sign(P₁(t) − P₂(t)) = sign(m₁ − m₂).

The final P reading therefore distinguishes the means and hence the distributions. The count also forces each model in such an ambiguous pair to have exactly K modes with disjoint supports. If one model has fewer than K modes, or the models share even one rate, K−1 pairs already suffice to separate them unless they represent the same aggregate. This last conclusion uses an actual support restriction. An instrument that fails to resolve a mode cannot justify dropping it.

For K = 1, there are no positive-time pairs. One P reading suffices. For general K, this design uses 2K−1 scalar readings at K positive times. The supplementary preparation has a cost. S alone at 2K−1 distinct positive times also identifies the mixture by the same zero bound and S(0)=1. The advantage here is fewer distinct times with matched preparations and a prediction of how the alternatives order themselves.

### Two consequences for the experiment

**A finite last exposure works.** Keep the pairs instantaneous as above. Replace the last P sample by its integral against any known finite nonnegative measure supported at and after the last pair, with positive mass strictly later. The difference H has one strict sign there apart from the shared endpoint. Its integral has that sign too. This includes a common rectangular exposure. It excludes unknown relative gains and a filter with negative lobes. With signed weights the two positive late differences H(u) and H(v) can be made to cancel using weights H(v) and −H(u). This argument gives no universal positive noise margin.

**The ambiguous rate lists interlace.** Write x = exp(−t) and order the 2K rates from smallest to largest. The coefficients of H as a sum of powers of x are positive from model 1 and negative from model 2. They must alternate. In particular the larger-mean model owns the slowest rate because its P is higher for all sufficiently late t. The other model owns the fastest rate. In the example the rates are 3, 5, 7, 11 in that order.

Here is a sign-count proof. A sum of distinct real powers on x > 0 with nonzero coefficients has at most as many positive roots, counted with multiplicity, as coefficient sign changes in exponent order. Divide by the smallest power. The new constant term has the first sign. Differentiating drops it and preserves the signs of the others. Rolle gives at least the original root count minus one for the derivative. If the first two signs agree and there is a root, near zero the function initially moves away from zero. Its derivative must also vanish strictly before the first root. This supplies the extra root needed in that case. Induct from a single term. Here 2K−1 positive roots force all 2K−1 sign changes. The claim applies to exact ambiguous pairs with unequal means. It gives no general alternation law for empirical spectra.

## 3 · Why dropping the last reading generally fails

Fix **any** K−1 such times and any interior K-mode stack with distinct positive rates r and positive weights p. Temporarily free the normalization of p. Consider the map from the 2K parameters (p,r) to the K pairs (P(tᵢ), P′(tᵢ)), including time zero. Its infinitesimal variation of P is

    δP(t) = Σ (δpⱼ − pⱼ δrⱼ t) exp(−rⱼt).

A null vector of the Jacobian would produce at least 2K zeros counting multiplicity. The polynomial-exponential zero bound forces δP ≡ 0, and independence forces every parameter variation to vanish. This square Jacobian is invertible.

The inverse function theorem now realizes all sufficiently small changes of the 2K outputs. Keep P(tᵢ) fixed and prescribe P′(tᵢ) = −λ S(tᵢ), varying λ slightly around 1/m. At zero this keeps Σp = 1 and forces Σpr = λ. Positivity and distinct rates persist. Translating back to w fixes every sampled S and R but changes m = 1/λ. This proves local ambiguity for every interior K-mode model. The argument also works inside an open allowed rate interval. For known m the ambiguity disappears.

A normalized K-mode model has an open parameter chart of dimension 2K−1. No continuous observation map into fewer scalar coordinates can be injective on this chart, by invariance of domain after padding the codomain with zeros. The count is sharp within continuous fixed designs. It does not guarantee usable accuracy. Taking the last reading too close to the last pair or too late makes the difference arbitrarily small.

## 4 · Prior art and boundaries

| Source | What was already known or independently established |
|---|---|
| [Maxwell, Treatise I, Arts. 328–330](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_2/Chapter_10) and [the Lean source at 94fe3cd](https://github.com/dicipler-pixel/maxwell-lean/blob/94fe3cd/Maxwell/Treatise/Absorption.lean) | Stratified dielectric recovery and its signed cancellation. The sampling result above is a written extension. It has no Lean certificate. |
| [Whitt, 1985, stationary excess operator](https://www.columbia.edu/~ww2040/RenewalPrStationaryExcessOp.pdf) | For a survival function S with finite mean m, the stationary residual survival is the integrated remaining tail divided by m. Thus m[1−P(T)] = ∫₀ᵀ S holds well beyond exponential mixtures under that definition of P. This limits any novelty claim for the integral identity. |
| [di Dio & Schmüdgen, the moment cone](https://arxiv.org/abs/1809.00584) | General truncated moment theory and atomic representations. Finite representation does not imply unique recovery. |
| [Generalized Prony methods](https://na.math.uni-goettingen.de/pdf/general-Prony1.pdf) and [Batenkov & Yomdin on confluent Prony accuracy](https://doi.org/10.1137/110836584) | Sparse exponential reconstruction, confluent Jacobians and conditioning are established subjects. The application here has an unknown common derivative scale tied to the mean. |
| [2025 electrical diagnostics review, §3.7.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11990981/) | Real recovery-voltage procedures vary finite charge and short times. Treating measured traces as exact P, R and S without protocol validation would invalidate the theorem's application. |
| [Mishra et al., Measurement, May 2026](https://doi.org/10.1016/j.measurement.2026.120968) | Transformer insulation assessment uses a full depolarization current profile. This is a different observable and objective from identifying individual ideal relaxation times. |
| [2026 distribution-of-relaxation-times review](https://doi.org/10.1016/j.coelec.2025.101789) and [Py et al., 2026](https://doi.org/10.1149/1945-7111/ae8ebb) | Electrochemical impedance inversion also studies relaxation spectra, including response classes richer than finite positive Debye sums. |

This targeted search covered recovery voltage, dielectric absorption, stationary excess, moment spaces, Prony reconstruction and normalized derivatives. It establishes nearby literature and novelty risks. I did not locate an exact statement of the matched-time, unknown-scale ordering rule in the sources checked. A literature search cannot establish priority. The current engineering papers are contextual comparisons from abstracts or public excerpts.

## 5 · Replay

Run `python verify.py` with assertions enabled. The script uses Python's standard library. It checks A and B using rational arithmetic in both parameterizations, brackets the interior crossing in exp(−t), and independently examines 173,195 two-rate models with integer rates from 1 to 11 and P weights in steps of 1/3150. Exactly one unordered pair shares both readings on that grid. The final sign agrees. A separate determinant-polynomial check covers K = 1 through 10. These are finite checks of the argument, not a substitute for the proof or a measurement of physical light.
