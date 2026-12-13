# Reading a finite recovery window

Jeromie Beasley · modern extension · 13 December 2026

[Maxwell, Treatise I, 1873, pp. 377–381](https://archive.org/details/electricandmagne01maxwrich/page/379/mode/1up), Arts. 328–330, gives the finite layer response. In equation (24) the initial short makes the terminal voltage vanish. The model can still have a nonzero voltage later. See [Absorption](../../Maxwell/Treatise/Absorption.lean) and [RecoveryArea](../../Maxwell/Treatise/RecoveryArea.lean).

The new question is whether a finite observation window can determine a weighted time. Assume two preparations on an unchanged, linear stack. Both use the same voltage scale, positive weights and positive finite time constants. Put $m=\sum_i w_i\tau_i$. This is a weighted mean if $\sum_i w_i=1$.

* $R(t)$ is the unit-voltage recovery from equation (24), exactly `openVoltage329` with voltage 1.
* $S(t)=\sum_i w_i e^{-t/\tau_i}$ models a rapid charge from rest followed immediately by disconnection. This preparation is an additional assumption. Art. 330 describes a different loaded run.

For $T>0$, the finite sum gives

$$
1-R(T)-S(T) = \frac{\sum_i w_i\tau_i(1-e^{-T/\tau_i})}{m}>0,
\qquad
m = \frac{\int_0^T S(t)\,dt}{1-R(T)-S(T)} .
$$

Each term in the numerator is strictly positive. The sum has units of time. It comes from integrating the second response. In particular, the formula needs the integral as well as two endpoints. It does not recover spatial ordering. At zero time the denominator vanishes. A small positive denominator amplifies errors in the voltage calibration.

## Checks

For weights 1/2 at times 1 and 3 the mean is 2. For weights 3/4 and 1/4 at those times the mean is 3/2. Both yield exactly $(e^{-t/3}-e^{-t})/4$ for the whole recovery trace. The second preparation separates the two for every positive time.

[RecoveryWindow.lean](../../Maxwell/Modern/RecoveryWindow.lean) has three steps. `recovery_gate_algebra` proves the strict denominator and quotient for general remaining fractions below one. `recovery_pulse_integral` evaluates the interval integral. `recovery_mean_from_finite_window` combines them with the existing response. The hypotheses suffice for the weighted sum without imposing normalization. The physical interpretation as a mean needs normalized weights.

The new identity is a modern consequence of a specified model. Maxwell is not credited with proposing the inverse experiment. No claim of historical priority, microscopic trapping, or uniqueness from noisy observations follows. AI assistance was used to derive and check the argument and to prepare the Lean source.

[Modern sampling note and replay](../../research/recovery/README.md) examine the additional readings needed to identify a finite mixture. The sampling argument is a written extension.
