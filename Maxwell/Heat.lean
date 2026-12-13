/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic

/-!
# Cooling in a finite harmonic expansion

Theory of Heat, chapter XVIII, pp. 263–264, 1902 impression with Rayleigh's additions
(Internet Archive theoryofheat00maxwrich). A conditional, finite version of the
fundamental harmonic argument. We assume the modal expansion at an observation point.
No infinite series, heat equation or assertion of a nonzero projection is hidden here.
-/

open Filter Topology
namespace Maxwell

/-- Chapter XVIII, p. 264. Divide the measured temperature by the fundamental decay.
Every strictly faster component disappears. The remaining coefficient may be zero. -/
theorem heat_fundamental_limit {ι : Type*} (s : Finset ι) (a r : ι → ℝ) (A r₀ : ℝ)
    (h : ∀ i ∈ s, r₀ < r i) :
    Tendsto (fun t : ℝ => (A * Real.exp (-r₀ * t) +
      ∑ i ∈ s, a i * Real.exp (-r i * t)) / Real.exp (-r₀ * t)) atTop (𝓝 A) := by
  have term (i : ι) (hi : i ∈ s) :
      Tendsto (fun t : ℝ => a i * Real.exp (-r i * t) / Real.exp (-r₀ * t))
        atTop (𝓝 0) := by
    have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr (h i hi)))
    simp only [Function.comp_def, id] at lim
    have eq : (fun t : ℝ => a i * Real.exp (-r i * t) / Real.exp (-r₀ * t)) =
        (fun t : ℝ => a i * Real.exp (-(t * (r i - r₀)))) := by
      funext t
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    rw [eq]
    simpa using lim.const_mul (a i)
  have lim := tendsto_finsetSum s term
  simp only [Finset.sum_const_zero] at lim
  have main := lim.const_add A
  simp only [add_zero] at main
  simp only [add_div, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  simpa only [div_eq_mul_inv, Finset.sum_mul] using main

end Maxwell
