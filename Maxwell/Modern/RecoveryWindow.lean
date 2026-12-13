/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Treatise.RecoveryArea
import Mathlib

/-!
# Finite-time recovery with a second preparation

Modern consequence of the finite layer model in Maxwell, Treatise I, 1873,
Arts. 328–330, pp. 377–381, electricandmagne01maxwrich, especially (24).
Only R is the unit-voltage open recovery of (24). The second preparation S
assumes a rapid charge from rest and the same positive weights and times.
This extra preparation and the inverse identity are not attributed to Maxwell.
The integral has units of time. Nothing here identifies the order of layers.
-/

namespace Maxwell
open scoped BigOperators

/-- Algebraic part. The loss of each mode is strictly positive when its
remaining fraction is less than one. Positivity of the denominator follows
without either a time parameter or normalization of the weights. -/
theorem recovery_gate_algebra
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w τ E : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hτ : ∀ i, 0 < τ i)
    (hE1 : ∀ i, E i < 1) :
    let m := ∑ i, w i * τ i
    let R := 1 / m * ∑ i, w i * (τ i - m) * E i
    let S := ∑ i, w i * E i
    let I := ∑ i, w i * τ i * (1 - E i)
    0 < 1 - R - S ∧ m = I / (1 - R - S) := by
  dsimp only
  set m := ∑ i, w i * τ i with hm
  set R := 1 / m * ∑ i, w i * (τ i - m) * E i with hR
  set S := ∑ i, w i * E i with hS
  set I := ∑ i, w i * τ i * (1 - E i) with hI
  have hmpos : 0 < m := by
    rw [hm]
    exact Finset.sum_pos (fun i _ => mul_pos (hw i) (hτ i))
      Finset.univ_nonempty
  have hIpos : 0 < I := by
    rw [hI]
    exact Finset.sum_pos (fun i _ =>
      mul_pos (mul_pos (hw i) (hτ i)) (sub_pos.mpr (hE1 i)))
      Finset.univ_nonempty
  have hsum : R + S = (∑ i, w i * τ i * E i) / m := by
    rw [hR, hS, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
    ring
  have hnumer : m - ∑ i, w i * τ i * E i = I := by
    calc
      m - ∑ i, w i * τ i * E i =
          (∑ i, w i * τ i) - ∑ i, w i * τ i * E i := by rw [← hm]
      _ = ∑ i, (w i * τ i - w i * τ i * E i) := by
        rw [Finset.sum_sub_distrib]
      _ = I := by
        rw [hI]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hgate : 1 - R - S = I / m := by
    rw [show 1 - R - S = 1 - (R + S) by ring, hsum, ← hnumer]
    field_simp [ne_of_gt hmpos]
  have hden : 0 < 1 - R - S :=
    hgate.symm ▸ div_pos hIpos hmpos
  refine ⟨hden, ?_⟩
  rw [hgate]
  field_simp [hmpos.ne', hIpos.ne']

/-- Finite-sum FTC for the uncentered exponential response. -/
theorem recovery_pulse_integral
    {ι : Type*} [Fintype ι]
    (w τ : ι → ℝ) (T : ℝ) (hτ : ∀ i, 0 < τ i) :
    (∫ t in (0 : ℝ)..T, ∑ i, w i * Real.exp (-(t / τ i))) =
      ∑ i, w i * τ i * (1 - Real.exp (-(T / τ i))) := by
  have hderiv (i : ι) (t : ℝ) :
      HasDerivAt (fun x : ℝ => w i * τ i * (1 - Real.exp (-(x / τ i))))
        (w i * Real.exp (-(t / τ i))) t := by
    have hj : HasDerivAt (fun x : ℝ => -(x / τ i)) (-(1 / τ i)) t := by
      convert ((hasDerivAt_id t).div_const (τ i)).neg using 1
      funext x
      rfl
    convert (hj.exp.const_mul (-(w i * τ i))).const_add (w i * τ i) using 1
    · ext x
      ring
    · field_simp [ne_of_gt (hτ i)]
  have hint (i : ι) :
      IntervalIntegrable (fun t : ℝ => w i * Real.exp (-(t / τ i)))
        MeasureTheory.volume 0 T := by
    exact
      (by fun_prop :
        Continuous (fun t : ℝ => w i * Real.exp (-(t / τ i)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  apply Finset.sum_congr rfl
  intro i hi
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv i t) (hint i)

/-- Modern two-preparation identity for Art. 329. The readout is a mean time
when the positive weights sum to one. The weighted sum identity also holds without that normalization. -/
theorem recovery_mean_from_finite_window
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w τ : ι → ℝ) (T : ℝ)
    (hw : ∀ i, 0 < w i) (hτ : ∀ i, 0 < τ i)
    (hT : 0 < T) :
    let m := ∑ i, w i * τ i
    let R := openVoltage329 Finset.univ w τ m 1 T
    let S := ∑ i, w i * Real.exp (-(T / τ i))
    0 < 1 - R - S ∧ m =
      (∫ t in (0 : ℝ)..T, ∑ i, w i * Real.exp (-(t / τ i))) / (1 - R - S) := by
  let E : ι → ℝ := fun i => Real.exp (-(T / τ i))
  have hE1 : ∀ i, E i < 1 := by
    intro i
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hT (hτ i)))
  dsimp only
  rw [recovery_pulse_integral w τ T hτ]
  exact recovery_gate_algebra w τ E hw hτ hE1

end Maxwell
