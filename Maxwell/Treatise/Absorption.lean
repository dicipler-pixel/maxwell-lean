/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic

/-!
# Stratified dielectric, with a sign check on Art. 330

Treatise I (1873, electricandmagne01maxwrich), Arts. 328–330, pp. 377–381,
especially (24), (29)–(31). Compare 1881, treatiseonelectr01maxwrich, pp. 417–419.
Unit area. Put wᵢ = 4π C aᵢ kᵢ, τᵢ = rᵢ/(4π kᵢ), m = CR. Thus Σw = 1,
Σwτ = m. The normalized open voltage (24) multiplied by m is the sum below.
This is algebra after the impulse. No assertion about all mechanisms of absorption.
For (29) take positive Q in the original charging direction. After clearing m,
the signed right side per unit charging voltage is Σ w τ (m−τ).
In the same normalization the printed (30) is Σ w τ² − m².
-/
namespace Maxwell
open Finset
variable {ι : Type*} (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)

/-- Art. 329, eq. (24). The impulse cancels the terminal voltage. -/
theorem art329_zero (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m) :
    ∑ i ∈ s, w i * (τ i - m) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hm, ← sum_mul, hw, one_mul, sub_self]

/-- Center the response around its value at the mean time. -/
theorem art329_center (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (f : ℝ → ℝ) :
    ∑ i ∈ s, w i * (τ i - m) * f (τ i) =
    ∑ i ∈ s, w i * (τ i - m) * (f (τ i) - f m) := by
  simp only [mul_sub (w _ * (_ - _)) (f _) (f _), sum_sub_distrib]
  rw [← sum_mul, art329_zero s w τ m hw hm, zero_mul, sub_zero]

/-- The sign in Art. 329 needs no assumption ordering the full weighted coefficients.
Finite, positive relaxation times only. -/
theorem art329_recovery (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hwpos : ∀ i ∈ s, 0 < w i) (htau : ∀ i ∈ s, 0 < τ i) (hp : 0 < m)
    (hne : ∃ i ∈ s, τ i ≠ m) {t : ℝ} (ht : 0 < t) :
    0 < ∑ i ∈ s, w i * (τ i - m) * Real.exp (-(t / τ i)) := by
  let f := fun x : ℝ => Real.exp (-(t / x))
  have mono {x y : ℝ} (hx : 0 < x) (h : x < y) : f x < f y :=
    Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left ht hx h))
  rw [art329_center s w τ m hw hm f]
  have pos (i : ι) (hi : i ∈ s) (h : τ i ≠ m) :
      0 < w i * (τ i - m) * (f (τ i) - f m) := by
    rw [mul_assoc]
    apply mul_pos (hwpos i hi)
    rcases lt_or_gt_of_ne h with hl | hg
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (mono (htau i hi) hl))
    · exact mul_pos (sub_pos.mpr hg) (sub_pos.mpr (mono hp hg))
  apply sum_pos'
  · intro i hi
    by_cases he : τ i = m
    · simp [he]
    · exact (pos i hi he).le
  · obtain ⟨i, hi, h⟩ := hne
    exact ⟨i, hi, pos i hi h⟩

/-- Art. 330, eq. (29) with final displacement zero, in the normalization above. -/
theorem art330_signed (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m) :
    ∑ i ∈ s, w i * τ i * (m - τ i) = -(∑ i ∈ s, w i * (τ i - m)^2) := by
  calc
    _ = ∑ i ∈ s, (-(w i * (τ i - m)^2) - w i * (τ i - m) * m) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_neg_distrib, ← sum_mul, art329_zero s w τ m hw hm,
        zero_mul, sub_zero]

/-- Printed (30), p. 380, is the negative of (29) after substitution. -/
theorem art330_printed_opposite (hm : ∑ i ∈ s, w i * τ i = m) :
    (∑ i ∈ s, w i * τ i ^ 2) - m^2 = -(∑ i ∈ s, w i * τ i * (m - τ i)) := by
  simp only [pow_two, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hm]
  ring

/-- Two equal unit capacitances, resistances 1 and 4, unit charging voltage,
m = 5/2. Before dividing by total circuit resistance, the values disagree. -/
theorem art330_counterexample :
    let m : ℝ := 5 / 2
    ((1 / 2 * 1 * (m - 1) + 1 / 2 * 4 * (m - 4)) / m = -9 / 10) ∧
    ((1 / 2 * 1^2 + 1 / 2 * 4^2 - m^2) / m = 9 / 10) := by
  norm_num

/-- Eq. (29) gives a strictly negative signed discharge for a heterogeneous stack
with positive voltage and resistance. A homogeneous stack can give zero. -/
theorem art330_negative (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hp : 0 < m) (hwpos : ∀ i ∈ s, 0 < w i) (hne : ∃ i ∈ s, τ i ≠ m)
    {V D Q : ℝ} (hv : 0 < V) (hd : 0 < D)
    (h29 : m * D * Q = V * ∑ i ∈ s, w i * τ i * (m - τ i)) : Q < 0 := by
  have hvar : 0 < ∑ i ∈ s, w i * (τ i - m)^2 := by
    apply sum_pos'
    · exact fun i hi => mul_nonneg (hwpos i hi).le (sq_nonneg _)
    · obtain ⟨i, hi, h⟩ := hne
      exact ⟨i, hi, mul_pos (hwpos i hi) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))⟩
  rw [art330_signed s w τ m hw hm] at h29
  by_contra! h
  exact (mul_neg_of_pos_of_neg hv (neg_neg_of_pos hvar)).not_ge
    (h29 ▸ mul_nonneg (mul_pos hp hd).le h : 0 ≤ V * -(∑ i ∈ s, w i * (τ i - m)^2))

/-- Dynamical Theory (1865), §90, p. 496, eq. (61), dynamicaltheoryo00maxw.
Compare Niven I p. 576 (scientificpapers01maxwuoft). If residual displacements
are bᵢ−q, substituting into the preceding balance brings the internal resistance
to the left. Here q is positive in the discharge direction. -/
theorem dynamical90_balance (r b : ι → ℝ) {R q : ℝ}
    (h : ∑ i ∈ s, r i * (b i - q) = q * R) :
    (R + ∑ i ∈ s, r i) * q = ∑ i ∈ s, r i * b i := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  rw [add_mul, mul_comm R, ← h, sub_add_cancel]

/-- Same page. Dropping the internal resistance changes any nonzero discharge
if the stack resistance is positive. -/
theorem dynamical90_missing_resistance {R r q : ℝ} (hr : 0 < r) (hq : q ≠ 0) :
    (R + r) * q ≠ R * q := by
  rw [add_mul]
  exact fun h => (mul_ne_zero hr.ne' hq) (by linarith)

end Maxwell
