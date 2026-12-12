/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Treatise.Absorption
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A modern comparison of two preparations in Arts. 329–330

Treatise I, 1873, pp. 379–381, electricandmagne01maxwrich, equations (24), (29).
Two identical steady charges and initial shorts. One run is left open, the other
connected to a load immediately after the initial impulse. The equality between
runs is a consequence we draw here. We assume the layer model and the balance
equation, not the printed intermediate sign in (30).
-/
namespace Maxwell
open MeasureTheory
variable {ι : Type*} (s : Finset ι) (w τ : ι → ℝ) (m V : ℝ)

/-- Equation (24) in weighted time constants, for t ≥ 0. -/
noncomputable def openVoltage329 (t : ℝ) : ℝ :=
  (V / m) * ∑ i ∈ s, w i * (τ i - m) * Real.exp (-(t / τ i))

/-- Time integral over the open recovery, with zero and infinite time constants excluded. -/
theorem art329_integral (ht : ∀ i ∈ s, 0 < τ i) :
    (∫ t in Set.Ioi (0 : ℝ), openVoltage329 s w τ m V t) =
      V / m * ∑ i ∈ s, w i * (τ i - m) * τ i := by
  let f := fun i t => w i * (τ i - m) * Real.exp (-((τ i)⁻¹) * t)
  have neg (i) (hi : i ∈ s) : -((τ i)⁻¹) < 0 := neg_neg_of_pos (inv_pos.mpr (ht i hi))
  have hi : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ)) := by
    intro i h
    exact (integrableOn_exp_mul_Ioi (neg i h) 0).const_mul _
  have he (t : ℝ) : openVoltage329 s w τ m V t = V / m * ∑ i ∈ s, f i t := by
    simp only [openVoltage329, f, div_eq_mul_inv, neg_mul, mul_comm t]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum s hi]
  congr 1
  apply Finset.sum_congr rfl
  intro i h
  unfold f
  rw [integral_const_mul, integral_exp_mul_Ioi (neg i h)]
  simp

/-- Under the normalized weight and mean identities the area is V times variance / mean. -/
theorem art329_area (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (ht : ∀ i ∈ s, 0 < τ i) (_hp : 0 < m) :
    (∫ t in Set.Ioi (0 : ℝ), openVoltage329 s w τ m V t) =
      V / m * ∑ i ∈ s, w i * (τ i - m)^2 := by
  rw [art329_integral s w τ m V ht, ← neg_inj, ← mul_neg, ← mul_neg,
      ← art330_signed s w τ m hw hm, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

/-- D is internal plus external resistance. Q excludes the initial short and
has the charging direction as positive. -/
theorem art330_two_runs (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (ht : ∀ i ∈ s, 0 < τ i) (hp : 0 < m) {D Q : ℝ}
    (h29 : m * D * Q = V * ∑ i ∈ s, w i * τ i * (m - τ i)) :
    (∫ t in Set.Ioi (0 : ℝ), openVoltage329 s w τ m V t) = -(D * Q) := by
  rw [art329_area s w τ m V hw hm ht hp]
  rw [art330_signed s w τ m hw hm] at h29
  field_simp
  linarith

end Maxwell
