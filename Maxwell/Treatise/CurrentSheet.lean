/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The receding image for one separated mode

Treatise vol. II, Art. 659, 1873 p. 267, eqs. (22)–(23). The bracketed
footnote on p. 271 of the 1881 edition stresses that (22) was derived
only on the sheet. We impose the unforced condition there alone.

This is a modern conditional result for a positive-side profile already
separated as A(t) exp(−κz), with its horizontal factor suppressed. Physical
decay uses κ > 0 and R > 0. No Fourier decomposition, harmonic extension
argument, or uniqueness for arbitrary current sheets is assumed proved here.
The derivative in z at zero uses the smooth extension of this profile,
not a derivative across the two physical half-spaces.

Scans: electricandmagne02maxwrich, treatiseonelect02maxwrich.
-/

namespace Maxwell

/-- One separated positive-side profile. -/
noncomputable def sheetMode659 (A : ℝ → ℝ) (κ z t : ℝ) : ℝ :=
  A t * Real.exp (-κ * z)

/-- Normal derivative at the sheet on the positive-side extension. -/
theorem art659_normal (A : ℝ → ℝ) (κ t : ℝ) :
    deriv (fun z => sheetMode659 A κ z t) 0 = -κ * A t := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-κ)).exp).const_mul (A t)
  simpa [sheetMode659, mul_comm] using h.deriv

/-- The boundary evolution law alone fixes this mode for nonnegative times. -/
theorem art659_amplitude {A : ℝ → ℝ} {κ R : ℝ}
    (hA : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt A
      (R * deriv (fun z => sheetMode659 A κ z s) 0) (Set.Ici s) s)
    (hc : ContinuousOn A (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    A t = A 0 * Real.exp (-(R * κ * t)) := by
  let F := fun s : ℝ => A s * Real.exp (R * κ * s)
  have hcont : ContinuousOn F (Set.Icc 0 t) := by
    exact (hc.mono Set.Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hz : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt F 0 (Set.Ici s) s := by
    intro s hs
    have ha := hA s hs.1
    rw [art659_normal] at ha
    have he : HasDerivAt (fun x : ℝ => Real.exp (R * κ * x))
        (Real.exp (R * κ * s) * (R * κ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (R * κ)).exp
    have h := ha.mul (he.hasDerivWithinAt (s := Set.Ici s))
    convert h using 1; ring
  have heq := constant_of_has_deriv_right_zero hcont hz t ⟨ht, le_rfl⟩
  have hmul : A t * Real.exp (R * κ * t) = A 0 := by simpa [F] using heq
  calc
    A t = A t * Real.exp (R * κ * t) * Real.exp (-(R * κ * t)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = _ := by rw [hmul]

/-- Eq. (23) within this class. The equality is algebraic for all z,
and the image interpretation applies for z, R nonnegative. -/
theorem art659_image {A : ℝ → ℝ} {κ R : ℝ}
    (hA : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt A
      (R * deriv (fun z => sheetMode659 A κ z s) 0) (Set.Ici s) s)
    (hc : ContinuousOn A (Set.Ici 0)) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sheetMode659 A κ z t = sheetMode659 A κ (z + R * t) 0 := by
  unfold sheetMode659
  rw [art659_amplitude hA hc ht, mul_assoc, ← Real.exp_add]
  ring_nf

end Maxwell
