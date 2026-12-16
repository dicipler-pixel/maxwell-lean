/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Treatise.NewtonianPotentialC1
import Maxwell.Treatise.GaugeLinearFunctional
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Newtonian potential of a compactly supported source

The two analytic inputs named in `Maxwell.Treatise.NewtonianPotential` are proved here
unconditionally, together with the regularity half of `NewtonianPotentialSolvesPoisson`:

* `truncatedKernelIntegrable : TruncatedKernelIntegrable` — every Euclidean truncation
  `1/eNorm z` on `eNorm z ≤ R` is integrable in `ℝ³`. The Euclidean norm `eNorm` is kept
  in the statement; the proof dominates by `‖·‖` only inside the integrand and uses
  `integrableOn_ball_of_norm_le_rpow` with exponent `−1` (integrable because `1 < 3`).
* `contDiff_two_newtonPotential` — the potential of a smooth compactly supported source
  is `C²`. This is the convolution of the compactly supported source with the locally
  integrable kernel `1/eNorm`.
* `newtonianPotentialIsSolenoidal : NewtonianPotentialIsSolenoidal` — if `div C = 0`
  then `div (fun z i => newtonPotential C i z) = 0`. After a translation the potential is
  a convolution with the source on the right; the derivative falls on the smooth source,
  and the resulting integral is the integral of `div C` against `1/eNorm`.

What is *not* proved here is the Poisson identity
`maxwellNabla2 (newtonPotential C i) x = fourPi * C x i` at the diagonal. The theorem
`newtonianPotentialSolvesPoisson_of_poisson_identity` records that this single identity
now implies `NewtonianPotentialSolvesPoisson` (the regularity conjunct is discharged),
and `art617_existence_of_poisson_identity` feeds it into Art. 617.
-/

namespace Maxwell

open Matrix Filter Topology MeasureTheory
open scoped Convolution

noncomputable section

/-- Unconditional integrability of every Euclidean truncation of the Newtonian kernel. -/
theorem truncatedKernelIntegrable : TruncatedKernelIntegrable := by
  intro R
  let f : Vec3 → ℝ := fun z => (1 / eNorm z) * (if eNorm z ≤ R then 1 else 0)
  have hmeas : AEStronglyMeasurable f volume := by
    apply Measurable.aestronglyMeasurable
    have hset : MeasurableSet {z : Vec3 | eNorm z ≤ R} :=
      measurableSet_le continuous_eNorm.measurable measurable_const
    exact (continuous_eNorm.measurable.const_div 1).mul
      (Measurable.ite hset measurable_const measurable_const)
  have hdecay : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Vec3) (R + 1)),
      ‖f z‖ ≤ (1 : ℝ) * ‖z‖ ^ (-(1 : ℝ)) := by
    filter_upwards with z
    dsimp [f]
    by_cases hz : z = 0
    · subst z
      simp [eNorm, sq, dotProduct, Real.rpow_neg_one]
    · calc
        ‖(1 / eNorm z) * (if eNorm z ≤ R then 1 else 0)‖ ≤ 1 / eNorm z := by
          have hbase : ‖1 / eNorm z‖ = 1 / eNorm z := by
            rw [Real.norm_eq_abs, abs_of_nonneg]
            exact div_nonneg zero_le_one (eNorm_nonneg z)
          rw [norm_mul, hbase]
          split_ifs
          · simp
          · simp only [norm_zero, mul_zero]
            exact div_nonneg zero_le_one (eNorm_nonneg z)
        _ ≤ 1 / ‖z‖ := one_div_le_one_div_of_le (norm_pos_iff.mpr hz) (norm_le_eNorm z)
        _ = (1 : ℝ) * ‖z‖ ^ (-(1 : ℝ)) := by simp [Real.rpow_neg_one, one_div]
  have hloc : IntegrableOn f (Metric.ball (0 : Vec3) (R + 1)) volume := by
    exact integrableOn_ball_of_norm_le_rpow (μ := volume) (f := f)
      (C := 1) (α := 1) (r := R + 1) (by simp) (by simp) hdecay hmeas
  apply hloc.integrable_of_forall_notMem_eq_zero
  intro z hz
  simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz
  have hnot : ¬ eNorm z ≤ R := by
    intro hle
    have hnorm := norm_le_eNorm z
    linarith
  simp [f, hnot]

/-- Local integrability of the Newtonian kernel follows from its stated truncations. -/
theorem locallyIntegrable_inv_eNorm (h : TruncatedKernelIntegrable) :
    LocallyIntegrable (fun z : Vec3 => 1 / eNorm z) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := bddAbove_def.mp (hK.bddAbove_image continuous_eNorm.continuousOn)
  have hKR : K ⊆ {z : Vec3 | eNorm z ≤ R} := by
    intro z hz
    exact hR (eNorm z) ⟨z, hz, rfl⟩
  have hS : MeasurableSet {z : Vec3 | eNorm z ≤ R} :=
    (isClosed_le continuous_eNorm continuous_const).measurableSet
  have hi : IntegrableOn (fun z : Vec3 => 1 / eNorm z) {z : Vec3 | eNorm z ≤ R} := by
    rw [← integrable_indicator_iff hS]
    convert h R using 1
    funext z
    by_cases hz : eNorm z ≤ R <;> simp [Set.indicator, hz]
  exact hi.mono_set hKR

/-- The regularity half of target 3: a smooth compactly supported source has a `C²`
Newtonian potential. The Poisson identity itself is not asserted here. -/
theorem contDiff_two_newtonPotential {C : Vec3 → Vec3} (i : Fin 3)
    (hC : ContDiff ℝ ⊤ C) (hsC : HasCompactSupport C) :
    ContDiff ℝ 2 (newtonPotential C i) := by
  let g : Vec3 → ℝ := fun y => C y i
  let k : Vec3 → ℝ := fun z => 1 / eNorm z
  have hg : ContDiff ℝ 2 g := (contDiff_pi.mp hC i).of_le (by norm_num)
  have hsg : HasCompactSupport g := by
    simpa only [g, Function.comp_def] using
      hsC.comp_left (g := fun v : Vec3 => v i) rfl
  have hk : LocallyIntegrable k := locallyIntegrable_inv_eNorm truncatedKernelIntegrable
  have hconv := hsg.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) hg (n := 2) hk
  have heq : newtonPotential C i = g ⋆[ContinuousLinearMap.mul ℝ ℝ] k := by
    funext x
    rfl
  rw [heq]
  exact hconv

/-- A continuous compactly supported source is integrable against the translated kernel. -/
theorem integrable_source_mul_inv_eNorm
    (hk : LocallyIntegrable (fun z : Vec3 => 1 / eNorm z))
    {f : Vec3 → ℝ} (hf : Continuous f) (hsf : HasCompactSupport f) (x : Vec3) :
    Integrable (fun z : Vec3 => f (x + z) * (1 / eNorm z)) := by
  have hsf' : HasCompactSupport (fun z : Vec3 => f (x + z)) := by
    simpa [Function.comp_def] using hsf.comp_homeomorph (Homeomorph.addLeft x)
  have hcont : Continuous (fun z : Vec3 => f (x + z)) := hf.comp (continuous_const.add continuous_id)
  simpa only [smul_eq_mul] using hk.integrable_smul_left_of_hasCompactSupport hcont hsf'

/-- The translated formula for the Newtonian potential is an ordinary convolution. -/
theorem newtonPotential_eq_convolution (C : Vec3 → Vec3) (i : Fin 3) (x : Vec3) :
    newtonPotential C i x =
      ((fun z : Vec3 => 1 / eNorm z) ⋆ fun y : Vec3 => C y i) x := by
  rw [newtonPotential_eq_integral_add, convolution_lsmul]
  calc
    (∫ z : Vec3, C (x + z) i * (1 / eNorm z)) =
        ∫ z : Vec3, C (x + -z) i * (1 / eNorm (-z)) :=
      (integral_neg_eq_self (fun z : Vec3 => C (x + z) i * (1 / eNorm z)) volume).symm
    _ = ∫ z : Vec3, (1 / eNorm z) • C (x - z) i := by
      apply integral_congr_ae
      filter_upwards with z
      simp [eNorm_neg, sub_eq_add_neg, mul_comm]

/-- First partial derivatives of a Newtonian potential, with the derivative on the source. -/
theorem pd_newtonPotential_of_locallyIntegrable
    (hk : LocallyIntegrable (fun z : Vec3 => 1 / eNorm z))
    {C : Vec3 → Vec3} (hC : ContDiff ℝ ⊤ C) (hsC : HasCompactSupport C)
    (i j : Fin 3) (x : Vec3) :
    pd j (newtonPotential C i) x =
      ∫ z : Vec3, pd j (fun y => C y i) (x + z) * (1 / eNorm z) := by
  let f : Vec3 → ℝ := fun y => C y i
  have hf : ContDiff ℝ 1 f := (contDiff_pi.1 hC i).of_le (by simp)
  have hsf : HasCompactSupport f := hasCompactSupport_apply hsC i
  have heq : newtonPotential C i = (fun z : Vec3 => 1 / eNorm z) ⋆ f := by
    funext y
    exact newtonPotential_eq_convolution C i y
  have hd := hsf.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hf x
  rw [← heq] at hd
  unfold pd
  rw [hd.fderiv]
  rw [convolution_def]
  have hderiv_compact : HasCompactSupport (fderiv ℝ f) := hsf.fderiv ℝ
  have hint : Integrable (fun z : Vec3 =>
      (ContinuousLinearMap.precompR Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
        (1 / eNorm z) (fderiv ℝ f (x - z))) := by
    exact hderiv_compact.convolutionExists_right _ hk (hf.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hint]
  calc
    (∫ z : Vec3,
        (ContinuousLinearMap.precompR Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
          (1 / eNorm z) (fderiv ℝ f (x - z)) (axis j)) =
        ∫ z : Vec3, (1 / eNorm (-z)) • (fderiv ℝ f (x - -z) (axis j)) := by
      rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with z
      simp [eNorm_neg, ContinuousLinearMap.precompR_apply]
    _ = ∫ z : Vec3, pd j f (x + z) * (1 / eNorm z) := by
      apply integral_congr_ae
      filter_upwards with z
      simp [pd, eNorm_neg, mul_comm]

/-- Target 2 follows from local integrability of the Euclidean Newtonian kernel. -/
theorem newtonianPotentialIsSolenoidal_of_locallyIntegrable
    (hk : LocallyIntegrable (fun z : Vec3 => 1 / eNorm z)) :
    NewtonianPotentialIsSolenoidal := by
  intro C hC hsC hdiv x
  have hint : ∀ i : Fin 3, Integrable (fun z : Vec3 =>
      pd i (fun y => C y i) (x + z) * (1 / eNorm z)) := by
    intro i
    exact integrable_source_mul_inv_eNorm hk
      (contDiff_pd (contDiff_pi.1 hC i) i).continuous
      (hasCompactSupport_pd (hasCompactSupport_apply hsC i) i) x
  unfold div
  simp_rw [pd_newtonPotential_of_locallyIntegrable hk hC hsC]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
  have hzero : (fun z : Vec3 => ∑ i : Fin 3,
      pd i (fun y => C y i) (x + z) * (1 / eNorm z)) = 0 := by
    funext z
    change (∑ i : Fin 3, pd i (fun y => C y i) (x + z) * (1 / eNorm z)) = 0
    rw [← Finset.sum_mul]
    have hz := hdiv (x + z)
    unfold div at hz
    rw [hz, zero_mul]
  rw [hzero]
  exact integral_zero _ _

/-- Target 2 follows from the repository's stated truncated-kernel input. -/
theorem newtonianPotentialIsSolenoidal_of_truncatedKernelIntegrable
    (h : TruncatedKernelIntegrable) : NewtonianPotentialIsSolenoidal :=
  newtonianPotentialIsSolenoidal_of_locallyIntegrable (locallyIntegrable_inv_eNorm h)

/-- **Target 2, unconditionally.** The potential of a smooth compactly supported solenoidal
source is solenoidal. -/
theorem newtonianPotentialIsSolenoidal : NewtonianPotentialIsSolenoidal :=
  newtonianPotentialIsSolenoidal_of_truncatedKernelIntegrable truncatedKernelIntegrable

/-- **The Poisson identity alone yields `NewtonianPotentialSolvesPoisson`.** The `C²` conjunct
is `contDiff_two_newtonPotential`; only the diagonal identity remains as a hypothesis. -/
theorem newtonianPotentialSolvesPoisson_of_poisson_identity
    (h : ∀ (C : Vec3 → Vec3) (i : Fin 3), ContDiff ℝ ⊤ C → HasCompactSupport C →
      ∀ x : Vec3, maxwellNabla2 (newtonPotential C i) x = fourPi * C x i) :
    NewtonianPotentialSolvesPoisson :=
  fun C i hC hsC => ⟨contDiff_two_newtonPotential i hC hsC, h C i hC hsC⟩

/-- **Art. 617 existence reduced to the single diagonal identity.** The solenoidal conjunct is
`newtonianPotentialIsSolenoidal`; `art617_existence_of_poisson` then constructs Maxwell's
potential. -/
theorem art617_existence_of_poisson_identity
    (h : ∀ (C : Vec3 → Vec3) (i : Fin 3), ContDiff ℝ ⊤ C → HasCompactSupport C →
      ∀ x : Vec3, maxwellNabla2 (newtonPotential C i) x = fourPi * C x i) :
    ∀ (μ : ℝ) (C : Vec3 → Vec3), ContDiff ℝ ⊤ C → HasCompactSupport C → (∀ x, div C x = 0) →
      ∃ A : Vec3 → Vec3, ContDiff ℝ 2 A ∧ (∀ x, div A x = 0) ∧
        (∀ i x, maxwellNabla2 (fun y => A y i) x = fourPi * μ * C x i) ∧
        Tendsto A (cocompact Vec3) (𝓝 0) :=
  art617_existence_of_poisson (newtonianPotentialSolvesPoisson_of_poisson_identity h)
    newtonianPotentialIsSolenoidal

end
end Maxwell
