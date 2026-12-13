/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Art. 334 — successive discharges of the hydrostatic illustration

Maxwell, *Treatise on Electricity and Magnetism*, vol. I, Art. 334, 1873, pp. 385–387
(Internet Archive `electricandmagne01maxwrich`), especially the sentence spanning pp. 386–387.
Compare vol. I, Art. 334, 1881, pp. 423–425 (`treatiseonelectr01maxwrich`) and
*An Elementary Treatise on Electricity*, 1881, Art. 135*, pp. 111–113 (`elementarytreati00maxw`).

Here `q` denotes the original charge and `d i` the discharge at release number `i + 1`.
The first half-discharge and successive halvings are hypotheses from the equal-section
piston and stopcock experiment. They apply to that protocol only. We prove the sum
assertion, without inferring a universal law for dielectrics or a time constant.
-/

namespace Maxwell

open Filter Topology

/-- Art. 334 (1873 I, pp. 386–387, `electricandmagne01maxwrich`). The two stated
halvings determine each discharge. -/
theorem art334_discharge (q : ℝ) (d : ℕ → ℝ) (first : d 0 = q / 2)
    (half : ∀ i, d (i + 1) = d i / 2) (i : ℕ) :
    d i = q * (1 / 2 : ℝ) ^ (i + 1) := by
  induction i with
  | zero => rw [first, zero_add, pow_one]; ring
  | succ i ih => rw [half i, ih, pow_succ _ (i + 1)]; ring

/-- Art. 334 (1873 I, pp. 386–387, `electricandmagne01maxwrich`). Finite version
of the series assertion, including the part still to be discharged after n releases. -/
theorem art334_budget (q : ℝ) (d : ℕ → ℝ) (first : d 0 = q / 2)
    (half : ∀ i, d (i + 1) = d i / 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, d i) + q * (1 / 2 : ℝ) ^ n = q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, art334_discharge q d first half n, pow_succ]
    calc
      _ = (∑ i ∈ Finset.range n, d i) + q * (1 / 2 : ℝ) ^ n := by ring
      _ = q := ih

/-- Art. 334 (1873 I, p. 387, `electricandmagne01maxwrich`). The partial sums
of discharges tend to the original charge. -/
theorem art334_total (q : ℝ) (d : ℕ → ℝ) (first : d 0 = q / 2)
    (half : ∀ i, d (i + 1) = d i / 2) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, d i) atTop (𝓝 q) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have eq : (fun n => ∑ i ∈ Finset.range n, d i) =
      (fun n : ℕ => q - q * (1 / 2 : ℝ) ^ n) := by
    funext n
    exact eq_sub_iff_add_eq.mpr (art334_budget q d first half n)
  rw [eq]
  simpa only [mul_zero, sub_zero] using hq.sub (hq.mul h)

end Maxwell
