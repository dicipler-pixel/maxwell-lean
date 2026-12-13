/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic
import Mathlib.Tactic.Ring

/-!
# A distant grounded condenser changes the measured capacity

J. Clerk Maxwell, editorial Note 16 on Art. 185, pp. 404–406 of
*The Electrical Researches of the Honourable Henry Cavendish* (Cambridge, 1879).
Scan https://archive.org/details/electricalresear00caveiala/page/405/mode/1up

These are Maxwell's calculations as editor. The first condenser has coefficients
L, M, N. Put T = L + 2M + N and B = L + M. The second, grounded condenser has
combined capacity S = l + 2m + n. R is their separation. The uniform potential
approximation is intended for separations large compared to both objects.

For final electrode potentials 1 and 0 the isolated first condenser's equivalent
potentials are 1+y and y. Its total charge is B+T*y. Maxwell's distant-body
approximation gives y*R² = (B+T*y)*S after clearing denominators. The charge of
the first electrode is then C = L+B*y. The results are exact algebra within
these hypotheses. They supply no error bound for neglecting spatial variation.
-/

namespace Maxwell

/-- Eliminate the induced shift without dividing by a potentially zero determinant. -/
theorem cavendish16_capacity_identity {R L B T S y C : ℝ}
    (hshift : y * R ^ 2 = (B + T * y) * S) (hcharge : C = L + B * y) :
    (C - L) * (R ^ 2 - T * S) = B ^ 2 * S := by
  rw [hcharge]
  calc
    _ = B * (y * R ^ 2 - T * y * S) := by ring
    _ = B ^ 2 * S := by rw [hshift]; ring

/-- The change is nonnegative for nonnegative combined capacity and positive determinant. -/
theorem cavendish16_capacity_ge {R L B T S y C : ℝ}
    (hshift : y * R ^ 2 = (B + T * y) * S) (hcharge : C = L + B * y)
    (hS : 0 ≤ S) (hsep : T * S < R ^ 2) :
    L ≤ C := by
  have h := cavendish16_capacity_identity hshift hcharge
  have hp : 0 ≤ (C - L) * (R ^ 2 - T * S) := by
    rw [h]
    exact mul_nonneg (sq_nonneg B) hS
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp (sub_pos.mpr hsep))

/-- Within the same model the change is strict when the coupling is nonzero. -/
theorem cavendish16_capacity_gt {R L B T S y C : ℝ}
    (hshift : y * R ^ 2 = (B + T * y) * S) (hcharge : C = L + B * y)
    (hS : 0 < S) (hsep : T * S < R ^ 2) (hB : B ≠ 0) :
    L < C := by
  have h := cavendish16_capacity_identity hshift hcharge
  have hp : 0 < (C - L) * (R ^ 2 - T * S) := by
    rw [h]
    exact mul_pos (sq_pos_of_ne_zero hB) hS
  exact sub_pos.mp (pos_of_mul_pos_left hp (sub_nonneg.mpr hsep.le))

end Maxwell
