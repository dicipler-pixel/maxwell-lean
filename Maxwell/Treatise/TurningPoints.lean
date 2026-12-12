/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic

/-!
# Three successive turning points

Treatise 1873, vol. II, Art. 735, p. 338 (electricandmagne02maxwrich).
Assume a fixed equilibrium a and a common signed step ratio −r for the
departures of three successive readings from a. This is a conditional
algebraic reconstruction, without a claim that particular data obey the model.
-/

namespace Maxwell

/-- Division-free identity, including degenerate triples. -/
theorem art735_turning_identity (a b r : ℝ) :
    (a + b) * (a + b * r^2) - (a - b * r)^2 =
      a * ((a + b) - 2 * (a - b * r) + (a + b * r^2)) := by
  ring

/-- A nonzero initial displacement and nonnegative attenuation give a
nonzero denominator. In this case three readings recover the equilibrium. -/
theorem art735_equilibrium (a b r : ℝ) (hb : b ≠ 0) (hr : 0 ≤ r) :
    ((a + b) * (a + b * r^2) - (a - b * r)^2) /
      ((a + b) - 2 * (a - b * r) + (a + b * r^2)) = a := by
  have hden : (a + b) - 2 * (a - b * r) + (a + b * r^2) ≠ 0 := by
    rw [show (a + b) - 2 * (a - b * r) + (a + b * r^2) =
      b * (1 + r)^2 by ring]
    exact mul_ne_zero hb (pow_ne_zero _ (by positivity))
  exact (div_eq_iff hden).2 (art735_turning_identity a b r)

end Maxwell
