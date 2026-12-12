/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Maxwell.Basic
/-!
# Decay in two fixed circuits

A Dynamical Theory of the Electromagnetic Field (1865), §§38–41,
W. D. Niven, Scientific Papers I (1890), p. 546, eq. (16),
Internet Archive scientificpapers01maxwuoft. The polynomial uses the signed
exponent n in exp(nt). No existence of a measured signal in both modes is implied.
-/
namespace Maxwell

noncomputable def circuitPoly (L M N R S n : ℝ) :=
  (L*N - M^2)*n^2 + (R*N + L*S)*n + R*S

/-- Discriminant identity for eq. (16). -/
theorem circuit_discriminant (L M N R S : ℝ) :
    (R*N + L*S)^2 - 4*(L*N-M^2)*(R*S) = (R*N-L*S)^2 + 4*R*S*M^2 := by
  ring

/-- Every real characteristic exponent is strictly negative in the passive,
positive-definite case. -/
theorem circuit_negative {L M N R S n : ℝ} (hL : 0 < L) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) (hd : M^2 < L*N) (h : circuitPoly L M N R S n = 0) :
    n < 0 := by
  by_contra! hn
  have h1 := mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg n)
  have h2 := mul_nonneg (add_pos (mul_pos hR hN) (mul_pos hL hS)).le hn
  exact (add_pos_of_nonneg_of_pos (add_nonneg h1 h2) (mul_pos hR hS)).ne' h

/-- With nonzero coupling there really are two distinct negative exponents.
This supplies two time scales, without deciding which a given meter can detect. -/
theorem circuit_two_rates {L M N R S : ℝ} (hL : 0 < L) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) (hd : M^2 < L*N) (hc : M ≠ 0) :
    ∃ x y : ℝ, x < y ∧ y < 0 ∧ circuitPoly L M N R S x = 0 ∧
      circuitPoly L M N R S y = 0 := by
  let a := L*N-M^2
  let b := R*N+L*S
  let d := b^2-4*a*(R*S)
  have ha : 0 < a := sub_pos.mpr hd
  have hd' : 0 < d := by
    unfold d b a
    rw [circuit_discriminant]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
      (mul_pos (mul_pos (by norm_num) hR) hS) (sq_pos_of_ne_zero hc))
  have root (z : ℝ) (hz : z^2 = d) : circuitPoly L M N R S ((-b+z)/(2*a)) = 0 := by
    change a*((-b+z)/(2*a))^2 + b*((-b+z)/(2*a)) + R*S = 0
    unfold d at hz
    field_simp
    nlinarith
  have hy := root (Real.sqrt d) (Real.sq_sqrt hd'.le)
  refine ⟨_, _, ?_, circuit_negative hL hN hR hS hd hy,
    root (-Real.sqrt d) (by rw [neg_sq, Real.sq_sqrt hd'.le]), hy⟩
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*a)).mpr
    (add_lt_add_right (neg_lt_self (Real.sqrt_pos.mpr hd')) _)

end Maxwell
