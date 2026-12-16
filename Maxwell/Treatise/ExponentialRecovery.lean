/-
Copyright (c) 2026 Jeromie Beasley. Released under the MIT license (see LICENSE).
-/
import Mathlib
import Maxwell.Treatise.Absorption

/-!
# Exponential-sum zero bounds and Maxwell's Art. 329 recovery maximum

T1: a nonzero sum of n+1 distinct real exponentials has at most n real zeros.
T2: a finite exponential sum with one coefficient sign change has at most one
real zero. T3: the recovery voltage has exactly one positive critical point,
which is a strict global maximum on the positive half-line.
-/


open Set Function
open scoped BigOperators

namespace ExponentialSums

/-- Rolle's theorem in cardinality form: between consecutive points of a finite
zero set one can choose distinct zeros of the derivative. -/
theorem exists_deriv_zero_finset {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (s : Finset ℝ) (hs : ∀ x ∈ s, f x = 0) :
    ∃ u : Finset ℝ, u.card = s.card - 1 ∧ ∀ x ∈ u, deriv f x = 0 := by
  classical
  let a : Fin s.card ↪o ℝ := s.orderEmbOfFin rfl
  let left : Fin (s.card - 1) → Fin s.card := fun i =>
    ⟨i, by omega⟩
  let right : Fin (s.card - 1) → Fin s.card := fun i =>
    ⟨i + 1, by omega⟩
  have hlr (i : Fin (s.card - 1)) : left i < right i := by
    simp [left, right]
  have hroll (i : Fin (s.card - 1)) :
      ∃ x ∈ Ioo (a (left i)) (a (right i)), deriv f x = 0 := by
    apply exists_deriv_eq_zero (a.strictMono (hlr i)) hf.continuous.continuousOn
    rw [hs _ (s.orderEmbOfFin_mem rfl _), hs _ (s.orderEmbOfFin_mem rfl _)]
  choose r hr hder using hroll
  have hrmono : StrictMono r := by
    intro i j hij
    have hle : right i ≤ left j := by
      simp [left, right]
      omega
    calc
      r i < a (right i) := (hr i).2
      _ ≤ a (left j) := a.monotone hle
      _ < r j := (hr j).1
  refine ⟨Finset.image r Finset.univ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hrmono.injective, Finset.card_univ,
      Fintype.card_fin]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hder i

/-- Derivative of a finite real exponential sum. -/
lemma hasDerivAt_expSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun x => ∑ i, c i * Real.exp (-(a i) * x))
      (∑ i, -(c i * a i) * Real.exp (-(a i) * t)) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun x : ℝ => -(a i) * x) (-(a i)) t := by
    simpa [mul_comm] using (hasDerivAt_id t).mul_const (-(a i))
  have H := ((Real.hasDerivAt_exp (-(a i) * t)).comp t hlin).const_mul (c i)
  simp only [Function.comp_apply] at H
  convert H using 1 <;> ring

/-- A nonzero sum of `n + 1` distinct real exponentials has at most `n`
distinct real zeros. -/
theorem card_zeros_expSum_succ : ∀ (n : ℕ) (a c : Fin (n + 1) → ℝ),
    Injective a → (∀ i, c i ≠ 0) → ∀ s : Finset ℝ,
    (∀ t ∈ s, ∑ i, c i * Real.exp (-(a i) * t) = 0) → s.card ≤ n := by
  intro n
  induction n with
  | zero =>
      intro a c _ hc s hs
      have hempty : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have h : c 0 * Real.exp (-(a 0) * t) = 0 := by
          simpa using hs t ht
        exact mul_ne_zero (hc 0) (Real.exp_ne_zero _) h
      simp [hempty]
  | succ n ih =>
      intro a c ha hc s hs
      let shifted : Fin (n + 1 + 1) → ℝ := fun i => a i - a 0
      let g : ℝ → ℝ := fun t => ∑ i, c i * Real.exp (-(shifted i) * t)
      have hg (t : ℝ) :
          g t = Real.exp (a 0 * t) * ∑ i, c i * Real.exp (-(a i) * t) := by
        simp only [g, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        calc
          c i * Real.exp (-(shifted i) * t) =
              c i * Real.exp (a 0 * t + -(a i) * t) := by
                congr 2
                dsimp [shifted]
                ring
          _ = c i * (Real.exp (a 0 * t) * Real.exp (-(a i) * t)) := by
                rw [Real.exp_add]
          _ = Real.exp (a 0 * t) * (c i * Real.exp (-(a i) * t)) := by ring
      have hgzero : ∀ t ∈ s, g t = 0 := by
        intro t ht
        rw [hg t, hs t ht, mul_zero]
      have hgdiff : Differentiable ℝ g := by
        intro t
        exact (hasDerivAt_expSum shifted c t).differentiableAt
      obtain ⟨u, hucard, huder⟩ := exists_deriv_zero_finset hgdiff s hgzero
      let newA : Fin (n + 1) → ℝ := fun i => shifted i.succ
      let newC : Fin (n + 1) → ℝ := fun i => -(c i.succ * shifted i.succ)
      have hnewA : Injective newA := by
        intro i j hij
        apply Fin.succ_injective
        apply ha
        dsimp [newA, shifted] at hij
        linarith
      have hnewC : ∀ i, newC i ≠ 0 := by
        intro i
        exact neg_ne_zero.mpr (mul_ne_zero (hc _)
          (sub_ne_zero.mpr (ha.ne (Fin.succ_ne_zero i))))
      have huzero : ∀ t ∈ u,
          ∑ i, newC i * Real.exp (-(newA i) * t) = 0 := by
        intro t ht
        have hz : (∑ i, -(c i * shifted i) * Real.exp (-(shifted i) * t)) = 0 := by
          rw [← (hasDerivAt_expSum shifted c t).deriv]
          exact huder t ht
        rw [Fin.sum_univ_succ] at hz
        simpa [newA, newC, shifted] using hz
      have hbound := ih newA newC hnewA hnewC u huzero
      omega

/-- Requested `n - 1` form. Positivity of `n` is necessary: the empty sum is
identically zero. -/
theorem card_le_pred_of_expSum_eq_zero {n : ℕ} (hn : 0 < n)
    (a c : Fin n → ℝ) (ha : Injective a) (hc : ∀ i, c i ≠ 0)
    (s : Finset ℝ)
    (hs : ∀ t ∈ s, ∑ i, c i * Real.exp (-(a i) * t) = 0) :
    s.card ≤ n - 1 := by
  cases n with
  | zero => omega
  | succ n => exact card_zeros_expSum_succ n a c ha hc s hs


end ExponentialSums


/-!
# Art. 329: uniqueness via one sign change, existence via the mean value theorem
-/


/-!
# Exponential sums whose coefficients have one sign change

The proofs below use a division-free form of strict monotonicity of the ratio
of the positive and negative parts.  This avoids both differentiation and any
need to sort the index type.
-/

namespace Maxwell

open Finset

/-- A finite real exponential sum. -/
noncomputable def expSum {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, c i * Real.exp (-(r i) * t)

/-- Its positive part. -/
noncomputable def expPos {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s.filter (fun i ↦ 0 < c i), c i * Real.exp (-(r i) * t)

/-- The magnitude of its negative part. -/
noncomputable def expNeg {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s.filter (fun i ↦ c i < 0), (-c i) * Real.exp (-(r i) * t)

lemma expSum_eq_pos_sub_neg {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (t : ℝ) :
    expSum s c r t = expPos s c r t - expNeg s c r t := by
  simp only [expSum, expPos, expNeg, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_trichotomy (c i) 0 with hneg | hzero | hpos
  · simp [hneg, hneg.not_gt]
  · simp [hzero]
  · simp [hpos, not_lt_of_ge hpos.le]

lemma expPos_pos {ι : Type*} {s : Finset ι} {c r : ι → ℝ} {t : ℝ}
    (h : ∃ i ∈ s, 0 < c i) : 0 < expPos s c r t := by
  obtain ⟨i, hi, hci⟩ := h
  apply Finset.sum_pos
  · intro j hj
    exact mul_pos (Finset.mem_filter.mp hj).2 (Real.exp_pos _)
  · exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩

lemma expNeg_pos {ι : Type*} {s : Finset ι} {c r : ι → ℝ} {t : ℝ}
    (h : ∃ i ∈ s, c i < 0) : 0 < expNeg s c r t := by
  obtain ⟨i, hi, hci⟩ := h
  apply Finset.sum_pos
  · intro j hj
    exact mul_pos (neg_pos.mpr (Finset.mem_filter.mp hj).2) (Real.exp_pos _)
  · exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩

/-- Division-free strict decrease of the ratio of two exponential sums.
Every rate in `r` is larger than every rate in `μ`. -/
lemma weighted_exp_cross_lt {ι : Type*} {A B : Finset ι}
    {a b r μ : ι → ℝ} {x y : ℝ} (hxy : x < y)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ j ∈ B, 0 < b j)
    (hrate : ∀ i ∈ A, ∀ j ∈ B, μ j < r i)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∑ i ∈ A, a i * Real.exp (-(r i) * y)) *
        (∑ j ∈ B, b j * Real.exp (-(μ j) * x)) <
      (∑ i ∈ A, a i * Real.exp (-(r i) * x)) *
        (∑ j ∈ B, b j * Real.exp (-(μ j) * y)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  apply Finset.sum_lt_sum_of_nonempty hA
  intro i hi
  apply Finset.sum_lt_sum_of_nonempty hB
  intro j hj
  have hp : 0 < a i * b j := mul_pos (ha i hi) (hb j hj)
  have he : -(r i) * y + -(μ j) * x < -(r i) * x + -(μ j) * y := by
    have hmul : 0 < (r i - μ j) * (y - x) :=
      mul_pos (sub_pos.mpr (hrate i hi j hj)) (sub_pos.mpr hxy)
    nlinarith
  calc
    (a i * Real.exp (-(r i) * y)) * (b j * Real.exp (-(μ j) * x)) =
        (a i * b j) * Real.exp (-(r i) * y + -(μ j) * x) := by
          rw [Real.exp_add]
          ring
    _ < (a i * b j) * Real.exp (-(r i) * x + -(μ j) * y) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) hp
    _ = (a i * Real.exp (-(r i) * x)) * (b j * Real.exp (-(μ j) * y)) := by
          rw [Real.exp_add]
          ring

/-- Before a zero, an exponential sum with positive fast modes and negative
slow modes is strictly positive. -/
lemma expSum_pos_of_lt_of_eq_zero {ι : Type*} {s : Finset ι} {c r : ι → ℝ}
    {x y : ℝ} (hxy : x < y)
    (hpos : ∃ i ∈ s, 0 < c i) (hneg : ∃ j ∈ s, c j < 0)
    (hrate : ∀ i ∈ s, ∀ j ∈ s, 0 < c i → c j < 0 → r j < r i)
    (hy : expSum s c r y = 0) : 0 < expSum s c r x := by
  have hcross := weighted_exp_cross_lt hxy
    (A := s.filter (fun i ↦ 0 < c i)) (B := s.filter (fun j ↦ c j < 0))
    (a := c) (b := -c) (r := r) (μ := r)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun j hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2)
    (fun i hi j hj ↦ hrate i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2)
    (by obtain ⟨i, hi, hci⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩)
    (by obtain ⟨j, hj, hcj⟩ := hneg; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩)
  have hy' : expPos s c r y = expNeg s c r y := by
    rw [expSum_eq_pos_sub_neg] at hy
    exact sub_eq_zero.mp hy
  change expPos s c r y * expNeg s c r x < expPos s c r x * expNeg s c r y at hcross
  rw [hy'] at hcross
  have hn : 0 < expNeg s c r y := expNeg_pos hneg
  have hlt : expNeg s c r x < expPos s c r x := by
    apply lt_of_mul_lt_mul_right (a := expNeg s c r y) ?_ hn.le
    calc
      expNeg s c r x * expNeg s c r y = expNeg s c r y * expNeg s c r x := mul_comm _ _
      _ < expPos s c r x * expNeg s c r y := hcross
  rw [expSum_eq_pos_sub_neg]
  exact sub_pos.mpr hlt

/-- After a zero, an exponential sum with positive fast modes and negative
slow modes is strictly negative. -/
lemma expSum_neg_of_eq_zero_of_lt {ι : Type*} {s : Finset ι} {c r : ι → ℝ}
    {x y : ℝ} (hxy : x < y)
    (hpos : ∃ i ∈ s, 0 < c i) (hneg : ∃ j ∈ s, c j < 0)
    (hrate : ∀ i ∈ s, ∀ j ∈ s, 0 < c i → c j < 0 → r j < r i)
    (hx : expSum s c r x = 0) : expSum s c r y < 0 := by
  have hcross := weighted_exp_cross_lt hxy
    (A := s.filter (fun i ↦ 0 < c i)) (B := s.filter (fun j ↦ c j < 0))
    (a := c) (b := -c) (r := r) (μ := r)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun j hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2)
    (fun i hi j hj ↦ hrate i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2)
    (by obtain ⟨i, hi, hci⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩)
    (by obtain ⟨j, hj, hcj⟩ := hneg; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩)
  have hx' : expPos s c r x = expNeg s c r x := by
    rw [expSum_eq_pos_sub_neg] at hx
    exact sub_eq_zero.mp hx
  change expPos s c r y * expNeg s c r x < expPos s c r x * expNeg s c r y at hcross
  rw [hx'] at hcross
  have hn : 0 < expNeg s c r x := expNeg_pos hneg
  have hlt : expPos s c r y < expNeg s c r y := by
    apply lt_of_mul_lt_mul_right (a := expNeg s c r x) ?_ hn.le
    calc
      expPos s c r y * expNeg s c r x < expNeg s c r x * expNeg s c r y := hcross
      _ = expNeg s c r y * expNeg s c r x := mul_comm _ _
  rw [expSum_eq_pos_sub_neg]
  exact sub_neg.mpr hlt

/-- At most one real zero.  The coefficients need not be nonzero away from
the two displayed sign classes; zero coefficients are harmless. -/
theorem expSum_zero_subsingleton {ι : Type*} {s : Finset ι} {c r : ι → ℝ}
    (hpos : ∃ i ∈ s, 0 < c i) (hneg : ∃ j ∈ s, c j < 0)
    (hrate : ∀ i ∈ s, ∀ j ∈ s, 0 < c i → c j < 0 → r j < r i) :
    Set.Subsingleton {t : ℝ | expSum s c r t = 0} := by
  intro x hx y hy
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact (ne_of_gt (expSum_pos_of_lt_of_eq_zero hlt hpos hneg hrate hy)) hx
  · exact (ne_of_gt (expSum_pos_of_lt_of_eq_zero hgt hpos hneg hrate hx)) hy

/-- The same uniqueness conclusion with positive slow modes and negative fast
modes.  This is the orientation obtained by ordering increasing rates with
positive coefficients before negative ones. -/
theorem expSum_zero_subsingleton_of_pos_slow {ι : Type*} {s : Finset ι} {c r : ι → ℝ}
    (hpos : ∃ i ∈ s, 0 < c i) (hneg : ∃ j ∈ s, c j < 0)
    (hrate : ∀ i ∈ s, ∀ j ∈ s, 0 < c i → c j < 0 → r i < r j) :
    Set.Subsingleton {t : ℝ | expSum s c r t = 0} := by
  have hfast := expSum_zero_subsingleton (s := s) (c := c) (r := fun i ↦ -r i)
    hpos hneg (fun i hi j hj hci hcj ↦ neg_lt_neg (hrate i hi j hj hci hcj))
  have heval (t : ℝ) : expSum s c (fun i ↦ -r i) (-t) = expSum s c r t := by
    unfold expSum
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    ring
  intro x hx y hy
  have hx' : expSum s c (fun i ↦ -r i) (-x) = 0 := by rw [heval]; exact hx
  have hy' : expSum s c (fun i ↦ -r i) (-y) = 0 := by rw [heval]; exact hy
  exact neg_inj.mp (hfast hx' hy')

/-- **T2, ordered finite form.**  If rates increase with their indices and
positive coefficients precede negative coefficients at a cut, with both
classes nonempty, then the exponential sum has at most one zero on `ℝ`. -/
theorem expSum_fin_zero_subsingleton {n : ℕ} {c r : Fin n → ℝ} (p : Fin n)
    (hr : StrictMono r)
    (hcpos : ∀ i, i < p → 0 < c i) (hcneg : ∀ i, p ≤ i → c i < 0)
    (hpos : ∃ i, i < p) (hneg : ∃ i, p ≤ i) :
    Set.Subsingleton {t : ℝ | expSum Finset.univ c r t = 0} := by
  apply expSum_zero_subsingleton_of_pos_slow
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_univ i, hcpos i hi⟩
  · obtain ⟨j, hj⟩ := hneg
    exact ⟨j, Finset.mem_univ j, hcneg j hj⟩
  · intro i hi j hj hci hcj
    have hip : i < p := by
      by_contra! h
      exact (not_lt_of_ge (hcneg i h).le) hci
    have hpj : p ≤ j := by
      by_contra! h
      exact (not_lt_of_ge (hcpos j h).le) hcj
    exact hr (lt_of_lt_of_le hip hpj)

end Maxwell


/-!
# Package a unique zero into a unique critical point

The analytic inputs (continuity, two opposite signs, and at most one positive
zero) are kept separate. No exponential-sum estimate is hidden in this file.
-/

namespace Maxwell

open Set

/-- A continuous function with one positive-to-negative sign change and at most
one positive zero has exactly one zero, positive on its left and negative on
its right. The point `a` is a positive sample and `b` a negative sample. -/
theorem exists_unique_zero_with_signs_of_continuousOn
    {D : ℝ → ℝ} (hcont : ContinuousOn D (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hDa : 0 < D a) (hDb : D b < 0)
    (hunique : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      D x = 0 → D y = 0 → x = y) :
    ∃ z ∈ Ioo a b, D z = 0 ∧
      (∀ t ∈ Ioi (0 : ℝ), t < z → 0 < D t) ∧
      (∀ t ∈ Ioi (0 : ℝ), z < t → D t < 0) ∧
      (∀ y ∈ Ioi (0 : ℝ), D y = 0 → y = z) := by
  have hb : 0 < b := ha.trans hab
  have hcontinuous {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ContinuousOn D (Icc x y) := by
    apply hcont.mono
    intro u hu
    exact hx.trans_le hu.1
  have zero_of_pos_neg {x y : ℝ} (hx : 0 < x) (hxy : x < y)
      (hxD : 0 < D x) (hyD : D y < 0) :
      ∃ u ∈ Ioo x y, D u = 0 := by
    exact intermediate_value_Ioo' hxy.le (hcontinuous hx hxy) ⟨hyD, hxD⟩
  have zero_of_neg_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y)
      (hxD : D x < 0) (hyD : 0 < D y) :
      ∃ u ∈ Ioo x y, D u = 0 := by
    exact intermediate_value_Ioo hxy.le (hcontinuous hx hxy) ⟨hxD, hyD⟩
  obtain ⟨z, hzIoo, hzD⟩ := zero_of_pos_neg ha hab hDa hDb
  have hz : 0 < z := ha.trans hzIoo.1
  refine ⟨z, hzIoo, hzD, ?_, ?_, ?_⟩
  · intro t ht htz
    have htD : D t ≠ 0 := by
      intro htD
      exact htz.ne (hunique t ht z hz htD hzD)
    rcases lt_or_gt_of_ne htD with htneg | htpos
    · exfalso
      rcases lt_or_ge t a with hta | hat
      · obtain ⟨u, hu, huD⟩ := zero_of_neg_pos ht hta htneg hDa
        have huz : u = z := hunique u (show 0 < u from ht.trans hu.1) z hz huD hzD
        have : u < z := hu.2.trans hzIoo.1
        linarith
      · have hat' : a < t := by
          rcases eq_or_lt_of_le hat with rfl | hat'
          · linarith
          · exact hat'
        obtain ⟨u, hu, huD⟩ := zero_of_pos_neg ha hat' hDa htneg
        have huz : u = z := hunique u (ha.trans hu.1) z hz huD hzD
        have : u < z := hu.2.trans htz
        linarith
    · exact htpos
  · intro t ht hzt
    have htD : D t ≠ 0 := by
      intro htD
      exact hzt.ne' (hunique t ht z hz htD hzD)
    rcases lt_or_gt_of_ne htD with htneg | htpos
    · exact htneg
    · exfalso
      rcases lt_or_ge t b with htb | hbt
      · obtain ⟨u, hu, huD⟩ := zero_of_pos_neg (hz.trans hzt) htb htpos hDb
        have huz : u = z := hunique u (hz.trans hzt |>.trans hu.1) z hz huD hzD
        have : z < u := hzt.trans hu.1
        linarith
      · have hbt' : b < t := by
          rcases eq_or_lt_of_le hbt with rfl | hbt'
          · linarith
          · exact hbt'
        obtain ⟨u, hu, huD⟩ := zero_of_neg_pos hb hbt' hDb htpos
        have huz : u = z := hunique u (hb.trans hu.1) z hz huD hzD
        have : z < u := hzIoo.2.trans hu.1
        linarith
  · intro y hy hyD
    exact hunique y hy z hz hyD hzD

/-- Critical-point form of `exists_unique_zero_with_signs_of_continuousOn`.
`D` is the supplied derivative on the positive half-line. The last conjunct is
uniqueness; the penultimate conjunct rules out every other stationary point. -/
theorem exists_unique_hasDerivAt_zero_with_signs
    {V D : ℝ → ℝ} (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt V (D t) t)
    (hcont : ContinuousOn D (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hDa : 0 < D a) (hDb : D b < 0)
    (hunique : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      D x = 0 → D y = 0 → x = y) :
    ∃ z ∈ Ioi (0 : ℝ), HasDerivAt V 0 z ∧
      (∀ t ∈ Ioi (0 : ℝ), t < z → 0 < deriv V t) ∧
      (∀ t : ℝ, z < t → deriv V t < 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), t ≠ z → deriv V t ≠ 0) ∧
      (∀ y ∈ Ioi (0 : ℝ), HasDerivAt V 0 y → y = z) := by
  obtain ⟨z, hzab, hzD, hleft, hright, hzunique⟩ :=
    exists_unique_zero_with_signs_of_continuousOn hcont ha hab hDa hDb hunique
  have hz : 0 < z := ha.trans hzab.1
  refine ⟨z, hz, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hzD] using hderiv z hz
  · intro t ht htz
    rw [(hderiv t ht).deriv]
    exact hleft t ht htz
  · intro t hzt
    have ht : 0 < t := hz.trans hzt
    rw [(hderiv t ht).deriv]
    exact hright t ht hzt
  · intro t ht htz
    rw [(hderiv t ht).deriv]
    rcases lt_or_gt_of_ne htz with hlt | hgt
    · exact (hleft t ht hlt).ne'
    · exact (hright t ht hgt).ne
  · intro y hy hyzero
    apply hzunique y hy
    calc
      D y = deriv V y := (hderiv y hy).deriv.symm
      _ = 0 := hyzero.deriv

/-- Strict monotonicity is one convenient way to supply the zero-uniqueness
hypothesis of the preceding theorems. -/
theorem zero_unique_of_strictMonoOn {D : ℝ → ℝ}
    (hmono : StrictMonoOn D (Ioi (0 : ℝ))) :
    ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), D x = 0 → D y = 0 → x = y := by
  intro x hx y hy hxD hyD
  exact hmono.injOn hx hy (hxD.trans hyD.symm)

end Maxwell

namespace Maxwell

open Finset Set Filter
open scoped Topology BigOperators

variable {ι : Type*}

/-- Maxwell's normalized recovery voltage, with the sign of rates built in. -/
noncomputable def art329V (s : Finset ι) (w τ : ι → ℝ) (m : ℝ) : ℝ → ℝ :=
  fun t => ∑ i ∈ s, w i * (τ i - m) * Real.exp (-(t / τ i))

/-- The derivative, written as an exponential sum with one sign change. -/
noncomputable def art329D (s : Finset ι) (w τ : ι → ℝ) (m : ℝ) : ℝ → ℝ :=
  fun t => ∑ i ∈ s, (-(w i * (τ i - m) / τ i)) * Real.exp (-(t / τ i))

lemma hasDerivAt_art329V (s : Finset ι) (w τ : ι → ℝ) (m : ℝ) (t : ℝ) :
    HasDerivAt (art329V s w τ m) (art329D s w τ m t) t := by
  unfold art329V art329D
  apply HasDerivAt.fun_sum
  intro i hi
  have hlin : HasDerivAt (fun x : ℝ => -(x / τ i)) (-(1 / τ i)) t :=
    (hasDerivAt_id t).div_const (τ i) |>.neg
  have H := ((Real.hasDerivAt_exp (-(t / τ i))).comp t hlin).const_mul
    (w i * (τ i - m))
  simp only [Function.comp_apply] at H
  convert H using 1 <;> ring

lemma continuous_art329V (s : Finset ι) (w τ : ι → ℝ) (m : ℝ) :
    Continuous (art329V s w τ m) := by
  have h : Differentiable ℝ (art329V s w τ m) := fun t =>
    (hasDerivAt_art329V s w τ m t).differentiableAt
  exact h.continuous

lemma art329V_zero (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m) :
    art329V s w τ m 0 = 0 := by
  simpa [art329V] using art329_zero s w τ m hw hm

lemma art329V_pos (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hwpos : ∀ i ∈ s, 0 < w i) (hτ : ∀ i ∈ s, 0 < τ i)
    (hmpos : 0 < m) (hne : ∃ i ∈ s, τ i ≠ m) {t : ℝ} (ht : 0 < t) :
    0 < art329V s w τ m t := by
  unfold art329V
  apply art329_recovery s w τ m hw hm hwpos hτ hmpos hne ht

lemma tendsto_art329V (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hτ : ∀ i ∈ s, 0 < τ i) :
    Tendsto (art329V s w τ m) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (a := fun _ : ι => (0 : ℝ)) s
    (f := fun i (t : ℝ) => w i * (τ i - m) * Real.exp (-(t / τ i)))
    (by
      intro i hi
      have hlin : Tendsto (fun t : ℝ => t / τ i) atTop atTop := by
        simpa using tendsto_id.atTop_div_const (hτ i hi)
      have hneg : Tendsto (fun t : ℝ => -(t / τ i)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hlin
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(t / τ i))) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp hneg
      simpa using hexp.const_mul (w i * (τ i - m)))
  change Tendsto (fun t : ℝ => ∑ i ∈ s,
    w i * (τ i - m) * Real.exp (-(t / τ i))) atTop (𝓝 0)
  simpa using h

/-- A positive weighted mean admitting a value off its mean has values on both
sides of the mean. -/
lemma exists_lt_and_gt_of_weighted_mean {s : Finset ι} {w τ : ι → ℝ} {m : ℝ}
    (hwpos : ∀ i ∈ s, 0 < w i) (hcenter : ∑ i ∈ s, w i * (τ i - m) = 0)
    (hne : ∃ i ∈ s, τ i ≠ m) :
    (∃ i ∈ s, τ i < m) ∧ (∃ i ∈ s, m < τ i) := by
  constructor
  · by_contra! hall
    obtain ⟨i, hi, hnei⟩ := hne
    have hgt : m < τ i := lt_of_le_of_ne (hall i hi) (Ne.symm hnei)
    have hpos : 0 < ∑ j ∈ s, w j * (τ j - m) := by
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (hwpos j hj).le (sub_nonneg.mpr (hall j hj))
      · exact ⟨i, hi, mul_pos (hwpos i hi) (sub_pos.mpr hgt)⟩
    linarith
  · by_contra! hall
    obtain ⟨i, hi, hnei⟩ := hne
    have hlt : τ i < m := lt_of_le_of_ne (hall i hi) hnei
    have hneg : ∑ j ∈ s, w j * (τ j - m) < 0 := by
      apply Finset.sum_neg'
      · intro j hj
        exact mul_nonpos_of_nonneg_of_nonpos (hwpos j hj).le (sub_nonpos.mpr (hall j hj))
      · exact ⟨i, hi, mul_neg_of_pos_of_neg (hwpos i hi) (sub_neg.mpr hlt)⟩
    linarith

end Maxwell

namespace Maxwell

open Finset Set Filter
open scoped Topology BigOperators

variable {ι : Type*}

lemma art329D_eq_expSum (s : Finset ι) (w τ : ι → ℝ) (m t : ℝ) :
    art329D s w τ m t =
      expSum s (fun i => -(w i * (τ i - m)) / τ i) (fun i => (τ i)⁻¹) t := by
  unfold art329D expSum
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.neg_apply]
  have he : -(t / τ i) = -((τ i)⁻¹) * t := by ring
  rw [he]
  ring

lemma continuous_art329D (s : Finset ι) (w τ : ι → ℝ) (m : ℝ) :
    Continuous (art329D s w τ m) := by
  unfold art329D
  fun_prop

lemma art329D_zero_unique (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hwpos : ∀ i ∈ s, 0 < w i) (hτ : ∀ i ∈ s, 0 < τ i)
    (hne : ∃ i ∈ s, τ i ≠ m) :
    ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      art329D s w τ m x = 0 → art329D s w τ m y = 0 → x = y := by
  let c : ι → ℝ := fun i => -(w i * (τ i - m)) / τ i
  have hc (i : ι) : c i = (w i / τ i) * (m - τ i) := by
    dsimp [c]
    ring
  have hpos_iff {i : ι} (hi : i ∈ s) : 0 < c i ↔ τ i < m := by
    rw [hc]
    constructor
    · intro h
      exact sub_pos.mp (pos_of_mul_pos_right h (div_pos (hwpos i hi) (hτ i hi)).le)
    · intro h
      exact mul_pos (div_pos (hwpos i hi) (hτ i hi)) (sub_pos.mpr h)
  have hneg_iff {i : ι} (hi : i ∈ s) : c i < 0 ↔ m < τ i := by
    rw [hc]
    constructor
    · intro h
      exact sub_neg.mp (neg_of_mul_neg_right h (div_pos (hwpos i hi) (hτ i hi)).le)
    · intro h
      exact mul_neg_of_pos_of_neg (div_pos (hwpos i hi) (hτ i hi)) (sub_neg.mpr h)
  obtain ⟨⟨ip, hip, htp⟩, ⟨jn, hjn, htn⟩⟩ :=
    exists_lt_and_gt_of_weighted_mean hwpos (art329_zero s w τ m hw hm) hne
  have hsub : Set.Subsingleton {t : ℝ | expSum s c (fun i => (τ i)⁻¹) t = 0} := by
    apply expSum_zero_subsingleton
    · exact ⟨ip, hip, (hpos_iff hip).mpr htp⟩
    · exact ⟨jn, hjn, (hneg_iff hjn).mpr htn⟩
    · intro i hi j hj hci hcj
      have hti : τ i < m := (hpos_iff hi).mp hci
      have htj : m < τ j := (hneg_iff hj).mp hcj
      simpa only [one_div] using one_div_lt_one_div_of_lt (hτ i hi) (hti.trans htj)
  intro x hx y hy hxD hyD
  apply hsub
  · change expSum s (fun i => -(w i * (τ i - m)) / τ i) (fun i => (τ i)⁻¹) x = 0
    rw [← art329D_eq_expSum]
    exact hxD
  · change expSum s (fun i => -(w i * (τ i - m)) / τ i) (fun i => (τ i)⁻¹) y = 0
    rw [← art329D_eq_expSum]
    exact hyD

end Maxwell

namespace Maxwell

open Finset Set Filter
open scoped Topology BigOperators

variable {ι : Type*}

set_option maxHeartbeats 800000 in
/-- Existence of ordered derivative samples with opposite signs.  No estimate
on the derivative at zero or at infinity is needed: both samples come from the
mean value theorem. -/
lemma art329_exists_slope_samples (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hs : s.Nonempty) (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hwpos : ∀ i ∈ s, 0 < w i) (hτ : ∀ i ∈ s, 0 < τ i)
    (hne : ∃ i ∈ s, τ i ≠ m) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 0 < art329D s w τ m a ∧ art329D s w τ m b < 0 := by
  have hmpos : 0 < m := by
    rw [← hm]
    exact Finset.sum_pos (fun i hi => mul_pos (hwpos i hi) (hτ i hi)) hs
  have hV0 := art329V_zero s w τ m hw hm
  have hV1 : 0 < art329V s w τ m 1 :=
    art329V_pos s w τ m hw hm hwpos hτ hmpos hne zero_lt_one
  obtain ⟨a, ha, haSlope⟩ := exists_hasDerivAt_eq_slope
    (art329V s w τ m) (art329D s w τ m) (show (0 : ℝ) < 1 by norm_num)
    (continuous_art329V s w τ m).continuousOn
    (fun x hx => hasDerivAt_art329V s w τ m x)
  have hDa : 0 < art329D s w τ m a := by
    rw [haSlope, hV0]
    norm_num
    exact hV1
  have hVa : 0 < art329V s w τ m a :=
    art329V_pos s w τ m hw hm hwpos hτ hmpos hne ha.1
  have hevlt : ∀ᶠ T : ℝ in atTop, art329V s w τ m T < art329V s w τ m a :=
    (tendsto_art329V s w τ m hτ).eventually (eventually_lt_nhds hVa)
  have hevge : ∀ᶠ T : ℝ in atTop, a + 1 ≤ T :=
    eventually_atTop.mpr ⟨a + 1, fun b hb => hb⟩
  obtain ⟨T, hVT, haT⟩ := (hevlt.and hevge).exists
  have haT' : a < T := by linarith
  obtain ⟨b, hb, hbSlope⟩ := exists_hasDerivAt_eq_slope
    (art329V s w τ m) (art329D s w τ m) haT'
    (continuous_art329V s w τ m).continuousOn
    (fun x hx => hasDerivAt_art329V s w τ m x)
  refine ⟨a, b, ha.1, hb.1, hDa, ?_⟩
  rw [hbSlope]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hVT) (sub_pos.mpr haT')

end Maxwell

namespace Maxwell

open Finset Set Filter
open scoped Topology BigOperators

variable {ι : Type*}

/-- **Art. 329 unique recovery maximum.**  There is exactly one stationary point
on the positive half-line; the derivative is strictly positive before it and
strictly negative after it, and its value strictly dominates every other value
on that half-line. -/
theorem art329_unique_recovery_maximum (s : Finset ι) (w τ : ι → ℝ) (m : ℝ)
    (hs : s.Nonempty) (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i * τ i = m)
    (hwpos : ∀ i ∈ s, 0 < w i) (hτ : ∀ i ∈ s, 0 < τ i)
    (hne : ∃ i ∈ s, τ i ≠ m) :
    ∃ z ∈ Ioi (0 : ℝ), HasDerivAt (art329V s w τ m) 0 z ∧
      (∀ t ∈ Ioi (0 : ℝ), t < z → 0 < deriv (art329V s w τ m) t) ∧
      (∀ t : ℝ, z < t → deriv (art329V s w τ m) t < 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), t ≠ z → deriv (art329V s w τ m) t ≠ 0) ∧
      (∀ y ∈ Ioi (0 : ℝ), HasDerivAt (art329V s w τ m) 0 y → y = z) ∧
      (∀ t ∈ Ioi (0 : ℝ), t ≠ z → art329V s w τ m t < art329V s w τ m z) := by
  obtain ⟨a, b, ha, hab, hDa, hDb⟩ :=
    art329_exists_slope_samples s w τ m hs hw hm hwpos hτ hne
  obtain ⟨z, hz, hzder, hleft, hright, hnonzero, hunique⟩ :=
    exists_unique_hasDerivAt_zero_with_signs
      (V := art329V s w τ m) (D := art329D s w τ m)
      (fun t ht => hasDerivAt_art329V s w τ m t)
      (continuous_art329D s w τ m).continuousOn ha hab hDa hDb
      (art329D_zero_unique s w τ m hw hm hwpos hτ hne)
  refine ⟨z, hz, hzder, hleft, hright, hnonzero, hunique, ?_⟩
  have hdiff : Differentiable ℝ (art329V s w τ m) := fun t =>
    (hasDerivAt_art329V s w τ m t).differentiableAt
  intro t ht htz
  rcases lt_or_gt_of_ne htz with hlt | hgt
  · obtain ⟨u, hu, huSlope⟩ := exists_deriv_eq_slope
      (art329V s w τ m) hlt (continuous_art329V s w τ m).continuousOn
      hdiff.differentiableOn
    have hratio : 0 < (art329V s w τ m z - art329V s w τ m t) / (z - t) := by
      rw [← huSlope]
      exact hleft u (show u ∈ Ioi (0 : ℝ) from
        (show (0 : ℝ) < t from ht).trans hu.1) hu.2
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hratio)
  · obtain ⟨u, hu, huSlope⟩ := exists_deriv_eq_slope
      (art329V s w τ m) hgt (continuous_art329V s w τ m).continuousOn
      hdiff.differentiableOn
    have hratio : (art329V s w τ m t - art329V s w τ m z) / (t - z) < 0 := by
      rw [← huSlope]
      exact hright u hu.1
    have hnum : art329V s w τ m t - art329V s w τ m z < 0 := by
      by_contra! hnn
      have hq : 0 ≤ (art329V s w τ m t - art329V s w τ m z) / (t - z) :=
        div_nonneg hnn (sub_pos.mpr hgt).le
      linarith
    exact sub_neg.mp hnum


end Maxwell


namespace ExponentialSums

open Function

/-- Literal function-nonzero form of T1.  Zero coefficients are discarded by
enumerating the support.  At `n = 0`, `c ≠ 0` is impossible; otherwise the
support bound is transported through the pointwise-nonzero theorem. -/
theorem card_le_pred_of_expSum_eq_zero_of_ne_zero {n : ℕ}
    (a c : Fin n → ℝ) (ha : Injective a) (hc : c ≠ 0)
    (s : Finset ℝ)
    (hs : ∀ t ∈ s, ∑ i, c i * Real.exp (-(a i) * t) = 0) :
    s.card ≤ n - 1 := by
  classical
  let u : Finset (Fin n) := Finset.univ.filter (fun i => c i ≠ 0)
  let e : Fin u.card ↪o Fin n := u.orderEmbOfFin rfl
  let a' : Fin u.card → ℝ := fun i => a (e i)
  let c' : Fin u.card → ℝ := fun i => c (e i)
  have he_mem (i : Fin u.card) : e i ∈ u := u.orderEmbOfFin_mem rfl i
  have ha' : Injective a' := ha.comp e.injective
  have hc' : ∀ i, c' i ≠ 0 := by
    intro i
    exact (Finset.mem_filter.mp (he_mem i)).2
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hc
  have hucard_pos : 0 < u.card := by
    apply Finset.card_pos.mpr
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
  have hsum (t : ℝ) :
      (∑ i, c' i * Real.exp (-(a' i) * t)) =
        ∑ i, c i * Real.exp (-(a i) * t) := by
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      have hci : c i = 0 := by
        by_contra hci
        have hiu : i ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        apply hi
        rw [u.range_orderEmbOfFin rfl]
        exact hiu
      simp [hci]
    · intro i
      rfl
  have hs' : ∀ t ∈ s, ∑ i, c' i * Real.exp (-(a' i) * t) = 0 := by
    intro t ht
    rw [hsum]
    exact hs t ht
  have hbound := card_le_pred_of_expSum_eq_zero hucard_pos a' c' ha' hc' s hs'
  have hucard : u.card ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => c i ≠ 0)
    simpa [u] using h
  exact hbound.trans (Nat.sub_le_sub_right hucard 1)


end ExponentialSums
