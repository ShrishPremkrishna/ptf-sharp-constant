import Sharp.Lower.Logistic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Gaussian side of the correlation limit. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
noncomputable section

theorem phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  rw [phi_eq]; simp [Function.comp, neg_div]

theorem half_line (r : ℝ) : ∫ t in Set.Ioi r, phi t * t = phi r := by
  have hi : Integrable fun t => phi t * t := by
    have := (integrable_gauss_iff fun t => t ^ 1).1 (integrable_pow_gauss 1)
    simpa using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (f := fun t => -phi t)
    (f' := fun t => phi t * t) (m := 0)
    (fun t _ => ((hasDerivAt_phi t).neg).congr_deriv (by ring)) hi.integrableOn
    (by simpa using phi_tendsto.neg)
  rw [h]; ring

theorem measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem sgn_abs (t : ℝ) : |sgn t| ≤ 1 := by unfold sgn; split_ifs <;> simp

theorem integrable_id_gauss : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := by
  simpa using integrable_pow_gauss 1

theorem integrable_mul_bdd {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ t, |f t| ≤ B) :
    Integrable (fun t => t * f t) (gaussianReal 0 1) :=
  integrable_id_gauss.mul_bdd (c := B) hf.aestronglyMeasurable (Eventually.of_forall hB)

theorem sgn_moment (r : ℝ) : ∫ t, t * sgn (t - r) ∂gaussianReal 0 1 = 2 * phi r := by
  have e : ∀ t, t * sgn (t - r) = 2 * (Set.Ici r).indicator (fun t => t) t - t := by
    intro t
    by_cases h : r ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici r from h), sgn, if_pos (by linarith)]; ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici r from h), sgn, if_neg (by linarith)]; ring
  simp_rw [e]
  rw [integral_sub ((integrable_id_gauss.indicator measurableSet_Ici).const_mul 2)
    integrable_id_gauss, integral_const_mul, integral_id_gaussianReal, sub_zero]
  congr 1
  rw [integral_gauss_eq, ← half_line r, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases h : t ∈ Set.Ici r <;> simp [h]

theorem step_parts (r : ℝ) {w : ℝ} (hw : 0 < w) :
    ∫ t, t * st r w t ∂gaussianReal 0 1 = ∫ t, st1 r w t ∂gaussianReal 0 1 := by
  have hm : Measurable (st r w) := (st_test hw).cont.measurable
  have hb : ∀ t, |st r w t| ≤ 1 := fun t => by
    have := st_mem (r := r) (w := w) t 1
    rw [pow_one] at this; exact abs_le.2 ⟨by linarith, this.2⟩
  have i0 : Integrable (st r w) (gaussianReal 0 1) := (st_test hw).integrable _ measurable_id
  have i1 : Integrable (st1 r w) (gaussianReal 0 1) := (st1_test hw).integrable _ measurable_id
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := st r w) (u' := st1 r w)
    (v := phi) (v' := fun x => -(x * phi x)) (fun x _ => st_deriv x) (fun x _ => hasDerivAt_phi x)
    (by
      convert ((integrable_gauss_iff _).1 (integrable_mul_bdd hm hb)).neg using 1
      ext x; simp only [Pi.mul_apply, Pi.neg_apply]; ring)
    (by
      convert (integrable_gauss_iff _).1 i1 using 1
      ext x; simp only [Pi.mul_apply]; ring)
    (by
      convert (integrable_gauss_iff _).1 i0 using 1
      ext x; simp only [Pi.mul_apply]; ring)
  rw [integral_gauss_eq, integral_gauss_eq]
  have e1 : ∀ x, phi x * (x * st r w x) = -(st r w x * -(x * phi x)) := fun x => by ring
  have e2 : ∀ x, phi x * st1 r w x = st1 r w x * phi x := fun x => by ring
  simp_rw [e1, e2]
  rw [integral_neg, h, neg_neg]

/-- Distance of the smoothed sign from the sign. -/
theorem step_error (r : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |sgn (t - r) - (2 * st r (h ^ 2) t - 1)| ≤
      2 * h + 2 * (Set.Icc (r - h) (r + h)).indicator 1 t := by
  have hm := st_mem (r := r) (w := h ^ 2) t 1
  rw [pow_one] at hm
  by_cases ht : t ∈ Set.Icc (r - h) (r + h)
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    unfold sgn; split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem ht]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have := st_low hh ht.le
      rw [sgn, if_neg (by linarith)]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := st_high hh ht.le
      rw [sgn, if_pos (by linarith)]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Weighted form of `|D| |Y| ≤ …`, integrated later on both spaces. -/
theorem weighted (r : ℝ) {k : ℝ} (hk : 0 < k) (t y : ℝ) :
    |(sgn (t - r) - (2 * st r ((k ^ 2) ^ 2) t - 1)) * y| ≤
      k ^ 2 * (1 + y ^ 2) + (k * y ^ 2 + (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator 1 t / k) := by
  have h := step_error r (pow_pos hk 2) t
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg y)).trans ?_
  have h1 : 2 * |y| ≤ 1 + y ^ 2 := by rw [← sq_abs y]; nlinarith [sq_nonneg (|y| - 1)]
  have h2 : 2 * (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator (1 : ℝ → ℝ) t * |y| ≤
      k * y ^ 2 + (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator 1 t / k := by
    by_cases ht : t ∈ Set.Icc (r - k ^ 2) (r + k ^ 2)
    · rw [Set.indicator_of_mem ht, Pi.one_apply, ← sq_abs y]
      have : k * |y| ^ 2 + 1 / k - 2 * |y| = (k * |y| - 1) ^ 2 / k := by field_simp; ring
      have : 0 ≤ (k * |y| - 1) ^ 2 / k := by positivity
      linarith
    · rw [Set.indicator_of_notMem ht]; simp; positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg k)]

#print axioms sgn_moment
#print axioms step_parts
#print axioms weighted
end
end Sharp
