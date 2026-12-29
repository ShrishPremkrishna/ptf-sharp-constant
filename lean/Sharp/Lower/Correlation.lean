import Sharp.Lower.Interval
import Sharp.Lower.GaussStep
import Sharp.Lower.Flip
import Sharp.Lower.Moments

/-! The correlation of a threshold with a second linear form. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem clin_second (b : Fin n → ℝ) (hb : ∑ i, b i ^ 2 ≤ 1) :
    𝔼 x, clin b x = 0 ∧ 𝔼 x, clin b x ^ 2 ≤ 1 := by
  have h0 := (cube_moments 0 n b hb).2
  have h1 := (cube_moments 1 n b hb).1
  norm_num [evenMoment] at h0 h1
  exact ⟨h0, h1⟩

theorem dot_abs (a b : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 ≤ 1) :
    ∑ i, |a i| * |b i| ≤ 1 := by
  have h : ∑ i, |a i| * |b i| ≤ ∑ i, (a i ^ 2 + b i ^ 2) / 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs (a i), ← sq_abs (b i)]; nlinarith [sq_nonneg (|a i| - |b i|)]
  rw [← sum_div, sum_add_distrib] at h
  linarith

/-- The smoothed correlation. -/
theorem smooth_corr (a b : Fin n → ℝ) {τ w : ℝ} (hw : 0 < w) (hτ0 : 0 ≤ τ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 ≤ 1) (hτ : ∀ i, |a i| ≤ τ) (r : ℝ) :
    |𝔼 x, st r w (clin a x) * clin b x - (∑ i, a i * b i) * ∫ t, t * st r w t ∂gaussianReal 0 1| ≤
      18 / w ^ 2 * τ + 450 / w ^ 4 * τ := by
  have hK : (0:ℝ) ≤ 6 / w ^ 2 := by positivity
  have h1 : |𝔼 x, st r w (clin a x) * clin b x -
      (∑ i, a i * b i) * 𝔼 x, st1 r w (clin a x)| ≤ 18 / w ^ 2 * τ := by
    have e : 𝔼 x, st r w (clin a x) * clin b x - (∑ i, a i * b i) * 𝔼 x, st1 r w (clin a x) =
        ∑ i, b i * (𝔼 x, coord x i * st r w (clin a x) - a i * 𝔼 x, st1 r w (clin a x)) := by
      have : ∀ x : Cube n, st r w (clin a x) * clin b x =
          ∑ i, b i * (coord x i * st r w (clin a x)) := fun x => by
        unfold clin lin; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      simp_rw [this]
      rw [expect_sum_comm, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_expect]; ring
    rw [e]
    calc _ ≤ ∑ i, |b i * (𝔼 x, coord x i * st r w (clin a x) - a i * 𝔼 x, st1 r w (clin a x))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 18 / w ^ 2 * τ * (|a i| * |b i|) := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hp := pair_diff (st_deriv (r := r) (w := w)) (st1_deriv hw) (st2_bound hw) a i
          have h2 : a i ^ 2 ≤ τ * |a i| := by
            rw [← sq_abs]; nlinarith [mul_le_mul_of_nonneg_right (hτ i) (abs_nonneg (a i))]
          have h3 : 3 * (6 / w ^ 2) * a i ^ 2 ≤ 3 * (6 / w ^ 2) * (τ * |a i|) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          calc _ ≤ |b i| * (3 * (6 / w ^ 2) * (τ * |a i|)) :=
                mul_le_mul_of_nonneg_left (hp.trans h3) (abs_nonneg _)
            _ = _ := by ring
      _ = 18 / w ^ 2 * τ * ∑ i, |a i| * |b i| := by rw [mul_sum]
      _ ≤ 18 / w ^ 2 * τ * 1 := mul_le_mul_of_nonneg_left (dot_abs a b ha hb) (by positivity)
      _ = _ := mul_one _
  have h2 := test_transfer (st1_test (r := r) hw) (by positivity) hτ0 a ha.le hτ
  rw [ha, Real.toNNReal_one] at h2
  rw [step_parts r hw]
  have hd : |∑ i, a i * b i| ≤ 1 :=
    (abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact dot_abs a b ha hb)
  set E := 𝔼 x, st1 r w (clin a x)
  set I := ∫ t, st1 r w t ∂gaussianReal 0 1
  set D := ∑ i, a i * b i
  have h3 : |D * E - D * I| ≤ 450 / w ^ 4 * τ := by
    rw [← mul_sub, abs_mul]
    calc _ ≤ 1 * |E - I| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; refine h2.trans (le_of_eq ?_); ring
  calc _ = |(𝔼 x, st r w (clin a x) * clin b x - D * E) + (D * E - D * I)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h3)

/-- Smoothing error on the cube. -/
theorem cube_error (a b : Fin n → ℝ) (hb : ∑ i, b i ^ 2 ≤ 1) (r : ℝ) {k : ℝ} (hk : 0 < k)
    (hP : 𝔼 x, (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator 1 (clin a x) ≤ 3 * k ^ 2) :
    |𝔼 x, sgn (clin a x - r) * clin b x - 2 * 𝔼 x, st r ((k ^ 2) ^ 2) (clin a x) * clin b x| ≤
      2 * k ^ 2 + 4 * k := by
  obtain ⟨h0, h2⟩ := clin_second b hb
  have e : 𝔼 x, sgn (clin a x - r) * clin b x - 2 * 𝔼 x, st r ((k ^ 2) ^ 2) (clin a x) * clin b x =
      𝔼 x, (sgn (clin a x - r) - (2 * st r ((k ^ 2) ^ 2) (clin a x) - 1)) * clin b x := by
    have : ∀ x : Cube n, (sgn (clin a x - r) - (2 * st r ((k ^ 2) ^ 2) (clin a x) - 1)) * clin b x =
        sgn (clin a x - r) * clin b x - 2 * (st r ((k ^ 2) ^ 2) (clin a x) * clin b x) +
          clin b x := fun x => by ring
    simp_rw [this]
    rw [expect_add_distrib, expect_sub_distrib, h0, mul_expect]; ring
  rw [e]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun x _ =>
    weighted r hk (clin a x) (clin b x)).trans ?_)
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_div,
    expect_add_distrib, Fintype.expect_const]
  have h3 : (𝔼 x, (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator 1 (clin a x)) / k ≤ 3 * k := by
    rw [div_le_iff₀ hk]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg k), mul_le_mul_of_nonneg_left h2 hk.le]

/-- Smoothing error on the line. -/
theorem gauss_error (r : ℝ) {k : ℝ} (hk : 0 < k) :
    |2 * phi r - 2 * ∫ t, t * st r ((k ^ 2) ^ 2) t ∂gaussianReal 0 1| ≤ 2 * k ^ 2 + 3 * k := by
  set s := st r ((k ^ 2) ^ 2)
  have hw : 0 < (k ^ 2) ^ 2 := by positivity
  have hsm : Measurable s := (st_test hw).cont.measurable
  have hsb : ∀ t, |s t| ≤ 1 := fun t => by
    have := st_mem (r := r) (w := (k ^ 2) ^ 2) t 1
    rw [pow_one] at this; exact abs_le.2 ⟨by linarith, this.2⟩
  have i1 : Integrable (fun t => t * sgn (t - r)) (gaussianReal 0 1) :=
    integrable_mul_bdd (measurable_sgn.comp (by fun_prop)) fun t => sgn_abs _
  have i2 := integrable_mul_bdd hsm hsb
  have e : 2 * phi r - 2 * ∫ t, t * s t ∂gaussianReal 0 1 =
      ∫ t, (sgn (t - r) - (2 * s t - 1)) * t ∂gaussianReal 0 1 := by
    have : ∀ t, (sgn (t - r) - (2 * s t - 1)) * t = t * sgn (t - r) - 2 * (t * s t) + t :=
      fun t => by ring
    simp_rw [this]
    have j : Integrable (fun t => t * sgn (t - r) - 2 * (t * s t)) (gaussianReal 0 1) :=
      i1.sub (i2.const_mul 2)
    rw [integral_add j integrable_id_gauss, integral_sub i1 (i2.const_mul 2), integral_const_mul,
      sgn_moment, integral_id_gaussianReal, add_zero]
  rw [e]
  have j0 := integrable_pow_gauss 2
  have j1 : Integrable (fun t : ℝ => k ^ 2 * (1 + t ^ 2)) (gaussianReal 0 1) :=
    ((integrable_const 1).add j0).const_mul _
  have j2 : Integrable (fun t : ℝ => (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator (1 : ℝ → ℝ) t / k)
      (gaussianReal 0 1) := ((integrable_const (1:ℝ)).indicator measurableSet_Icc).div_const k
  have j3 : Integrable (fun t : ℝ => k * t ^ 2 +
      (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator (1 : ℝ → ℝ) t / k) (gaussianReal 0 1) :=
    (j0.const_mul k).add j2
  have hw' : ∀ t, ‖(sgn (t - r) - (2 * s t - 1)) * t‖ ≤ ((fun t : ℝ => k ^ 2 * (1 + t ^ 2)) +
      (fun t : ℝ => k * t ^ 2 +
        (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator (1 : ℝ → ℝ) t / k) : ℝ → ℝ) t :=
    fun t => weighted r hk t t
  have hc := norm_integral_le_of_norm_le (j1.add j3) (Filter.Eventually.of_forall hw')
  rw [Real.norm_eq_abs] at hc
  refine hc.trans ?_
  simp only [Pi.add_apply]
  have m2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := (gauss_moments 1).1
    norm_num [evenMoment, Nat.factorial] at this; exact this
  rw [integral_add j1 j3, integral_add (j0.const_mul k) j2, integral_const_mul, integral_const_mul,
    integral_div, integral_indicator_one measurableSet_Icc, integral_add (integrable_const 1) j0, m2]
  have hs := gauss_short (v := 1) (by norm_num) (show r - k ^ 2 ≤ r + k ^ 2 by nlinarith)
  have h3 : (gaussianReal 0 1).real (Set.Icc (r - k ^ 2) (r + k ^ 2)) / k ≤ 2 * k := by
    rw [div_le_iff₀ hk]; linarith
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- The correlation limit against an arbitrary second form in the unit ball. -/
theorem correlation_general (ε : ℝ) (hε : 0 < ε) : ∃ τ > 0, ∀ (n : ℕ) (a b : Fin n → ℝ),
    ∑ i, a i ^ 2 = 1 → ∑ i, b i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) → ∀ r : ℝ,
      |𝔼 x, sgn (clin a x - r) * clin b x - 2 * phi r * ∑ i, a i * b i| ≤ ε := by
  obtain ⟨k, hk, hk1, hkε⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 22 * k ≤ ε :=
    ⟨min 1 (ε / 22), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 22)]⟩
  obtain ⟨τ₁, hτ₁, H⟩ := interval_limit (k ^ 2) (by positivity)
  set w := (k ^ 2) ^ 2
  have hw : 0 < w := by positivity
  set C := 18 / w ^ 2 + 450 / w ^ 4
  have hC : 0 < C := by positivity
  refine ⟨min τ₁ (ε / (4 * C)), by positivity, fun n a b ha hb hτ r => ?_⟩
  set τ := min τ₁ (ε / (4 * C))
  have hτ0 : 0 ≤ τ := by positivity
  have hτC : C * τ ≤ ε / 4 := by
    have h : τ ≤ ε / (4 * C) := min_le_right _ _
    calc C * τ ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left h hC.le
      _ = ε / 4 := by field_simp
  have hP : 𝔼 x, (Set.Icc (r - k ^ 2) (r + k ^ 2)).indicator 1 (clin a x) ≤ 3 * k ^ 2 := by
    have h := H n a (by rw [ha]; norm_num) ha.le (fun i => (hτ i).trans (min_le_left _ _))
      (Set.Icc (r - k ^ 2) (r + k ^ 2)) Set.ordConnected_Icc
    rw [ha, Real.toNNReal_one] at h
    have hs := gauss_short (v := 1) (by norm_num) (show r - k ^ 2 ≤ r + k ^ 2 by nlinarith)
    linarith [(abs_le.1 h).2]
  have h1 := cube_error a b hb r hk hP
  have h2 := gauss_error r hk
  have h3 := smooth_corr a b hw hτ0 ha hb hτ r
  have hd : |∑ i, a i * b i| ≤ 1 :=
    (abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact dot_abs a b ha hb)
  set D := ∑ i, a i * b i
  set I := ∫ t, t * st r w t ∂gaussianReal 0 1
  have h4 : |D * (2 * I) - D * (2 * phi r)| ≤ 2 * k ^ 2 + 3 * k := by
    rw [← mul_sub, abs_mul, abs_sub_comm (2 * I)]
    calc _ ≤ 1 * |2 * phi r - 2 * I| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  have h5 : 18 / w ^ 2 * τ + 450 / w ^ 4 * τ ≤ ε / 4 := by rw [← add_mul]; exact hτC
  have h6 : k ^ 2 ≤ k := by nlinarith
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

theorem correlation_limit : CorrelationLimit := by
  intro ε hε
  obtain ⟨τ, hτ, H⟩ := correlation_general ε hε
  refine ⟨τ, hτ, fun n a ha hτa r U => ?_⟩
  let b : Fin n → ℝ := fun i => if i ∈ U then sgn (a i) / √n else 0
  have hsq : ∀ t : ℝ, sgn t ^ 2 = 1 := fun t => by unfold sgn; split_ifs <;> norm_num
  have hsa : ∀ t : ℝ, t * sgn t = |t| := fun t => by
    unfold sgn; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hb : ∑ i, b i ^ 2 ≤ 1 := by
    have h : ∀ i, b i ^ 2 ≤ 1 / n := fun i => by
      by_cases hi : i ∈ U
      · simp [b, hi, div_pow, hsq]
      · simp [b, hi]
    refine (sum_le_sum fun i _ => h i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_self_le_one _
  have h := H n a b ha hb hτa r
  have e1 : ∀ x : Cube n, clin b x = (∑ i ∈ U, sgn (a i) * coord x i) / √n := fun x => by
    unfold clin lin
    rw [sum_div, ← sum_subset (subset_univ U) fun i _ hi => by simp [b, hi]]
    refine sum_congr rfl fun i hi => ?_
    simp only [b, if_pos hi]; ring
  have e2 : ∑ i, a i * b i = (∑ i ∈ U, |a i|) / √n := by
    rw [sum_div, ← sum_subset (subset_univ U) fun i _ hi => by simp [b, hi]]
    refine sum_congr rfl fun i hi => ?_
    simp only [b, if_pos hi]; rw [← mul_div_assoc, hsa]
  simp_rw [e1, e2] at h
  exact h

#print axioms correlation_general
#print axioms correlation_limit
end
end Sharp
