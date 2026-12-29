import Sharp.Lower.Logistic
import Mathlib.Order.Interval.Set.OrdConnected

/-! The limit theorem on intervals, uniform over regular coefficient vectors. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- Short intervals have small Gaussian measure once the variance is at least `1/4`. -/
theorem gauss_short {v : NNReal} (hv : (1:ℝ) / 4 ≤ v) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Set.Icc a b) ≤ b - a := by
  have hv0 : v ≠ 0 := by rintro rfl; norm_num at hv
  have hp : ∀ x, gaussianPDFReal 0 v x ≤ 1 := by
    intro x
    rw [gaussianPDFReal]
    have h1 : (√(2 * Real.pi * v))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      nlinarith [Real.two_le_pi]
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 0)]) (by positivity)
    exact mul_le_one₀ h1 (Real.exp_pos _).le h2
  have h : gaussianReal 0 v (Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
    rw [gaussianReal_apply _ hv0]
    calc _ ≤ ∫⁻ _ in Set.Icc a b, 1 := by
          refine lintegral_mono fun x => ?_
          rw [gaussianPDF, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hp x)
      _ = _ := by simp
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h

/-- Discrepancy of a function between the cube form and its Gaussian. -/
theorem test_transfer {g : ℝ → ℝ} {M τ : ℝ} (hg : Test g M) (hM : 0 ≤ M) (hτ0 : 0 ≤ τ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) (hτ : ∀ i, |a i| ≤ τ) :
    |𝔼 x, g (clin a x) - ∫ t, g t ∂gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))| ≤
      3 * M * τ := by
  have h := lindeberg hg hM n a 0
  simp only [zero_add] at h
  rw [integral_lin a g hg.cont.measurable] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : ∑ i, |a i| ^ 3 ≤ ∑ i, τ * a i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs (a i)]
    nlinarith [mul_le_mul_of_nonneg_right (hτ i) (sq_nonneg |a i|)]
  rw [← mul_sum] at h1
  nlinarith

/-- The bound for upper sets at smoothing width `h`. -/
theorem upper_bound_set {n : ℕ} (a : Fin n → ℝ) {τ h : ℝ} (hh : 0 < h) (hτ0 : 0 ≤ τ)
    (ha0 : 1 / 4 ≤ ∑ i, a i ^ 2) (ha : ∑ i, a i ^ 2 ≤ 1) (hτ : ∀ i, |a i| ≤ τ)
    (U : Set ℝ) (hU : IsUpperSet U) :
    |𝔼 x, U.indicator 1 (clin a x) -
      (gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))).real U| ≤ 4 * h + 78 / h ^ 6 * τ := by
  set μ := gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))
  have hv : (1:ℝ) / 4 ≤ (Real.toNNReal (∑ i, a i ^ 2) : ℝ) := ha0.trans (Real.le_coe_toNNReal _)
  have hpos : 0 ≤ 4 * h + 78 / h ^ 6 * τ := by positivity
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simpa using hpos
  by_cases hun : U = Set.univ
  · subst hun; simpa [Fintype.expect_eq_sum_div_card] using hpos
  have hbdd : BddBelow U := by
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem U).1 hun
    exact ⟨y, fun x hx => le_of_not_ge fun hxy => hy (hU hxy hx)⟩
  set r := sInf U
  have hin : ∀ x ∈ U, r ≤ x := fun x hx => csInf_le hbdd hx
  have hout : ∀ x ∉ U, x ≤ r := fun x hx => by
    refine le_of_not_gt fun hr => ?_
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hr
    exact hx (hU hyx.le hy)
  have hmeas : MeasurableSet U := hU.ordConnected.measurableSet
  have hw : 0 < h ^ 2 := by positivity
  have hs : ∀ q x, 0 ≤ st q (h ^ 2) x ∧ st q (h ^ 2) x ≤ 1 := fun q x => by
    simpa using st_mem (r := q) (w := h ^ 2) x 1
  have hi : ∀ q, Integrable (st q (h ^ 2)) μ := fun q =>
    (st_test (r := q) hw).integrable μ measurable_id
  have hi1 : ∀ s : Set ℝ, MeasurableSet s → Integrable (s.indicator (1 : ℝ → ℝ)) μ := fun s hs =>
    (integrable_const (1:ℝ)).indicator hs
  have hM : 3 * (26 / (h ^ 2) ^ 3) * τ = 78 / h ^ 6 * τ := by rw [← pow_mul]; ring
  have t1 := test_transfer (st_test (r := r - h) hw) (by positivity) hτ0 a ha hτ
  have t2 := test_transfer (st_test (r := r + h) hw) (by positivity) hτ0 a ha hτ
  rw [hM] at t1 t2
  -- cube side
  have hadd : ∀ f : Cube n → ℝ, 𝔼 x, (f x + h) = 𝔼 x, f x + h := fun f => by
    rw [expect_add_distrib, Fintype.expect_const]
  have c1 : 𝔼 x, U.indicator 1 (clin a x) ≤ 𝔼 x, st (r - h) (h ^ 2) (clin a x) + h := by
    rw [← hadd]
    refine expect_le_expect fun x _ => ?_
    by_cases hx : clin a x ∈ U
    · rw [Set.indicator_of_mem hx]
      have := st_high (r := r - h) hh (x := clin a x) (by linarith [hin _ hx])
      simp only [Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hx]; linarith [(hs (r - h) (clin a x)).1]
  have c2 : 𝔼 x, st (r + h) (h ^ 2) (clin a x) ≤ 𝔼 x, U.indicator 1 (clin a x) + h := by
    rw [← hadd]
    refine expect_le_expect fun x _ => ?_
    by_cases hx : clin a x ∈ U
    · rw [Set.indicator_of_mem hx]
      simp only [Pi.one_apply]; linarith [(hs (r + h) (clin a x)).2]
    · rw [Set.indicator_of_notMem hx]
      have := st_low (r := r + h) hh (x := clin a x) (by linarith [hout _ hx])
      linarith
  -- Gaussian side
  have g1 : ∫ t, st (r - h) (h ^ 2) t ∂μ ≤ μ.real U + 2 * h + h := by
    have b1 : ∫ t, st (r - h) (h ^ 2) t ∂μ ≤
        ∫ t, (U.indicator 1 t + (Set.Icc (r - 2 * h) r).indicator 1 t + h) ∂μ := by
      refine integral_mono (hi _) (((hi1 U hmeas).add (hi1 _ measurableSet_Icc)).add
        (integrable_const h)) fun t => ?_
      have p1 : (0:ℝ) ≤ (Set.Icc (r - 2 * h) r).indicator 1 t :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) t
      by_cases ht : t ∈ U
      · simp only [Set.indicator_of_mem ht, Pi.one_apply]
        linarith [(hs (r - h) t).2]
      · simp only [Set.indicator_of_notMem ht]
        by_cases ht' : r - 2 * h ≤ t
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc (r - 2 * h) r from ⟨ht', hout t ht⟩)]
          simp only [Pi.one_apply]; linarith [(hs (r - h) t).2]
        · linarith [st_low (r := r - h) hh (x := t) (by linarith)]
    have j1 : Integrable (fun t => U.indicator (1 : ℝ → ℝ) t +
        (Set.Icc (r - 2 * h) r).indicator 1 t) μ := (hi1 U hmeas).add (hi1 _ measurableSet_Icc)
    rw [integral_add j1 (integrable_const h),
      integral_add (hi1 U hmeas) (hi1 _ measurableSet_Icc), integral_indicator_one hmeas,
      integral_indicator_one measurableSet_Icc] at b1
    have := gauss_short hv (show r - 2 * h ≤ r by linarith)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at b1
    linarith
  have g2 : μ.real U ≤ ∫ t, st (r + h) (h ^ 2) t ∂μ + 2 * h + h := by
    have b1 : ∫ t, U.indicator 1 t ∂μ ≤
        ∫ t, (st (r + h) (h ^ 2) t + (Set.Icc r (r + 2 * h)).indicator 1 t + h) ∂μ := by
      refine integral_mono (hi1 U hmeas) (((hi _).add (hi1 _ measurableSet_Icc)).add
        (integrable_const h)) fun t => ?_
      have p1 : (0:ℝ) ≤ (Set.Icc r (r + 2 * h)).indicator 1 t :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) t
      by_cases ht : t ∈ U
      · simp only [Set.indicator_of_mem ht, Pi.one_apply]
        by_cases ht' : t ≤ r + 2 * h
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc r (r + 2 * h) from ⟨hin t ht, ht'⟩)]
          simp only [Pi.one_apply]; linarith [(hs (r + h) t).1]
        · linarith [st_high (r := r + h) hh (x := t) (by linarith)]
      · simp only [Set.indicator_of_notMem ht]
        linarith [(hs (r + h) t).1]
    have j1 : Integrable (fun t => st (r + h) (h ^ 2) t +
        (Set.Icc r (r + 2 * h)).indicator (1 : ℝ → ℝ) t) μ := (hi _).add (hi1 _ measurableSet_Icc)
    rw [integral_add j1 (integrable_const h),
      integral_add (hi _) (hi1 _ measurableSet_Icc), integral_indicator_one hmeas,
      integral_indicator_one measurableSet_Icc] at b1
    have := gauss_short hv (show r ≤ r + 2 * h by linarith)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at b1
    linarith
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

theorem interval_limit : IntervalLimit := by
  intro ε hε
  obtain ⟨h, hh, hh1⟩ : ∃ h : ℝ, 0 < h ∧ 16 * h ≤ ε := ⟨ε / 16, by positivity, by linarith⟩
  obtain ⟨τ, hτ0, hτ1⟩ : ∃ τ : ℝ, 0 < τ ∧ 4 * (78 / h ^ 6 * τ) ≤ ε :=
    ⟨ε * h ^ 6 / 312, by positivity, le_of_eq (by field_simp; norm_num)⟩
  refine ⟨τ, hτ0, fun n a ha0 ha hτ s hs => ?_⟩
  have key := upper_bound_set a hh hτ0.le ha0 ha hτ
  set μ := gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using hε.le
  let U : Set ℝ := {x | ∃ u ∈ s, u ≤ x}
  let V : Set ℝ := {x | ∀ u ∈ s, u < x}
  have hU : IsUpperSet U := fun x z hxz ⟨u, hu, hux⟩ => ⟨u, hu, hux.trans hxz⟩
  have hV : IsUpperSet V := fun x z hxz hx u hu => (hx u hu).trans_le hxz
  have hVU : V ⊆ U := fun x hx => ⟨y, hy, (hx y hy).le⟩
  have hsUV : s = U \ V := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x, hx, le_rfl⟩, fun h => (h x hx).false⟩
    · rintro ⟨⟨u, hu, hux⟩, hx⟩
      simp only [V, Set.mem_ofPred_eq, not_forall, not_lt] at hx
      obtain ⟨z, hz, hxz⟩ := hx
      exact hs.out hu hz ⟨hux, hxz⟩
  have e1 : ∀ t, s.indicator (1 : ℝ → ℝ) t = U.indicator 1 t - V.indicator 1 t := by
    intro t
    rw [hsUV]
    by_cases h1 : t ∈ V
    · simp [h1, hVU h1]
    · by_cases h2 : t ∈ U <;> simp [h1, h2]
  have e2 : μ.real s = μ.real U - μ.real V := by
    rw [hsUV, measureReal_sdiff hVU hV.ordConnected.measurableSet]
  simp_rw [e1]
  rw [expect_sub_distrib, e2]
  have k1 := key U hU
  have k2 := key V hV
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

#print axioms interval_limit
end
end Sharp
