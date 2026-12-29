import Sharp.Lower.DiscardSpec
import Sharp.Lower.TestsCheck
import Sharp.Lower.BoundedRatio
import Sharp.Arc.SliceRate

/-! §7.3. Bounds for discarded slices and the score from the comparison estimates. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_of {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_not {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]
theorem ind_le {p : Prop} {x : ℝ} (h0 : 0 ≤ x) (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split_ifs with hp
  · exact h hp
  · exact h0

theorem bavg_mono {n : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : MvPolynomial (Fin n) ℝ)
    {F G : MvPolynomial (Fin n) ℝ → ℝ} (h : ∀ q, F q ≤ G q) : bavg η P F ≤ bavg η P G :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ => h _)
    (mask_nonneg h0 h1 T)

theorem bavg_div {n : ℕ} (η : ℝ) (P : MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ → ℝ)
    (c : ℝ) : bavg η P (fun q => F q / c) = bavg η P F / c := by
  unfold bavg
  rw [sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_div_assoc]
  congr 1
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← sum_div]; ring

/-- A test supported in `A` has average at most the probability of `A`. No measurability is
needed, since a non-measurable function has integral zero and `μ` is an outer measure. -/
theorem integral_le_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} {A : Set Ω} (h1 : ∀ x, f x ≤ 1) (hA : ∀ x, f x ≠ 0 → x ∈ A) :
    ∫ x, f x ∂μ ≤ μ.real A := by
  by_cases hf : Integrable f μ
  · have hm := measurableSet_toMeasurable μ A
    have h : ∫ x, f x ∂μ ≤ ∫ x, (toMeasurable μ A).indicator 1 x ∂μ := by
      refine integral_mono hf ((integrable_const (1 : ℝ)).indicator hm) fun x => ?_
      by_cases hx : f x = 0
      · show f x ≤ _
        rw [hx]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
      · show f x ≤ _
        rw [Set.indicator_of_mem (subset_toMeasurable μ A (hA x hx))]; exact h1 x
    rw [integral_indicator_one hm] at h
    refine h.trans (le_of_eq ?_)
    unfold Measure.real; rw [measure_toMeasurable]
  · rw [integral_undef hf]; exact measureReal_nonneg

theorem regular_ne {n d : ℕ} {τ : ℝ} {P : MvPolynomial (Fin n) ℝ} (h : RegularInput d τ P) :
    gvar P ≠ 0 := by rw [h.var]; exact one_ne_zero

/-- Gaussian slices of a polynomial of variance one rarely have a small norm. -/
theorem slice_small (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
    (P : MvPolynomial ι ℝ), P.totalDegree ≤ d → 1 ≤ gsq P → ∀ η a : ℝ, 0 < η → η < 1 → 0 < a →
    (gauss ι).real {z | gsq (gslice η z P) ≤ 2 * a} ≤ C * a ^ (1 / (4 * d : ℝ)) := by
  obtain ⟨K, hK, h⟩ := gauss_small_values (2 * d) (by omega)
  refine ⟨K * 2, by positivity, fun {ι} _ P hP h1 η a hη hη1 ha => ?_⟩
  classical
  set R := noiseP (2 * d) √(1 - η) (P ^ 2)
  have hR : ∀ z, MvPolynomial.eval z R = gsq (gslice η z P) := fun z =>
    (gsq_gslice d P hP hη.le hη1.le z).symm
  have hm : 1 ≤ gmean R := by
    unfold gmean; simp_rw [hR]; rw [integral_gsq_gslice P hη.le hη1.le]; exact h1
  have hN : 1 ≤ gnorm R := by
    have h2 := gmean_sq_le R
    rw [← gnorm_sq_gsq] at h2
    nlinarith [gnorm_nonneg R]
  have hR0 : R ≠ 0 := by
    intro h0; rw [h0] at hm; simp [gmean] at hm; linarith
  have h2 := h R (noiseP_degree _ _ _) hR0 (2 * a) (by positivity)
  have hsub : {z | gsq (gslice η z P) ≤ 2 * a} ⊆
      {x | |MvPolynomial.eval x R| ≤ 2 * a * gnorm R} := fun z hz => by
    show |MvPolynomial.eval z R| ≤ _
    rw [hR, abs_of_nonneg (gsq_nonneg _)]
    have hz' : gsq (gslice η z P) ≤ 2 * a := hz
    nlinarith
  refine (measureReal_mono hsub).trans (h2.trans ?_)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : (1 / (2 * ((2 * d : ℕ) : ℝ)) : ℝ) = 1 / (4 * d) := by push_cast; ring_nf
  rw [e, Real.mul_rpow (by norm_num) ha.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)) hK.le
  calc (2 : ℝ) ^ (1 / (4 * d : ℝ)) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((div_le_one (by positivity)).2 (by linarith))
    _ = 2 := Real.rpow_one 2

section
variable (hT : SmoothTransfer)
include hT

theorem small_norm_of : SmallNorm := by
  intro d hd
  obtain ⟨C, hC, hs⟩ := slice_small d hd
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨K, hK, h⟩ := hT d hd _ (testNorm_admissible d ha)
  refine ⟨K, hK, fun {n} P τ η hP hτ hτ1 hη hη1 => ?_⟩
  have h1 := (abs_le.1 (h P τ η hP hτ hτ1 hη hη1)).2
  have h2 : bavg η P (fun q => ind (gsq q < a)) ≤ bavg η P (fun q => testNorm a q) :=
    bavg_mono hη.le hη1.le P fun q => by
      obtain ⟨e1, -, e2, -⟩ := testNorm_events q a ha
      exact ind_le e1 fun hq => (e2 hq.le).ge
  have h3 : ∫ z, testNorm a (gslice η z P) ∂gauss (Fin n) ≤
      (gauss (Fin n)).real {z | gsq (gslice η z P) ≤ 2 * a} :=
    integral_le_real _ (fun z => (testNorm_events _ a ha).2.1) fun z hz => by
      by_contra hc
      exact hz ((testNorm_events _ a ha).2.2.2 (not_le.1 hc).le)
  have hsq : 1 ≤ gsq P := by
    have := hP.var; unfold gvar at this; linarith [sq_nonneg (gmean P)]
  have h4 := hs P hP.degree hsq η a hη hη1 ha
  linarith

theorem small_ratio_of : SmallRatio := by
  intro d hd
  obtain ⟨C, hC, hs⟩ := bounded_ratio d
  refine ⟨2 * C, by positivity, fun a k ha hk => ?_⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨K, hK, h⟩ := hT d hd _ (testRatio_admissible d ha hk0)
  refine ⟨K, hK, fun {n} P τ η hP hτ hτ1 hη hη1 => ?_⟩
  have h1 := (abs_le.1 (h P τ η hP hτ hτ1 hη hη1)).2
  have h2 : bavg η P (fun q => ind (a ≤ gsq q ∧ gmean q ^ 2 ≤ k ^ 2 * gvar q)) ≤
      bavg η P (fun q => testRatio a k q) :=
    bavg_mono hη.le hη1.le P fun q => by
      obtain ⟨e1, -, e2, -⟩ := testRatio_events q a k ha hk0
      exact ind_le e1 fun hq => (e2 hq.1 hq.2).ge
  have h3 : ∫ z, testRatio a k (gslice η z P) ∂gauss (Fin n) ≤ (gauss (Fin n)).real
      {z | gmean (gslice η z P) ^ 2 ≤ (2 * k) ^ 2 * gvar (gslice η z P)} :=
    integral_le_real _ (fun z => (testRatio_events _ a k ha hk0).2.1) fun z hz =>
      ((testRatio_events _ a k ha hk0).2.2.2 hz).le
  have h4 := hs (Fin n) P η (2 * k) hP.degree (regular_ne hP) hη hη1 (by linarith)
  have e : C * (2 * k) * √η = 2 * C * k * √η := by ring
  linarith

theorem not_planar_of : NotPlanar := by
  intro d hd a k δ ha hk hδ
  obtain ⟨K, hK, h⟩ := hT d hd _ (testPlanar_admissible d ha hk hδ)
  refine ⟨K, hK, fun {n} P τ η hP hτ hτ1 hη hη1 => ?_⟩
  have h1 := (abs_le.1 (h P τ η hP hτ hτ1 hη hη1)).2
  have h2 : bavg η P (fun q => ind (a ≤ gsq q ∧ gmean q ^ 2 ≤ k ^ 2 * gvar q ∧ ¬ Planar δ q)) ≤
      bavg η P (fun q => testPlanar a k δ q) :=
    bavg_mono hη.le hη1.le P fun q => by
      obtain ⟨e1, -, e2, -⟩ := testPlanar_events q a k δ ha hk hδ
      exact ind_le e1 fun hq => (e2 hq.1 hq.2.1 hq.2.2).ge
  have h3 : ∫ z, testPlanar a k δ (gslice η z P) ∂gauss (Fin n) ≤ (gauss (Fin n)).real
      {z | ¬ Planar (δ / 2) (gslice η z P)} :=
    integral_le_real _ (fun z => (testPlanar_events _ a k δ ha hk hδ).2.1) fun z hz =>
      (testPlanar_events _ a k δ ha hk hδ).2.2.2 hz
  linarith

theorem score_bound_of : ScoreBound := by
  intro d hd a β θ ℓ ha hθ hθ1 hℓ
  obtain ⟨K, hK, h⟩ := hT d hd _ (testScore_admissible d β ha hθ hℓ)
  refine ⟨K, hK, fun {n} P τ η hP hτ hτ1 hη hη1 => ?_⟩
  have h1 := (abs_le.1 (h P τ η hP hτ hτ1 hη hη1)).2
  have h2 : bavg η P (fun q => ind (a ≤ gsq q) * score β θ ℓ q) ≤
      bavg η P (fun q => testScore a β θ ℓ q) :=
    bavg_mono hη.le hη1.le P fun q => by
      obtain ⟨e1, -, e2⟩ := testScore_events q a β θ ℓ ha hθ hℓ
      by_cases hq : a ≤ gsq q
      · rw [ind_of hq, one_mul]; exact e2 hq
      · rw [ind_not hq, zero_mul]; exact e1
  obtain ⟨hi, hb⟩ := rate_slice d P hP.degree β η θ hη hη1 hθ hθ1
  have h3 : ∫ z, testScore a β θ ℓ (gslice η z P) ∂gauss (Fin n) ≤
      ∫ z, rate β θ (gslice η z P) ∂gauss (Fin n) := by
    by_cases hF : Integrable (fun z => testScore a β θ ℓ (gslice η z P)) (gauss (Fin n))
    · exact integral_mono hF hi fun z => (testScore_events _ a β θ ℓ ha hθ hℓ).2.1
    · rw [integral_undef hF]; exact integral_nonneg fun z => rate_nonneg hθ β _
  linarith
end

theorem large_influence_of (hI : SliceInfluences) : LargeInfluence := by
  intro d hd
  obtain ⟨K, hK, h⟩ := hI d hd
  refine ⟨K, hK, fun {n} P a τ' τ η ha hτ' hP hτ hτ1 hη hη1 => ?_⟩
  have hc : 0 < (τ' * a) ^ 2 := by positivity
  refine le_trans (bavg_mono hη.le hη1.le P (G := fun q =>
    (∑ i, gsq (MvPolynomial.pderiv i q) ^ 2) / (τ' * a) ^ 2) fun q => ?_) ?_
  · refine ind_le (by positivity) fun ⟨h1, i, h2⟩ => (one_le_div hc).2 ?_
    have h3 : τ' * a ≤ gsq (MvPolynomial.pderiv i q) :=
      (mul_le_mul_of_nonneg_left h1 hτ'.le).trans h2.le
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans (single_le_sum
      (f := fun i => gsq (MvPolynomial.pderiv i q) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  · rw [bavg_div]
    exact div_le_div_of_nonneg_right (h P τ η hP hτ hτ1 hη hη1) hc.le

#print axioms small_norm_of
#print axioms small_ratio_of
#print axioms not_planar_of
#print axioms score_bound_of
#print axioms large_influence_of
end
end Sharp
