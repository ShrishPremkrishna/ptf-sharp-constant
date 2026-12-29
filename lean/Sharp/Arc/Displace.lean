import Sharp.Arc.Phase
import Sharp.Arc.Match
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Lemma 5.3: a small imaginary displacement turns multiplicities into sign changes. -/
namespace Sharp
open Polynomial Set MeasureTheory ProbabilityTheory
noncomputable section

theorem eval_displaced (h : ℝ[X]) (β y x : ℝ) : (displaced h β y).eval x =
    ((h.map (algebraMap ℝ ℂ)).eval
      ((Real.sqrt (1 + β ^ 2) * x : ℝ) + Complex.I * (β * y : ℝ))).re := by
  have hq : ∀ q : ℂ[X], (∑ k ∈ Finset.range (q.natDegree + 1),
      monomial k (q.coeff k).re : ℝ[X]).eval x = (q.eval (x : ℂ)).re := by
    intro q
    rw [eval_finsetSum, eval_eq_sum_range, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [displaced]
  simp only [hq, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  push_cast
  rfl

theorem eval_displaced_line (h : ℝ[X]) (β y x : ℝ) : (displaced h β y).eval x =
    (lineEval h |β * y| (Real.sqrt (1 + β ^ 2) * x)).re := by
  rw [eval_displaced, lineEval]
  rcases abs_cases (β * y) with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1, mul_comm Complex.I]
  · rw [h1]
    have h2 : ∀ z : ℂ, ((h.map (algebraMap ℝ ℂ)).eval ((starRingEnd ℂ) z)) =
        (starRingEnd ℂ) ((h.map (algebraMap ℝ ℂ)).eval z) := fun z => by
      rw [eval_map_algebraMap, eval_map_algebraMap, aeval_conj]
    have h3 : (((Real.sqrt (1 + β ^ 2) * x : ℝ) : ℂ) + (-(β * y) : ℝ) * Complex.I) =
        (starRingEnd ℂ) (((Real.sqrt (1 + β ^ 2) * x : ℝ) : ℂ) + Complex.I * (β * y : ℝ)) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [h3, h2, Complex.conj_re]

theorem one_le_alpha (β : ℝ) : 1 ≤ Real.sqrt (1 + β ^ 2) :=
  Real.one_le_sqrt.2 (by linarith [sq_nonneg β])

/-- Lemma 5.3 before integration. -/
theorem displacement_pointwise (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ[X], h ≠ 0 →
    h.natDegree ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ B : Finset ℝ, ∀ y : ℝ, y ∉ B → |y| * (100 * (d + 1) * Real.sqrt β) ≤ 1 →
      nSum h - K * Real.sqrt β ≤ zSum (displaced h β y) := by
  classical
  refine ⟨2 * (d + 1) * (d + 1), by positivity, fun h hh hd β hβ hβ1 => ?_⟩
  obtain ⟨K, B, hK, hrK, hB⟩ := exists_phase h hh
  refine ⟨insert 0 (B.image (fun s => s / β) ∪ B.image (fun s => -(s / β))), fun y hy hyβ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
    not_and] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  set R := Real.sqrt β
  have hR : 0 < R := Real.sqrt_pos.2 hβ
  have hRsq : R * R = β := Real.mul_self_sqrt hβ.le
  set s := |β * y|
  set α := Real.sqrt (1 + β ^ 2)
  have hα : 1 ≤ α := one_le_alpha β
  have hα0 : 0 < α := by linarith
  have hs : 0 < s := abs_pos.2 (mul_ne_zero hβ.ne' hy0)
  have hsB : s ∉ B := fun hmem => by
    rcases abs_cases (β * y) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hy1 s hmem (by simp only [s, h1]; field_simp)
    · exact hy2 s hmem (by simp only [s, h1]; field_simp)
  obtain ⟨A, ρ, c, n, hA, hρ, hc, he, hn, hr⟩ := hB s hs hsB
  have hd' : (h.natDegree : ℝ) ≤ d := by exact_mod_cast hd
  have hKd : (K.card : ℝ) ≤ d := by exact_mod_cast hK.trans hd
  have hsR : h.natDegree * (s / R) ≤ 1 / 2 := by
    have h1 : s = R * (R * |y|) := by
      simp only [s]; rw [abs_mul, abs_of_pos hβ, ← hRsq]; ring
    have h2 : s / R = R * |y| := by rw [h1]; field_simp
    rw [h2]
    have h3 : 0 ≤ R * |y| := by positivity
    have h4 := mul_le_mul_of_nonneg_right hd' h3
    nlinarith
  have heval : ∀ x, (displaced h β y).eval x = c * ρ (α * x) * Real.cos (A (α * x)) := by
    intro x
    rw [eval_displaced_line, he, Complex.re_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have hclose : ∀ r t, |r - α * t| ≤ 2 * R * d → gphi r ≤ gphi t + 2 * R * d := by
    intro r t hrt
    have h1 := gphi_lipschitz.dist_le_mul r (α * t)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
    have h2 : gphi (α * t) ≤ gphi t := gphi_le_of_abs_le (by
      rw [abs_mul, abs_of_pos hα0]
      nlinarith [abs_nonneg t])
    linarith [(abs_le.1 (h1.trans hrt)).2]
  have hpi := Real.two_le_pi
  have hsum := sum_le_of_clusters h.roots K hrK (L := 2 * R * d) (ε := 2 * R * d) hR
    (mul_le_mul_of_nonneg_left hKd (by positivity)) (changeZeros (displaced h β y))
    (fun t => α * t) gphi gphi_nonneg (fun a ha b hb hab => ?_) hclose
  · have hcard : (Multiset.card h.roots : ℝ) ≤ d := by
      exact_mod_cast (card_roots' h).trans hd
    have h1 : (Multiset.card h.roots : ℝ) * (2 * R * d) ≤ d * (2 * R * d) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : (d : ℝ) * (2 * R * d) ≤ 2 * (d + 1) * (d + 1) * R := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hR.le]
    rw [nSum, zSum]
    linarith
  · have h1 := (hn R hR a ha).trans hsR
    have h2 := (hn R hR b hb).trans hsR
    have h3 := hr a b hab
    have hm : ((n a - n b).toNat : ℤ) = n a - n b := Int.toNat_of_nonneg (by omega)
    obtain ⟨S, hS, hScard, hSab⟩ := exists_many (displaced h β y) (fun x => A (α * x))
      (fun x => ρ (α * x)) c (hA.comp (by fun_prop)) (fun x => hρ _) hc heval (n a - n b).toNat
      (a / α) (b / α) (n a) (div_lt_div_of_pos_right hab hα0)
      (by rw [mul_div_cancel₀ _ hα0.ne']; linarith)
      (by
        rw [mul_div_cancel₀ _ hα0.ne', hm, sub_sub_cancel]
        linarith)
    have h4 : S ⊆ (changeZeros (displaced h β y)).filter fun t => a < α * t ∧ α * t < b := by
      intro t ht
      obtain ⟨h5, h6⟩ := hSab t ht
      rw [div_lt_iff₀ hα0] at h5
      rw [lt_div_iff₀ hα0] at h6
      exact Finset.mem_filter.2 ⟨hS ht, by linarith, by linarith⟩
    have h5 := Finset.card_le_card h4
    omega

theorem continuous_eval_displaced (h : ℝ[X]) (β x : ℝ) :
    Continuous fun y => (displaced h β y).eval x := by
  simp only [eval_displaced]
  exact Complex.continuous_re.comp ((h.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop))

theorem lowerSemicontinuous_displaced (h : ℝ[X]) (β : ℝ) :
    LowerSemicontinuous fun y => zSum (displaced h β y) :=
  lowerSemicontinuous_zSum _ (continuous_eval_displaced h β)

theorem natDegree_displaced_le (h : ℝ[X]) (β y : ℝ) :
    (displaced h β y).natDegree ≤ h.natDegree := by
  rw [displaced]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_monomial_le _).trans ?_
  refine (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (natDegree_comp_le.trans ?_)
  rw [natDegree_map]
  refine (Nat.mul_le_mul_left _ (?_ : _ ≤ 1)).trans (mul_one _).le
  exact (natDegree_add_C).le.trans ((natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem zSum_le (H : ℝ[X]) : zSum H ≤ H.natDegree := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => gphi_le_one x).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' H))

theorem nSum_le (h : ℝ[X]) : nSum h ≤ h.natDegree := by
  refine (Multiset.sum_le_card_nsmul (h.roots.map gphi) 1 fun y hy => ?_).trans ?_
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact gphi_le_one x
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast card_roots' h

theorem integrable_zSum_displaced (h : ℝ[X]) (β : ℝ) :
    Integrable (fun y => zSum (displaced h β y)) (gaussianReal 0 1) := by
  refine Integrable.of_bound (lowerSemicontinuous_displaced h β).measurable.aestronglyMeasurable
    (h.natDegree : ℝ) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zSum_nonneg _)]
  exact (zSum_le _).trans (by exact_mod_cast natDegree_displaced_le h β y)

/-- Lemma 5.3. -/
theorem displacement (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ[X], h ≠ 0 →
    h.natDegree ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 →
      Integrable (fun y => zSum (displaced h β y)) (gaussianReal 0 1) ∧
      nSum h - K * Real.sqrt β ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1 := by
  obtain ⟨K, hK, hmain⟩ := displacement_pointwise d
  refine ⟨K + d * (100 * (d + 1)) ^ 2, by positivity, fun h hh hd β hβ hβ1 =>
    ⟨integrable_zSum_displaced h β, ?_⟩⟩
  obtain ⟨B, hB⟩ := hmain h hh hd β hβ hβ1
  set R := Real.sqrt β
  have hR : 0 < R := Real.sqrt_pos.2 hβ
  have hR1 : R ≤ 1 := Real.sqrt_le_one.2 hβ1
  set M : ℝ := 100 * (d + 1) * R
  have hM : 0 < M := by positivity
  have hsqi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hsq : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h1
    simpa using h1
  have hae : ∀ᵐ y ∂gaussianReal 0 1,
      nSum h - K * R - d * M ^ 2 * y ^ 2 ≤ zSum (displaced h β y) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hnull : gaussianReal 0 1 (B : Set ℝ) = 0 := B.finite_toSet.measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    by_cases h1 : |y| * M ≤ 1
    · have := hB y hy h1
      have h2 : 0 ≤ d * M ^ 2 * y ^ 2 := by positivity
      linarith
    · have h2 : 1 ≤ (|y| * M) ^ 2 := one_le_pow₀ (not_le.1 h1).le
      rw [mul_pow, sq_abs] at h2
      have h3 := (nSum_le h).trans (Nat.cast_le.2 hd)
      have h4 : (d : ℝ) * 1 ≤ d * (y ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 0 < K * R := by positivity
      linarith [zSum_nonneg (displaced h β y)]
  have hint := integral_mono_ae (((integrable_const (nSum h - K * R)).sub
    (hsqi.const_mul (d * M ^ 2)))) (integrable_zSum_displaced h β) hae
  have h1 : ∫ y : ℝ, ((nSum h - K * R) - d * M ^ 2 * y ^ 2) ∂gaussianReal 0 1 =
      nSum h - K * R - d * M ^ 2 := by
    rw [integral_sub (integrable_const _) (hsqi.const_mul _), integral_const_mul, hsq]
    simp
  have h2 : (d : ℝ) * M ^ 2 ≤ d * (100 * (d + 1)) ^ 2 * R := by
    have : M ^ 2 = (100 * (d + 1)) ^ 2 * (R * R) := by simp only [M]; ring
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    nlinarith
  have h3 : nSum h - K * R - d * M ^ 2 ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1 :=
    h1 ▸ hint
  linarith

end
end Sharp
