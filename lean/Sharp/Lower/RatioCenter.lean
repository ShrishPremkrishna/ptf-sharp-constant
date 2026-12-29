import Sharp.Lower.SliceBasic

/-! §4.1, the step at a resampled center. With a definite probability the mean of a thin
slice of a nonconstant polynomial dominates its standard deviation. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Total variance minus the variance of the slice mean. -/
theorem mean_loss (D : ℕ) (F : MvPolynomial ι ℝ) (hF : F.totalDegree ≤ D) {ℓ : ℝ}
    (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) :
    gsq F - gsq (noiseP D √(1 - ℓ) F) ≤ D * ℓ * gvar F := by
  have hz : gsq (level 0 F) = gmean F ^ 2 := by
    rw [level_zero F]; simp [gsq, gmean]
  have hv : gvar F = ∑ l ∈ range (D + 1), (gsq (level l F) - if l = 0 then gmean F ^ 2 else 0) := by
    rw [sum_sub_distrib, sum_ite_eq' (range (D + 1)) 0, if_pos (mem_range.2 (Nat.succ_pos D)),
      ← hermite_norm D F hF]
    rfl
  rw [gsq_noiseP, Real.sq_sqrt (by linarith)]
  conv_lhs => rw [hermite_norm D F hF]
  rw [← sum_sub_distrib, hv, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hg : 0 ≤ gsq (level l F) := integral_nonneg fun _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · rw [if_pos rfl, hz]; simp
  · rw [if_neg hpos.ne', sub_zero]
    have h2 := one_add_mul_le_pow (show (-2:ℝ) ≤ -ℓ by linarith) l
    have hl' : (l : ℝ) ≤ D := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
    have h3 : (l : ℝ) * ℓ ≤ D * ℓ := mul_le_mul_of_nonneg_right hl' h0
    have h4 : 1 - (1 - ℓ) ^ l ≤ D * ℓ := by
      rw [show 1 + -ℓ = 1 - ℓ by ring] at h2; linarith
    calc _ = (1 - (1 - ℓ) ^ l) * gsq (level l F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hg

theorem ratio_center (D : ℕ) (F : MvPolynomial ι ℝ) (hF : F.totalDegree ≤ D) (hV : gvar F ≠ 0)
    {ℓ k : ℝ} (h0 : 0 < ℓ) (hk : 1 ≤ k) (h1 : ℓ * (64 * (D + 1) * 9 ^ D * k ^ 2) ≤ 1) :
    1 / (8 * 9 ^ D) ≤ (gauss ι).real
      {g | k ^ 2 * gvar (gslice ℓ g F) < gmean (gslice ℓ g F) ^ 2} := by
  set ν := gauss ι
  set V := gvar F
  have hVp : 0 < V := lt_of_le_of_ne (gvar_nonneg F) (Ne.symm hV)
  have h9 : (1:ℝ) ≤ 9 ^ D := one_le_pow₀ (by norm_num)
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
  -- the size of `ℓ`
  have hsm : ℓ * (64 * (D + 1)) * k ^ 2 * 9 ^ D ≤ 1 := by linarith
  have hs1 : ℓ * (64 * (D + 1)) ≤ 1 := by
    have a1 : ℓ * (64 * (D + 1)) ≤ ℓ * (64 * (D + 1)) * (k ^ 2 * 9 ^ D) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hk2 h9)
    linarith
  have hl1 : ℓ ≤ 1 := by nlinarith
  have hDl : D * ℓ ≤ 1 / 2 := by nlinarith
  set Q := noiseP D √(1 - ℓ) F
  have hm : ∀ g, gmean (gslice ℓ g F) = MvPolynomial.eval g Q := gmean_gslice D F hF h0.le hl1
  have hloss := mean_loss D F hF h0.le hl1
  have hFV : V ≤ gsq F := by
    have : V = gsq F - gmean F ^ 2 := rfl
    linarith [sq_nonneg (gmean F)]
  have hQ : V / 2 ≤ gsq Q := by
    have := mul_le_mul_of_nonneg_right hDl hVp.le
    linarith
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h] at hQ; simp [gsq] at hQ; linarith
  -- a large mean
  have hA := gauss_lower_tail D Q (noiseP_degree D _ F) hQ0
  have hA' : 1 / (4 * 9 ^ D) ≤ ν.real {x | gnorm Q / 2 ≤ |MvPolynomial.eval x Q|} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hA
  -- a small variance
  have hi1 : Integrable (fun g => gsq (gslice ℓ g F)) ν := by
    simp_rw [gsq_gslice D F hF h0.le hl1]; exact integrable_poly _
  have hi2 : Integrable (fun g => gmean (gslice ℓ g F) ^ 2) ν := by
    simp_rw [hm]; exact integrable_eval_sq Q
  have hW : ∫ g, gvar (gslice ℓ g F) ∂ν ≤ D * ℓ * V := by
    unfold gvar
    rw [integral_sub hi1 hi2, integral_gsq_gslice F h0.le hl1]
    simp_rw [hm]
    exact hloss
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Filter.Eventually.of_forall fun g => gvar_nonneg (gslice ℓ g F)) (hi1.sub hi2)
    (V / (8 * k ^ 2))
  have hB : ν.real {g | V / (8 * k ^ 2) ≤ gvar (gslice ℓ g F)} ≤ 1 / (8 * 9 ^ D) := by
    have a1 : V / (8 * k ^ 2) * ν.real {g | V / (8 * k ^ 2) ≤ gvar (gslice ℓ g F)} ≤ D * ℓ * V :=
      hmk.trans hW
    have a2 : D * ℓ * V ≤ V / (8 * k ^ 2) * (1 / (8 * 9 ^ D)) := by
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      have : D * ℓ * (8 * k ^ 2 * (8 * 9 ^ D)) ≤ 1 := by
        have a3 : 0 ≤ ℓ * 64 * k ^ 2 * 9 ^ D := by positivity
        linarith
      calc D * ℓ * V * (8 * k ^ 2 * (8 * 9 ^ D)) = V * (D * ℓ * (8 * k ^ 2 * (8 * 9 ^ D))) := by ring
        _ ≤ V * 1 := mul_le_mul_of_nonneg_left this hVp.le
        _ = V := mul_one V
    exact le_of_mul_le_mul_left (a1.trans a2) (by positivity)
  -- one of the two exceptional events, or the claim
  have hsub : {x | gnorm Q / 2 ≤ |MvPolynomial.eval x Q|} ⊆
      {g | k ^ 2 * gvar (gslice ℓ g F) < gmean (gslice ℓ g F) ^ 2} ∪
        {g | V / (8 * k ^ 2) ≤ gvar (gslice ℓ g F)} := by
    intro g hg
    by_cases hb : V / (8 * k ^ 2) ≤ gvar (gslice ℓ g F)
    · exact Or.inr hb
    · refine Or.inl ?_
      have b1 := (lt_div_iff₀ (by positivity)).1 (not_le.1 hb)
      have b2 : gnorm Q / 2 ≤ |MvPolynomial.eval g Q| := hg
      have b3 := pow_le_pow_left₀ (by have := (gnorm_pos hQ0).le; positivity) b2 2
      have b4 : gnorm Q ^ 2 = gsq Q := gnorm_sq Q
      rw [sq_abs, div_pow, b4] at b3
      show k ^ 2 * gvar (gslice ℓ g F) < gmean (gslice ℓ g F) ^ 2
      rw [hm]
      linarith
  have h5 := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
  have h6 : (1:ℝ) / (4 * 9 ^ D) = 1 / (8 * 9 ^ D) + 1 / (8 * 9 ^ D) := by field_simp; norm_num
  linarith

end
end Sharp
