import Sharp.Lower.TestsLines
import Sharp.Lower.TestsMore

/-! Tests in §7.3, values of the four tests. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type} [Fintype ι]

theorem cut_mono_scale {s t x : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : cut (s * x) ≤ cut (t * x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [cut_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx)]; exact cut_nonneg _
  · exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_right h hx.le)

theorem psi_mono_scale {ℓ ℓ' g r : ℝ} (h0 : 0 ≤ 1 / (g * ℓ)) (h : 1 / (g * ℓ) ≤ 1 / (r * ℓ'))
    (x y : ℝ) : psi ℓ (x / g) (y / g) ≤ psi ℓ' (x / r) (y / r) := by
  have e : ∀ (z q m : ℝ), z / q / m = 1 / (q * m) * z := fun z q m => by
    rw [div_div]; ring
  have e' : ∀ (z q m : ℝ), -(z / q) / m = 1 / (q * m) * (-z) := fun z q m => by
    rw [← neg_div, div_div]; ring
  unfold psi
  simp only [e, e']
  exact add_le_add
    (mul_le_mul (cut_mono_scale h0 h) (cut_mono_scale h0 h) (cut_nonneg _) (cut_nonneg _))
    (mul_le_mul (cut_mono_scale h0 h) (cut_mono_scale h0 h) (cut_nonneg _) (cut_nonneg _))

theorem pos_of_cut_ne {x : ℝ} (h : cut x ≠ 0) : 0 < x := by
  by_contra hx; exact h (cut_of_nonpos (not_lt.1 hx))

theorem testNorm_events : TestsSpec.NormEvents := by
  intro ι _ P a ha
  have hu := gsq_nonneg P
  have hw : 0 < gsq P + a := by linarith
  unfold testNorm
  refine ⟨by linarith [cut_le_one (3 * ((gsq P - a) / (gsq P + a)))],
    by linarith [cut_nonneg (3 * ((gsq P - a) / (gsq P + a)))], fun h => ?_, fun h => ?_⟩
  · rw [cut_of_nonpos, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
  · rw [cut_of_one_le, sub_self]
    rw [← mul_div_assoc, one_le_div hw]; linarith

theorem testRatio_events : TestsSpec.RatioEvents := by
  intro ι _ P a k ha hk
  have hu := gsq_nonneg P
  have hw : 0 < gsq P + a := by linarith
  have hk2 : 0 < k ^ 2 := by positivity
  have hV : gmean P ^ 2 = gsq P - gvar P := by unfold gvar; ring
  unfold testRatio
  refine ⟨cut_nonneg _, cut_le_one _, fun h1 h2 => cut_of_one_le ?_, fun h => ?_⟩
  · rw [hV] at h2
    have h3 : gsq P ≤ (1 + k ^ 2) * gvar P := by linarith
    rw [div_mul_div_comm, one_le_div (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + 4 * k ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h1 hk2.le
    nlinarith
  · have h1 := pos_of_cut_ne h
    have h2 : 0 < ((1 + 4 * k ^ 2) * gvar P - gsq P) / (gsq P + a) :=
      (mul_pos_iff_of_pos_left (by positivity)).1 h1
    have h3 := (div_pos_iff_of_pos_right hw).1 h2
    rw [hV]; nlinarith

theorem testPlanar_events : TestsSpec.PlanarEvents := by
  intro ι _ P a K δ ha hK hδ
  classical
  have hu := gsq_nonneg P
  have hw : 0 < gsq P + a := by linarith
  have hV : gmean P ^ 2 = gsq P - gvar P := by unfold gvar; ring
  have hT : gvar P ≤ genergy P := (trace_bounds _ P le_rfl).1
  unfold testPlanar
  refine ⟨cut_nonneg _, cut_le_one _, fun h1 h2 h3 => cut_of_one_le ?_, fun h => ?_⟩
  · rw [hV] at h2
    have h4 : gsq P ≤ (1 + K ^ 2) * genergy P := by nlinarith [sq_nonneg K]
    have h5 : gramSq P < (1 - δ) * genergy P ^ 2 := not_le.1 h3
    have h6 := pow_le_pow_left₀ hu h4 2
    have h7 : (gsq P + a) ^ 2 ≤ (2 * gsq P) ^ 2 := pow_le_pow_left₀ hw.le (by linarith) 2
    rw [div_mul_div_comm, one_le_div (by positivity)]
    have h8 : δ / 2 * genergy P ^ 2 ≤ (1 - δ / 2) * genergy P ^ 2 - gramSq P := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 * (1 + K ^ 2) ^ 2)
    have h10 := mul_le_mul_of_nonneg_left h7 hδ.le
    have h11 := mul_le_mul_of_nonneg_left h6 hδ.le
    refine le_trans (le_trans h10 ?_) h9
    rw [mul_pow] at h11 ⊢
    linarith
  · have h1 := pos_of_cut_ne h
    have h2 := (mul_pos_iff_of_pos_left (by positivity)).1 h1
    have h3 := (div_pos_iff_of_pos_right (by positivity)).1 h2
    exact not_le.2 (show gramSq P < (1 - δ / 2) * genergy P ^ 2 by linarith)

theorem testScore_events : TestsSpec.ScoreEvents := by
  intro ι _ P a β θ ℓ ha hθ hℓ
  have hu := gsq_nonneg P
  have hc := mul_pos hθ cstar_pos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hl : 0 < ℓ / Real.sqrt 2 := by positivity
  refine ⟨div_nonneg (integral_nonneg fun _ => psi_nonneg _ _ _) hc.le, ?_, fun h => ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hc.le
    rw [← integral_indicator_one (measurableSet_rate β θ P)]
    refine integral_mono (integrable_psi hl _ _ _ _)
      ((integrable_const (1 : ℝ)).indicator (measurableSet_rate β θ P)) fun p => ?_
    exact psi_le_indicator hl _ _ _
  · refine div_le_div_of_nonneg_right ?_ hc.le
    refine integral_mono (integrable_psi hℓ _ _ _ _) (integrable_psi hl _ _ _ _) fun p => ?_
    have hg : 0 < gnorm P := Real.sqrt_pos.2 (show 0 < gsq P by linarith)
    refine psi_mono_scale (by positivity) ?_ _ _
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : Real.sqrt (gsq P + a) ≤ Real.sqrt 2 * gnorm P := by
      rw [show gnorm P = Real.sqrt (gsq P) from rfl, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt (gsq P + a) * (ℓ / Real.sqrt 2)
        ≤ Real.sqrt 2 * gnorm P * (ℓ / Real.sqrt 2) := mul_le_mul_of_nonneg_right h1 hl.le
      _ = gnorm P * ℓ := by field_simp

theorem test_bound : TestsSpec.TestBound := by
  intro ι _ P a k K δ β θ ℓ
  have hcut : ∀ x, |cut x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (cut_nonneg x)]; exact cut_le_one x
  refine ⟨?_, hcut _, hcut _, fun hθ hℓ => ?_⟩
  · unfold testNorm; rw [one_sub_cut]; exact hcut _
  · have hc := mul_pos hθ cstar_pos
    have hl : 0 < ℓ / Real.sqrt 2 := by positivity
    have : IsProbabilityMeasure (gauss3 ι) := by unfold gauss3; infer_instance
    unfold testScore
    rw [abs_div, abs_of_pos hc]
    refine div_le_div_of_nonneg_right ?_ hc.le
    rw [abs_of_nonneg (integral_nonneg fun _ => psi_nonneg _ _ _)]
    refine (integral_mono (integrable_psi hl β θ _ P) (integrable_const (1 : ℝ))
      fun p => psi_le_one hl _ _).trans (le_of_eq (by simp))

end
end Sharp
