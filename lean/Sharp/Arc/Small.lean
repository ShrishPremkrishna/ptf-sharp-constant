import Sharp.Arc.Rotation
import Sharp.Arc.Subst
import Sharp.Lower.GaussNull
import Sharp.Lower.GaussPoly
import Sharp.Lower.GaussFourth

/-! Lemma 1.4 without hypotheses: small values of Gaussian polynomials. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type} [Fintype ι]

theorem gauss_fourth_gnorm (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    ∫ x, MvPolynomial.eval x Q ^ 4 ∂gauss ι ≤ 9 ^ D * gnorm Q ^ 4 := by
  classical
  have h := gauss_fourth_moment (ι := ι) D Q hQ
  have h2 : gsq Q = gnorm Q ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  rwa [h2, ← pow_mul] at h

theorem gnorm_sq (Q : MvPolynomial ι ℝ) : gnorm Q ^ 2 = ∫ x, MvPolynomial.eval x Q ^ 2 ∂gauss ι :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [Fintype ι] in
theorem eval_sq_eq (Q : MvPolynomial ι ℝ) : (fun x : ι → ℝ => MvPolynomial.eval x Q ^ 2) =
    fun x => MvPolynomial.eval x (Q ^ 2) :=
  funext fun x => (map_pow (MvPolynomial.eval x) Q 2).symm

theorem integrable_eval_sq (Q : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x Q ^ 2) (gauss ι) := by
  classical
  rw [eval_sq_eq]
  exact integrable_poly (Q ^ 2)

theorem gnorm_pos {Q : MvPolynomial ι ℝ} (hQ : Q ≠ 0) : 0 < gnorm Q := by
  classical
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  have h1 : ∫ x, MvPolynomial.eval x Q ^ 2 ∂gauss ι = 0 := by rw [← gnorm_sq, ← h]; norm_num
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (integrable_eval_sq Q)).1 h1
  have h3 := gauss_polyNull (ι := ι) Q hQ
  have h4 : ∀ᵐ x ∂gauss ι, MvPolynomial.eval x Q ≠ 0 := by
    rw [ae_iff]; simpa using h3
  obtain ⟨x, hx, hx'⟩ := (h2.and h4).exists
  exact hx' (by simpa using hx)

/-- A fixed fraction of the space has values at least half the norm. -/
theorem gauss_lower_tail (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) (h0 : Q ≠ 0) :
    ENNReal.ofReal (1 / (4 * 9 ^ D)) ≤ gauss ι {x | gnorm Q / 2 ≤ |MvPolynomial.eval x Q|} := by
  classical
  have hN := gnorm_pos h0
  have hL : MemLp (fun x => MvPolynomial.eval x Q ^ 2) 2 (gauss ι) := by
    rw [eval_sq_eq]
    exact gauss_polyMemLp (ι := ι) (Q ^ 2) 2 (by simp)
  have h := lower_tail (gauss ι) (fun x => MvPolynomial.eval x Q ^ 2) (fun x => sq_nonneg _) hL
  have h4 := gauss_fourth_gnorm D Q hQ
  simp only [← pow_mul, ← gnorm_sq] at h
  norm_num at h
  set p := (gauss ι).real {x | gnorm Q ^ 2 / 2 ≤ MvPolynomial.eval x Q ^ 2}
  have hp : 0 ≤ p := measureReal_nonneg
  have h5 : gnorm Q ^ 4 ≤ 4 * (9 ^ D * gnorm Q ^ 4) * p :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hp)
  have h6 : 1 / (4 * 9 ^ D) ≤ p := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : 0 < gnorm Q ^ 4 := by positivity
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) h7]
  refine (ENNReal.ofReal_le_ofReal h6).trans ?_
  rw [ofReal_measureReal]
  refine measure_mono fun x hx => ?_
  have h8 : (gnorm Q / 2) ^ 2 ≤ MvPolynomial.eval x Q ^ 2 := by
    refine le_trans ?_ (show gnorm Q ^ 2 / 2 ≤ _ from hx)
    nlinarith [sq_nonneg (gnorm Q)]
  exact (le_abs_self _).trans (sq_le_sq.1 h8)

/-- Lemma 1.4. -/
theorem gauss_small_values (D : ℕ) (hD : 1 ≤ D) : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type} [Fintype ι] (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D → Q ≠ 0 → ∀ u : ℝ, 0 ≤ u →
      (gauss ι).real {x | |MvPolynomial.eval x Q| ≤ u * gnorm Q} ≤ K * u ^ (1 / (2 * D : ℝ)) := by
  obtain ⟨K, hK, hmain⟩ := small_values D hD
  have he : (0 : ℝ) ≤ 1 / (2 * D : ℝ) := by positivity
  refine ⟨K * (4 * 9 ^ D) * 2 ^ (1 / (2 * D : ℝ)), by positivity, fun {ι} _ Q hQ h0 u hu => ?_⟩
  have hN := gnorm_pos h0
  have h := hmain (gauss ι) measurePreserving_rot_gauss Q hQ (gnorm Q / 2) (1 / (4 * 9 ^ D))
    (u * gnorm Q) (by positivity) (by positivity) (by positivity) (gauss_lower_tail D Q hQ h0)
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (le_of_eq ?_)
  rw [show u * gnorm Q / (gnorm Q / 2) = 2 * u by field_simp, Real.mul_rpow (by norm_num) hu]
  field_simp

end
end Sharp
