import Sharp.Lower.SliceStatements
import Sharp.Arc.Subst
import Sharp.Arc.Small
import Sharp.Lower.HermiteSubst

/-! Mean and second moment of a slice as polynomials in its center, and slices of slices. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem poly_ext {P Q : MvPolynomial ι ℝ}
    (h : ∀ x : ι → ℝ, MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q := by
  by_contra hne
  have h1 := gnorm_pos (sub_ne_zero.2 hne)
  have h2 := gnorm_sq (P - Q)
  simp only [map_sub, h, sub_self] at h2
  norm_num at h2
  exact h1.ne' h2

/-- Noise with multiplier `c ^ l` on level `l`. -/
def noiseP (D : ℕ) (c : ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ l ∈ range (D + 1), c ^ l • level l P

theorem noiseP_degree (D : ℕ) (c : ℝ) (P : MvPolynomial ι ℝ) : (noiseP D c P).totalDegree ≤ D := by
  unfold noiseP
  refine MvPolynomial.totalDegree_finsetSum_le fun l hl => ?_
  have := mem_range.1 hl
  exact (MvPolynomial.totalDegree_smul_le _ _).trans ((level_degree l P).trans (by omega))

theorem eval_noiseP (D : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) (z : ι → ℝ) : MvPolynomial.eval z (noiseP D c P) =
      ∫ y, MvPolynomial.eval (c • z + s • y) P ∂gauss ι := by
  rw [hermite_noise D P hP c s h z]
  simp [noiseP, map_sum, MvPolynomial.smul_eval]

theorem slice_sq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : √(1 - η) ^ 2 + √η ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]; ring

theorem gmean_gslice (D : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : ι → ℝ) :
    gmean (gslice η z P) = MvPolynomial.eval z (noiseP D √(1 - η) P) := by
  rw [eval_noiseP D P hP _ _ (slice_sq h0 h1)]
  unfold gmean; simp_rw [eval_gslice]

theorem gsq_gslice (D : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : ι → ℝ) :
    gsq (gslice η z P) = MvPolynomial.eval z (noiseP (2 * D) √(1 - η) (P ^ 2)) := by
  rw [eval_noiseP (2 * D) (P ^ 2) ((MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left 2 hP)) _ _ (slice_sq h0 h1)]
  unfold gsq; simp_rw [eval_gslice, map_pow]

/-- The norm of the noise. -/
theorem gsq_noiseP (D : ℕ) (c : ℝ) (P : MvPolynomial ι ℝ) : gsq (noiseP D c P) =
    ∑ l ∈ range (D + 1), (c ^ 2) ^ l * gsq (level l P) := by
  rw [gsq_eq, noiseP, ip_sum_left]
  refine sum_congr rfl fun l hl => ?_
  rw [ip_sum_right, sum_eq_single_of_mem l hl]
  · rw [ip_smul, ip_comm, ip_smul, gsq_eq]; ring
  · intro m _ hm
    rw [ip_smul, ip_comm, ip_smul, ip_level _ _ hm]; ring

/-- The average second moment of a slice. -/
theorem integral_gsq_gslice (P : MvPolynomial ι ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∫ z, gsq (gslice η z P) ∂gauss ι = gsq P := by
  have hm := gauss_mix (ι := ι) √(1 - η) √η (slice_sq h0 h1)
  have hc : Continuous fun x : ι → ℝ => MvPolynomial.eval x P ^ 2 := (continuous_mvEval P).pow 2
  have h := integrable_eval_sq P
  rw [← hm.map_eq, integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable] at h
  have e : gsq P = ∫ p : (ι → ℝ) × (ι → ℝ), MvPolynomial.eval (√(1 - η) • p.1 + √η • p.2) P ^ 2
      ∂(gauss ι).prod (gauss ι) := by
    unfold gsq
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.aemeasurable hc.aestronglyMeasurable
  have h' : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      MvPolynomial.eval (√(1 - η) • p.1 + √η • p.2) P ^ 2) ((gauss ι).prod (gauss ι)) := h
  rw [e, integral_prod _ h']
  unfold gsq
  simp_rw [eval_gslice]

/-- A slice of a slice. -/
theorem gslice_gslice (P : MvPolynomial ι ℝ) (η η' ℓ a b : ℝ) (z g : ι → ℝ)
    (h1 : √(1 - η) * a = √(1 - η')) (h2 : √(1 - η) * b = √η' * √(1 - ℓ)) (h3 : √η = √η' * √ℓ) :
    gslice η (a • z + b • g) P = gslice ℓ g (gslice η' z P) := by
  refine poly_ext fun w => ?_
  simp only [eval_gslice]
  congr 2
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h3, ← h1]
  linear_combination (g i) * h2

theorem eq_C_of_gvar {Q : MvPolynomial ι ℝ} (h : gvar Q = 0) : Q = MvPolynomial.C (gmean Q) := by
  by_contra hne
  have h1 := gnorm_pos (sub_ne_zero.2 hne)
  have h2 := gnorm_sq (Q - MvPolynomial.C (gmean Q))
  have e : ∀ x : ι → ℝ, MvPolynomial.eval x (Q - MvPolynomial.C (gmean Q)) ^ 2 =
      MvPolynomial.eval x Q ^ 2 - 2 * gmean Q * MvPolynomial.eval x Q + gmean Q ^ 2 := fun x => by
    simp; ring
  simp_rw [e] at h2
  have a1 : Integrable (fun x : ι → ℝ => MvPolynomial.eval x Q ^ 2 -
      2 * gmean Q * MvPolynomial.eval x Q) (gauss ι) :=
    (integrable_eval_sq Q).sub ((integrable_poly Q).const_mul _)
  rw [integral_add a1 (integrable_const _), integral_sub (integrable_eval_sq Q) ((integrable_poly Q).const_mul _),
    integral_const_mul] at h2
  have h3 : gsq Q - 2 * gmean Q * gmean Q + gmean Q ^ 2 = 0 := by
    unfold gvar at h; linarith
  have h4 : gnorm (Q - MvPolynomial.C (gmean Q)) ^ 2 = 0 := by
    rw [h2, ← h3]; simp [gsq, gmean]
  exact h1.ne' (pow_eq_zero_iff two_ne_zero |>.1 h4)

theorem gvar_C (a : ℝ) : gvar (MvPolynomial.C a : MvPolynomial ι ℝ) = 0 := by
  simp [gvar, gsq, gmean]

/-- Slices of a nonconstant polynomial are nonconstant. -/
theorem gvar_gslice_ne (P : MvPolynomial ι ℝ) (hP : gvar P ≠ 0) {η : ℝ} (h0 : 0 < η) (z : ι → ℝ) :
    gvar (gslice η z P) ≠ 0 := by
  intro h
  have h1 := eq_C_of_gvar h
  apply hP
  have hs : √η ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have h2 : P = MvPolynomial.C (gmean (gslice η z P)) := by
    refine poly_ext fun x => ?_
    have h3 := congrArg (MvPolynomial.eval ((√η)⁻¹ • (x - √(1 - η) • z))) h1
    rw [eval_gslice, smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel] at h3
    rw [h3]; simp
  rw [h2]; exact gvar_C _

end
end Sharp
