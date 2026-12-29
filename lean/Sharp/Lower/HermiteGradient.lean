import Sharp.Lower.HermiteLevels

/-! Gradient energy, from the number operator. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `N = ∑ᵢ (xᵢ ∂ᵢ - ∂ᵢ²)`. -/
def numL : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ i, ((LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap -
    (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap)

theorem numL_apply (Q : MvPolynomial ι ℝ) : numL Q =
    ∑ i, (MvPolynomial.X i * MvPolynomial.pderiv i Q -
      MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) := by
  unfold numL; rw [LinearMap.sum_apply]; rfl

theorem He_number (l : ℕ) : Polynomial.X * Polynomial.derivative (He l) -
    Polynomial.derivative (Polynomial.derivative (He l)) = (l : ℝ) • He l := by
  rcases l with _ | l
  · simp [He]
  · rw [He_deriv, Polynomial.derivative_smul, mul_smul_comm, ← smul_sub, ← He_succ]

theorem pderiv_aeval_self (i : ι) (p : Polynomial ℝ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ) p) =
      Polynomial.aeval (MvPolynomial.X i) (Polynomial.derivative p) := by
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_self]; simp

theorem pderiv_aeval_ne {i j : ι} (h : j ≠ i) (p : Polynomial ℝ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι ℝ) p) = 0 := by
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_of_ne h]; simp

theorem pderiv_rest (i : ι) (ν : ι → ℕ) : MvPolynomial.pderiv i
    (∏ j ∈ univ.erase i, Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι ℝ) (He (ν j))) = 0 := by
  refine prod_induction _ (fun q => MvPolynomial.pderiv i q = 0) ?_ (by simp) ?_
  · intro a b ha hb
    rw [Derivation.leibniz, ha, hb]; simp
  · intro j hj
    exact pderiv_aeval_ne (mem_erase.1 hj).1 _

theorem pderiv_split (i : ι) (p : Polynomial ℝ) (R : MvPolynomial ι ℝ)
    (hR : MvPolynomial.pderiv i R = 0) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X i) p * R) =
      Polynomial.aeval (MvPolynomial.X i) (Polynomial.derivative p) * R := by
  rw [Derivation.leibniz, hR, pderiv_aeval_self, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem num_HeM (ν : ι → ℕ) : numL (HeM ν) = ((∑ i, ν i : ℕ) : ℝ) • HeM ν := by
  rw [numL_apply, Nat.cast_sum, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have h : HeM ν = Polynomial.aeval (MvPolynomial.X i) (He (ν i)) *
      ∏ j ∈ univ.erase i, Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι ℝ) (He (ν j)) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [h, pderiv_split i _ _ (pderiv_rest i ν), pderiv_split i _ _ (pderiv_rest i ν), ← mul_assoc,
    ← sub_mul]
  have := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)) (He_number (ν i))
  rw [map_sub, map_mul, Polynomial.aeval_X, map_smul] at this
  rw [this, smul_mul_assoc]

/-- Integration by parts for the gradient form. -/
theorem grad_ip (P Q : MvPolynomial ι ℝ) :
    ∑ i, ip (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q) = ip P (numL Q) := by
  rw [numL_apply, ip_sum_right]
  refine sum_congr rfl fun i _ => ?_
  have h := gauss_parts (P * MvPolynomial.pderiv i Q) i
  have e1 : ip P (MvPolynomial.X i * MvPolynomial.pderiv i Q -
      MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) =
      ip P (MvPolynomial.X i * MvPolynomial.pderiv i Q) -
        ip P (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) := map_sub (ipL P) _ _
  have e2 : ∫ x, x i * MvPolynomial.eval x (P * MvPolynomial.pderiv i Q) ∂gauss ι =
      ip P (MvPolynomial.X i * MvPolynomial.pderiv i Q) := by
    unfold ip
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, MvPolynomial.eval_X]; ring
  have e3 : ∫ x, MvPolynomial.eval x (MvPolynomial.pderiv i (P * MvPolynomial.pderiv i Q))
      ∂gauss ι = ip P (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) +
        ip (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q) := by
    unfold ip
    rw [← integral_add (ip_integrable _ _) (ip_integrable _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul]; ring
  rw [e1, ← e2, h, e3]; ring

theorem num_level (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    numL Q = ∑ l ∈ range (D + 1), (l : ℝ) • level l Q := by
  have h := hermite_ind D numL (∑ l ∈ range (D + 1), (l : ℝ) • levelL l) (fun ν hν => by
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, levelL_apply, level_HeM, smul_ite, smul_zero]
    rw [sum_ite_eq, if_pos (mem_range.2 (by omega)), num_HeM]) Q hQ
  rw [LinearMap.sum_apply] at h
  simp_rw [LinearMap.smul_apply, levelL_apply] at h
  exact h

/-- Gradient inner product by levels. -/
theorem grad_levels (D : ℕ) (P Q : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D)
    (hQ : Q.totalDegree ≤ D) :
    ∑ i, ip (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q) =
      ∑ l ∈ range (D + 1), (l : ℝ) * ip (level l P) (level l Q) := by
  rw [grad_ip, num_level D Q hQ, ip_sum_right]
  refine sum_congr rfl fun l hl => ?_
  rw [ip_comm, ip_smul, ip_comm]
  congr 1
  conv_lhs => rw [hermite_expand D P hP]
  rw [ip_sum_left, sum_eq_single_of_mem l hl fun m _ hm => ip_level P Q hm]

theorem hermite_gradient : HermiteGradient ι := by
  intro D Q hQ
  simp_rw [gsq_eq]
  exact grad_levels D Q Q hQ hQ

#print axioms hermite_gradient
end
end Sharp
