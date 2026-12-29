import Sharp.Lower.HermiteOne

/-! Several variables: orthogonality, expansion into levels and norms. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aeval_HeM {A : Type*} [CommRing A] [Algebra ℝ A] (z : ι → A) (ν : ι → ℕ) :
    MvPolynomial.aeval z (HeM ν) = ∏ i, Polynomial.aeval (z i) (He (ν i)) := by
  unfold HeM
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]

theorem eval_HeM (x : ι → ℝ) (ν : ι → ℕ) :
    MvPolynomial.eval x (HeM ν) = ∏ i, (He (ν i)).eval (x i) := by
  have h := aeval_HeM x ν
  rw [MvPolynomial.aeval_eq_eval] at h
  exact h

theorem hermite_ortho : HermiteOrtho ι := by
  intro ν μ
  simp_rw [eval_HeM, ← prod_mul_distrib]
  have h : ∫ x, ∏ i, (He (ν i)).eval (x i) * (He (μ i)).eval (x i) ∂gauss ι =
      ∏ i, ∫ t, (He (ν i)).eval t * (He (μ i)).eval t ∂gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod fun i (t : ℝ) => (He (ν i)).eval t * (He (μ i)).eval t
  rw [h]
  simp_rw [He_ortho]
  by_cases hνμ : ν = μ
  · subst hνμ; simp
  · rw [if_neg hνμ]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hνμ
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem mem_idx {l : ℕ} {ν : ι → ℕ} : ν ∈ idx ι l ↔ ∑ i, ν i = l := by
  unfold idx
  rw [mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro h i
  have := single_le_sum (f := ν) (fun j _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.2 (by omega)

theorem HeM_degree (ν : ι → ℕ) : (HeM ν).totalDegree ≤ ∑ i, ν i := by
  unfold HeM
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  have := mem_range.1 hj
  have := He_degree (ν i)
  omega

/-! ### Bilinear integrals and linearity of levels -/

/-- Gaussian inner product. -/
def ip (P Q : MvPolynomial ι ℝ) : ℝ :=
  ∫ x, MvPolynomial.eval x P * MvPolynomial.eval x Q ∂gauss ι

theorem ip_integrable (P Q : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x P * MvPolynomial.eval x Q) (gauss ι) := by
  have h := integrable_poly (P * Q)
  simp only [map_mul] at h
  exact h

omit [DecidableEq ι] in
theorem ip_comm (P Q : MvPolynomial ι ℝ) : ip P Q = ip Q P := by
  unfold ip; simp_rw [mul_comm]

theorem ip_add (P Q R : MvPolynomial ι ℝ) : ip (P + Q) R = ip P R + ip Q R := by
  unfold ip
  simp_rw [map_add, add_mul]
  exact integral_add (ip_integrable P R) (ip_integrable Q R)

omit [DecidableEq ι] in
theorem ip_smul (a : ℝ) (P R : MvPolynomial ι ℝ) : ip (a • P) R = a * ip P R := by
  unfold ip
  simp_rw [MvPolynomial.smul_eval, mul_assoc]
  exact integral_const_mul _ _

/-- The inner product as a bilinear map. -/
def ipL : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ ip ip_add ip_smul
    (fun P Q R => by rw [ip_comm, ip_add, ip_comm Q, ip_comm R])
    (fun a P Q => by rw [ip_comm, ip_smul, ip_comm Q]; rfl)

theorem ipL_apply (P Q : MvPolynomial ι ℝ) : ipL P Q = ip P Q := rfl

theorem gsq_eq (Q : MvPolynomial ι ℝ) : gsq Q = ip Q Q := by
  unfold gsq ip; simp_rw [pow_two]

/-- Levels as linear maps. -/
def levelL (l : ℕ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ ν ∈ idx ι l, ((∏ i, ((ν i).factorial : ℝ))⁻¹ • (ipL (HeM ν))).smulRight (HeM ν)

theorem levelL_apply (l : ℕ) (Q : MvPolynomial ι ℝ) : levelL l Q = level l Q := by
  unfold levelL level
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun ν _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, ipL_apply, ip_comm]
  unfold hcoef ip
  rw [div_eq_inv_mul]; rfl

theorem level_HeM (l : ℕ) (ν : ι → ℕ) :
    level l (HeM ν) = if ∑ i, ν i = l then HeM ν else 0 := by
  have hc : ∀ μ : ι → ℕ, hcoef (HeM ν) μ = if ν = μ then 1 else 0 := by
    intro μ
    unfold hcoef
    rw [hermite_ortho]
    split_ifs with h
    · subst h
      exact div_self (prod_ne_zero_iff.2 fun i _ => by positivity)
    · exact zero_div _
  unfold level
  simp_rw [hc, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq]
  simp_rw [mem_idx]

/-! ### Spanning -/

/-- Combinations of Hermite products of total index at most `D`. -/
def HS (ι : Type) [Fintype ι] (D : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) :=
  Submodule.span ℝ (HeM '' {ν : ι → ℕ | ∑ i, ν i ≤ D})

theorem monomial_mem (D : ℕ) (k : ι →₀ ℕ) (hk : ∑ i, k i ≤ D) :
    MvPolynomial.monomial k (1 : ℝ) ∈ HS ι D := by
  choose c hc using pow_expand
  have h1 : MvPolynomial.monomial k (1 : ℝ) = ∏ i, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ k i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _]; simp
  have h2 : ∀ i, (MvPolynomial.X i : MvPolynomial ι ℝ) ^ k i =
      ∑ j ∈ range (k i + 1), c (k i) j • Polynomial.aeval (MvPolynomial.X i) (He j) := by
    intro i
    have := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)) (hc (k i))
    simpa using this
  rw [h1]
  simp_rw [h2]
  rw [prod_univ_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  rw [prod_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, ?_, rfl⟩)
  refine le_trans (sum_le_sum fun i _ => ?_) hk
  have := mem_range.1 (Fintype.mem_piFinset.1 hν i)
  omega

theorem mem_HS (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) : Q ∈ HS ι D := by
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← mul_one (MvPolynomial.coeff k Q), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
  refine Submodule.smul_mem _ _ (monomial_mem D k ?_)
  have := (MvPolynomial.le_totalDegree hk).trans hQ
  rwa [Finsupp.sum_fintype _ _ fun i => rfl] at this

/-- Linear identities need checking on Hermite products only. -/
theorem hermite_ind {M : Type*} [AddCommGroup M] [Module ℝ M] (D : ℕ)
    (S T : MvPolynomial ι ℝ →ₗ[ℝ] M) (h : ∀ ν : ι → ℕ, ∑ i, ν i ≤ D → S (HeM ν) = T (HeM ν))
    (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) : S Q = T Q := by
  refine LinearMap.eqOn_span (s := HeM '' {ν : ι → ℕ | ∑ i, ν i ≤ D}) ?_ (mem_HS D Q hQ)
  rintro _ ⟨ν, hν, rfl⟩
  exact h ν hν

theorem hermite_expand : HermiteExpand ι := by
  intro D Q hQ
  have h := hermite_ind D LinearMap.id (∑ l ∈ range (D + 1), levelL l) (fun ν hν => by
    rw [LinearMap.sum_apply]
    simp_rw [levelL_apply, level_HeM]
    rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]; rfl) Q hQ
  rw [LinearMap.sum_apply] at h
  simp_rw [levelL_apply] at h
  exact h

theorem level_degree : LevelDegree ι := by
  intro l Q
  unfold level
  refine MvPolynomial.totalDegree_finsetSum_le fun ν hν => ?_
  exact (MvPolynomial.totalDegree_smul_le _ _).trans ((HeM_degree ν).trans (mem_idx.1 hν).le)

theorem level_zero : LevelZero ι := by
  intro Q
  have h : idx ι 0 = {0} := by
    ext ν; rw [mem_idx, mem_singleton]; simp [funext_iff]
  have h1 : HeM (0 : ι → ℕ) = 1 := by simp [HeM, He]
  unfold level hcoef
  rw [h, sum_singleton, h1, MvPolynomial.smul_eq_C_mul]
  simp

theorem ip_sum_left {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ) (Q : MvPolynomial ι ℝ) :
    ip (∑ k ∈ s, f k) Q = ∑ k ∈ s, ip (f k) Q := by
  rw [ip_comm, show ip Q (∑ k ∈ s, f k) = ∑ k ∈ s, ip Q (f k) from map_sum (ipL Q) f s]
  exact sum_congr rfl fun k _ => ip_comm _ _

theorem ip_sum_right {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℝ) (Q : MvPolynomial ι ℝ) :
    ip Q (∑ k ∈ s, f k) = ∑ k ∈ s, ip Q (f k) := map_sum (ipL Q) f s

theorem ip_level {l m : ℕ} (P Q : MvPolynomial ι ℝ) (h : l ≠ m) :
    ip (level l P) (level m Q) = 0 := by
  rw [level, ip_sum_left]
  refine sum_eq_zero fun ν hν => ?_
  rw [level, ip_sum_right]
  refine sum_eq_zero fun μ hμ => ?_
  rw [ip_smul, ip_comm, ip_smul]
  have hne : μ ≠ ν := by rintro rfl; exact h ((mem_idx.1 hν).symm.trans (mem_idx.1 hμ))
  have := hermite_ortho μ ν
  rw [if_neg hne] at this
  rw [show ip (HeM μ) (HeM ν) = 0 from this]; ring

theorem level_ortho : LevelOrtho ι := fun _ _ P Q h => ip_level P Q h

/-- Parseval in polarized form. -/
theorem ip_eq_levels (D : ℕ) (P Q : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D)
    (hQ : Q.totalDegree ≤ D) : ip P Q = ∑ l ∈ range (D + 1), ip (level l P) (level l Q) := by
  conv_lhs => rw [hermite_expand D P hP, hermite_expand D Q hQ]
  rw [ip_sum_left]
  refine sum_congr rfl fun l hl => ?_
  rw [ip_sum_right, sum_eq_single_of_mem l hl fun m _ hm => ip_level P Q hm.symm]

theorem hermite_norm : HermiteNorm ι := by
  intro D Q hQ
  simp_rw [gsq_eq]
  exact ip_eq_levels D Q Q hQ hQ

#print axioms hermite_expand
#print axioms level_zero
#print axioms hermite_norm
end
end Sharp
