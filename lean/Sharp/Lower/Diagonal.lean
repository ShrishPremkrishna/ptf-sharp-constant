import Sharp.Lower.HermiteGradient

/-! Operators diagonal in the Hermite basis, and the energy of one coordinate. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multi-indices of total at most `D`. -/
def idxLe (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) : Finset (ι → ℕ) :=
  (range (D + 1)).biUnion (idx ι)

theorem mem_idxLe {D : ℕ} {ν : ι → ℕ} : ν ∈ idxLe ι D ↔ ∑ i, ν i ≤ D := by
  unfold idxLe
  simp_rw [mem_biUnion, mem_idx, mem_range]
  exact ⟨fun ⟨l, hl, h⟩ => by omega, fun h => ⟨_, by omega, rfl⟩⟩

/-- Weight of one index in `‖Q‖²`. -/
def wgt (Q : MvPolynomial ι ℝ) (ν : ι → ℕ) : ℝ := hcoef Q ν ^ 2 * ∏ i, ((ν i).factorial : ℝ)

theorem wgt_nonneg (Q : MvPolynomial ι ℝ) (ν : ι → ℕ) : 0 ≤ wgt Q ν := by
  unfold wgt; positivity

/-- The multiplier `m` in the Hermite basis, up to degree `D`. -/
def dg (D : ℕ) (m : (ι → ℕ) → ℝ) (Q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ ν ∈ idxLe ι D, (m ν * hcoef Q ν) • HeM ν

theorem expand_idx (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    Q = dg D (fun _ => 1) Q := by
  conv_lhs => rw [hermite_expand D Q hQ]
  unfold dg idxLe level
  rw [sum_biUnion]
  · simp_rw [one_mul]
  · intro l _ m _ hlm
    refine disjoint_left.2 fun ν h1 h2 => hlm ?_
    rw [← mem_idx.1 h1, ← mem_idx.1 h2]

theorem ip_dg (D : ℕ) (m k : (ι → ℕ) → ℝ) (Q : MvPolynomial ι ℝ) :
    ip (dg D m Q) (dg D k Q) = ∑ ν ∈ idxLe ι D, m ν * k ν * wgt Q ν := by
  unfold dg
  rw [ip_sum_left]
  refine sum_congr rfl fun ν hν => ?_
  rw [ip_sum_right, sum_eq_single_of_mem ν hν]
  · rw [ip_smul, ip_comm, ip_smul, show ip (HeM ν) (HeM ν) = _ from hermite_ortho ν ν, if_pos rfl]
    unfold wgt; ring
  · intro μ _ hμ
    rw [ip_smul, ip_comm, ip_smul, show ip (HeM μ) (HeM ν) = _ from hermite_ortho μ ν, if_neg hμ]
    ring

theorem gsq_dg (D : ℕ) (m : (ι → ℕ) → ℝ) (Q : MvPolynomial ι ℝ) :
    gsq (dg D m Q) = ∑ ν ∈ idxLe ι D, m ν ^ 2 * wgt Q ν := by
  rw [gsq_eq, ip_dg]; simp_rw [pow_two]

theorem gsq_wgt (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gsq Q = ∑ ν ∈ idxLe ι D, wgt Q ν := by
  conv_lhs => rw [expand_idx D Q hQ]
  rw [gsq_dg]; simp

/-- The number operator of one coordinate. -/
def num1 (i : ι) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap -
    (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

theorem num1_HeM (i : ι) (ν : ι → ℕ) : num1 i (HeM ν) = (ν i : ℝ) • HeM ν := by
  show MvPolynomial.X i * MvPolynomial.pderiv i (HeM ν) -
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (HeM ν)) = _
  have h : HeM ν = Polynomial.aeval (MvPolynomial.X i) (He (ν i)) *
      ∏ j ∈ univ.erase i, Polynomial.aeval (MvPolynomial.X j : MvPolynomial ι ℝ) (He (ν j)) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [h, pderiv_split i _ _ (pderiv_rest i ν), pderiv_split i _ _ (pderiv_rest i ν), ← mul_assoc,
    ← sub_mul]
  have := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℝ)) (He_number (ν i))
  rw [map_sub, map_mul, Polynomial.aeval_X, map_smul] at this
  rw [this, smul_mul_assoc]

theorem ip_num1 (i : ι) (P Q : MvPolynomial ι ℝ) :
    ip (MvPolynomial.pderiv i P) (MvPolynomial.pderiv i Q) = ip P (num1 i Q) := by
  have h := gauss_parts (P * MvPolynomial.pderiv i Q) i
  have e1 : ip P (num1 i Q) = ip P (MvPolynomial.X i * MvPolynomial.pderiv i Q) -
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

/-- Energy in one coordinate counts that index. -/
theorem energy_wgt (D : ℕ) (i : ι) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gsq (MvPolynomial.pderiv i Q) = ∑ ν ∈ idxLe ι D, (ν i : ℝ) * wgt Q ν := by
  have h : num1 i Q = dg D (fun ν => (ν i : ℝ)) Q := by
    conv_lhs => rw [expand_idx D Q hQ]
    unfold dg
    rw [map_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [map_smul, num1_HeM, smul_smul]; congr 1; ring
  rw [gsq_eq, ip_num1, h]
  conv_lhs => rw [expand_idx D Q hQ]
  have h2 := ip_dg D (fun _ => 1) (fun ν => (ν i : ℝ)) Q
  rw [← expand_idx D Q hQ] at h2 ⊢
  rw [h2]; simp

#print axioms energy_wgt
end
end Sharp
