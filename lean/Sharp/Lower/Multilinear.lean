import Sharp.Lower.Direction

/-! Multilinear polynomials have the same second moments on the cube and on
Gaussian space, and the Gaussian projection onto them. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

/-- Every variable occurs to degree at most one. -/
def Multi {ι : Type} (Q : MvPolynomial ι ℝ) : Prop := ∀ k ∈ Q.support, ∀ i, k i ≤ 1

/-- Inner product on the cube. -/
def cip {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) : ℝ :=
  𝔼 x, MvPolynomial.eval (coord x) P * MvPolynomial.eval (coord x) Q

variable {n : ℕ}

theorem cube_monomial (k : Fin n → ℕ) : 𝔼 x : Cube n, ∏ i, coord x i ^ k i = ∏ i, smom (k i) := by
  have h : ∀ i, smom (k i) = (∑ b : Bool, (if b then (1:ℝ) else -1) ^ k i) / 2 := fun i => by
    rw [Fintype.sum_bool]; simp [smom]
  simp_rw [h, Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  simp [Cube]

theorem smom_small {k : ℕ} (hk : k ≤ 2) : smom k = gmom k := by
  interval_cases k
  · simpa [evenMoment] using (smom_even 0).trans (by simp [gmom] : (1:ℝ) = gmom 0)
  · rw [show 1 = 2 * 0 + 1 by rfl, smom_odd, gmom_odd]
  · rw [show 2 = 2 * 1 by rfl, smom_even, gmom_even]; norm_num [evenMoment]

/-- Monomials with an odd exponent, or with all exponents at most two. -/
theorem mono_same (k : Fin n → ℕ) (h : (∃ i, Odd (k i)) ∨ ∀ i, k i ≤ 2) :
    ∏ i, smom (k i) = ∏ i, gmom (k i) := by
  rcases h with ⟨i, l, hl⟩ | h
  · rw [prod_eq_zero (mem_univ i) (by rw [hl, smom_odd]),
      prod_eq_zero (mem_univ i) (by rw [hl, gmom_odd])]
  · exact prod_congr rfl fun i _ => smom_small (h i)

/-- Agreement of the two inner products, checked on pairs of monomials. -/
theorem cip_eq_ip (P Q : MvPolynomial (Fin n) ℝ) (h : ∀ k ∈ P.support, ∀ m ∈ Q.support,
    (∃ i, Odd (k i + m i)) ∨ ∀ i, k i + m i ≤ 2) : cip P Q = ip P Q := by
  have e : ∀ x : Fin n → ℝ, MvPolynomial.eval x P * MvPolynomial.eval x Q =
      ∑ k ∈ P.support, ∑ m ∈ Q.support,
        P.coeff k * Q.coeff m * ∏ i, x i ^ (k i + m i) := fun x => by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
    simp_rw [pow_add]; rw [prod_mul_distrib]; ring
  have hint : ∀ k : Fin n → ℕ, Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ k i) (gauss (Fin n)) :=
    fun k => Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ k i) fun i => integrable_pow_gauss _
  have hg : ∀ k : Fin n → ℕ, ∫ x, ∏ i, x i ^ k i ∂gauss (Fin n) = ∏ i, gmom (k i) := fun k =>
    integral_fintype_prod_eq_prod fun i (t : ℝ) => t ^ k i
  unfold cip ip
  simp_rw [e]
  rw [expect_sum_comm, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ =>
    (hint fun i => k i + m i).const_mul _]
  refine sum_congr rfl fun k hk => ?_
  rw [expect_sum_comm, integral_finsetSum _ fun m _ => (hint fun i => k i + m i).const_mul _]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_expect, integral_const_mul, cube_monomial fun i => k i + m i, hg,
    mono_same _ (h k hk m hm)]

theorem cip_multi {P Q : MvPolynomial (Fin n) ℝ} (hP : Multi P) (hQ : Multi Q) :
    cip P Q = ip P Q := cip_eq_ip P Q fun k hk m hm => Or.inr fun i => by
  have := hP k hk i; have := hQ m hm i; omega

/-- A square-free monomial sees only the top-degree part of a polynomial. -/
theorem cip_top {P Q : MvPolynomial (Fin n) ℝ} (l : ℕ) (hP : Multi P)
    (hPl : ∀ k ∈ P.support, ∑ i, k i = l) (hQ : Q.totalDegree ≤ l) : cip P Q = ip P Q := by
  refine cip_eq_ip P Q fun k hk m hm => ?_
  by_cases h : ∃ i, Odd (k i + m i)
  · exact Or.inl h
  right
  push Not at h
  have hle : ∀ i, k i ≤ m i := fun i => by
    have h1 := hP k hk i
    have h2 := h i
    rcases Nat.eq_zero_or_pos (k i) with h0 | h0
    · omega
    · have : k i = 1 := by omega
      by_contra hc
      have : m i = 0 := by omega
      exact h2 (by rw [this, ‹k i = 1›]; decide)
  have hm' : ∑ i, m i ≤ l := by
    have := (MvPolynomial.le_totalDegree hm).trans hQ
    rwa [Finsupp.sum_fintype _ _ fun i => rfl] at this
  have heq : ∀ i, k i = m i := by
    have hs : ∑ i, k i = ∑ i, m i := le_antisymm (sum_le_sum fun i _ => hle i) (by
      rw [hPl k hk]; exact hm')
    exact fun i => (sum_eq_sum_iff_of_le fun i _ => hle i).1 hs i (mem_univ i)
  intro i
  have := hP k hk i; have := heq i; omega

/-! ### Projection -/

/-- Indicator of square-free indices. -/
def sf {ι : Type} (ν : ι → ℕ) : ℝ := by
  classical exact if ∀ i, ν i ≤ 1 then 1 else 0

theorem HeM_sf {ι : Type} [Fintype ι] [DecidableEq ι] (ν : ι → ℕ) (h : ∀ i, ν i ≤ 1) :
    HeM ν = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, map_one, one_mul]
  unfold HeM
  refine prod_congr rfl fun i _ => ?_
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  have := h i
  interval_cases (ν i) <;> simp [He]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem HeM_sf_support (ν : ι → ℕ) (h : ∀ i, ν i ≤ 1) (k : ι →₀ ℕ) (hk : k ∈ (HeM ν).support) :
    ∀ i, k i = ν i := by
  rw [HeM_sf ν h] at hk
  have := MvPolynomial.support_monomial_subset hk
  rw [mem_singleton] at this
  subst this; intro i; rfl

theorem dg_sf_support (D : ℕ) (Q : MvPolynomial ι ℝ) (k : ι →₀ ℕ)
    (hk : k ∈ (dg D sf Q).support) : (∀ i, k i ≤ 1) ∧ hcoef Q k ≠ 0 := by
  classical
  unfold dg at hk
  obtain ⟨ν, hν, hkν⟩ := mem_biUnion.1 (MvPolynomial.support_sum hk)
  have h0 : sf ν * hcoef Q ν ≠ 0 := fun h => by rw [h, zero_smul] at hkν; simp at hkν
  have hs : ∀ i, ν i ≤ 1 := by
    by_contra hc
    exact h0 (by simp [sf, hc])
  have hk2 := HeM_sf_support ν hs k (MvPolynomial.support_smul hkν)
  have : (k : ι → ℕ) = ν := funext hk2
  rw [this]
  exact ⟨hs, right_ne_zero_of_mul h0⟩

theorem multi_dg (D : ℕ) (Q : MvPolynomial ι ℝ) : Multi (dg D sf Q) :=
  fun k hk => (dg_sf_support D Q k hk).1

/-- Projection fixes multilinear polynomials. -/
theorem dg_sf_fix (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) (hm : Multi Q) :
    dg D sf Q = Q := by
  have hz : ∀ ν : ι → ℕ, ¬ (∀ i, ν i ≤ 1) → hcoef Q ν = 0 := by
    intro ν hν
    unfold hcoef
    rw [show (∫ x, MvPolynomial.eval x Q * MvPolynomial.eval x (HeM ν) ∂gauss ι) = ip Q (HeM ν)
      from rfl, Q.as_sum, ip_sum_left, sum_eq_zero, zero_div]
    intro k hk
    have h1 : MvPolynomial.monomial k (Q.coeff k) = Q.coeff k • HeM (k : ι → ℕ) := by
      rw [HeM_sf _ (hm k hk), MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        show Finsupp.equivFunOnFinite.symm (k : ι → ℕ) = k from Equiv.symm_apply_apply _ k]
    have h2 : (k : ι → ℕ) ≠ ν := fun h => hν (h ▸ hm k hk)
    rw [h1, ip_smul, show ip (HeM (k : ι → ℕ)) (HeM ν) = _ from hermite_ortho _ _, if_neg h2,
      mul_zero]
  conv_rhs => rw [expand_idx D Q hQ]
  unfold dg
  refine sum_congr rfl fun ν _ => ?_
  by_cases h : ∀ i, ν i ≤ 1
  · simp [sf, h]
  · rw [hz ν h]; simp

theorem hcoef_sub (P Q : MvPolynomial ι ℝ) (ν : ι → ℕ) :
    hcoef (P - Q) ν = hcoef P ν - hcoef Q ν := by
  unfold hcoef
  rw [← sub_div]; congr 1
  exact map_sub ((ipL (ι := ι)).flip (HeM ν)) P Q

/-- Projection is a contraction towards multilinear polynomials. -/
theorem proj_contract (D : ℕ) (P Q : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D)
    (hQ : Q.totalDegree ≤ D) (hm : Multi P) : gsq (P - dg D sf Q) ≤ gsq (P - Q) := by
  have h : P - dg D sf Q = dg D sf (P - Q) := by
    conv_lhs => rw [← dg_sf_fix D P hP hm]
    unfold dg
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [← sub_smul, hcoef_sub, mul_sub]
  have hd : (P - Q).totalDegree ≤ D := (MvPolynomial.totalDegree_sub _ _).trans (max_le hP hQ)
  rw [h, gsq_dg, gsq_wgt D _ hd]
  refine sum_le_sum fun ν _ => ?_
  have := wgt_nonneg (P - Q) ν
  unfold sf; split_ifs <;> nlinarith

/-- What the projection removes is controlled by pure second derivatives. -/
theorem second_wgt (D : ℕ) (i : ι) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gsq (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) =
      ∑ ν ∈ idxLe ι D, ((ν i : ℝ) * (ν i - 1)) * wgt Q ν := by
  have hc : num1 i (MvPolynomial.pderiv i Q) = MvPolynomial.pderiv i (num1 i Q - Q) := by
    show MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) -
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) =
      MvPolynomial.pderiv i (MvPolynomial.X i * MvPolynomial.pderiv i Q -
        MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) - Q)
    simp only [map_sub, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul]; ring
  have h : num1 i (num1 i Q - Q) = dg D (fun ν => (ν i : ℝ) * (ν i - 1)) Q := by
    conv_lhs => rw [expand_idx D Q hQ]
    unfold dg
    rw [map_sub, map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [map_smul, map_smul, num1_HeM, map_smul, num1_HeM]
    simp only [smul_smul]
    rw [← sub_smul]
    congr 1; ring
  rw [gsq_eq, ip_num1, hc, ip_num1, h]
  have h2 := ip_dg D (fun _ => 1) (fun ν => (ν i : ℝ) * (ν i - 1)) Q
  rw [← expand_idx D Q hQ] at h2
  rw [h2]; simp

theorem proj_loss (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gsq Q - gsq (dg D sf Q) ≤
      ∑ i, gsq (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) := by
  simp_rw [second_wgt D _ Q hQ]
  rw [gsq_wgt D Q hQ, gsq_dg, ← sum_sub_distrib, sum_comm]
  refine sum_le_sum fun ν _ => ?_
  rw [← sum_mul]
  have hw := wgt_nonneg Q ν
  have h0 : ∀ i, (0:ℝ) ≤ (ν i : ℝ) * (ν i - 1) := fun i => by
    rcases Nat.eq_zero_or_pos (ν i) with h | h
    · simp [h]
    · have : (1:ℝ) ≤ ν i := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  unfold sf
  split_ifs with h
  · have := mul_nonneg (sum_nonneg fun i (_ : i ∈ univ) => h0 i) hw
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 : (2:ℝ) ≤ ν i := by exact_mod_cast hi
    have h2 := single_le_sum (f := fun i => (ν i : ℝ) * (ν i - 1)) (fun j _ => h0 j) (mem_univ i)
    have h3 : (1:ℝ) ≤ ∑ i, (ν i : ℝ) * (ν i - 1) := le_trans (by nlinarith) h2
    nlinarith
end

#print axioms cip_top
#print axioms proj_loss
#print axioms proj_contract
end
end Sharp
