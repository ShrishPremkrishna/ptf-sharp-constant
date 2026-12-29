import Sharp.Lower.Diagonal
import Sharp.Lower.Fourth
import Mathlib.Analysis.Matrix.Spectrum

/-! §4.2. A planar polynomial is close to a polynomial of one linear form. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Γ(Q) = E ∇Q ∇Qᵀ`. -/
def gram (Q : MvPolynomial ι ℝ) : Matrix ι ι ℝ :=
  fun i j => ip (MvPolynomial.pderiv i Q) (MvPolynomial.pderiv j Q)

/-- `δ`-planarity. -/
def Planar (δ : ℝ) (Q : MvPolynomial ι ℝ) : Prop :=
  (1 - δ) * (gram Q).trace ^ 2 ≤ (gram Q * gram Q).trace

/-- Gaussian mean and variance. -/
def gmean (Q : MvPolynomial ι ℝ) : ℝ := ∫ x, MvPolynomial.eval x Q ∂gauss ι
def gvar (Q : MvPolynomial ι ℝ) : ℝ := gsq Q - gmean Q ^ 2

/-- The linear form as a polynomial. -/
def linP (a : ι → ℝ) : MvPolynomial ι ℝ := ∑ i, a i • MvPolynomial.X i

/-- The ridge polynomial `h(⟨a, x⟩)`. -/
def ridge (a : ι → ℝ) (h : Polynomial ℝ) : MvPolynomial ι ℝ := Polynomial.aeval (linP a) h

theorem eval_linP (a x : ι → ℝ) : MvPolynomial.eval x (linP a) = lin a x := by
  simp [linP, lin, map_sum, MvPolynomial.smul_eval]

theorem eval_ridge (a x : ι → ℝ) (h : Polynomial ℝ) :
    MvPolynomial.eval x (ridge a h) = h.eval (lin a x) := by
  unfold ridge
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : MvPolynomial ι ℝ →ₐ[ℝ] ℝ) (linP a) h
  rw [MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans this.symm ?_
  change Polynomial.aeval (MvPolynomial.eval x (linP a)) h = _
  rw [eval_linP]; rfl

/-- §4.2. The last clause is stated for the energies `Γ_ii`, which are the
influences when `Q` is multilinear. The projection is orthogonal. -/
def OneDirection (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (D : ℕ) (δ : ℝ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D → 0 ≤ δ → δ ≤ 1 →
    gvar Q ≠ 0 → Planar δ Q → ∃ (a : ι → ℝ) (lam : ℝ) (h : Polynomial ℝ),
      ∑ i, a i ^ 2 = 1 ∧ (gram Q).mulVec a = lam • a ∧ h.natDegree ≤ D ∧
      (1 - δ) * gvar Q ≤ lam ∧ gsq (Q - ridge a h) ≤ D * δ * gvar Q ∧
      gsq Q = gsq (ridge a h) + gsq (Q - ridge a h) ∧
      ∀ i, lam * a i ^ 2 ≤ gsq (MvPolynomial.pderiv i Q)

/-! ### Variance and trace -/

theorem hcoef_zero (Q : MvPolynomial ι ℝ) : hcoef Q 0 = gmean Q := by
  have h1 : HeM (0 : ι → ℕ) = 1 := by simp [HeM, He]
  unfold hcoef gmean; rw [h1]; simp

theorem gvar_wgt (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gvar Q = ∑ ν ∈ (idxLe ι D).erase 0, wgt Q ν := by
  have h0 : (0 : ι → ℕ) ∈ idxLe ι D := mem_idxLe.2 (by simp)
  have h1 : wgt Q 0 = gmean Q ^ 2 := by unfold wgt; rw [hcoef_zero]; simp
  unfold gvar
  rw [gsq_wgt D Q hQ, ← add_sum_erase _ _ h0, h1]; ring

theorem gvar_nonneg (Q : MvPolynomial ι ℝ) : 0 ≤ gvar Q := by
  rw [gvar_wgt _ Q le_rfl]; exact sum_nonneg fun ν _ => wgt_nonneg Q ν

theorem trace_wgt (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    (gram Q).trace = ∑ ν ∈ idxLe ι D, ((∑ i, ν i : ℕ) : ℝ) * wgt Q ν := by
  have h : (gram Q).trace = ∑ i, gsq (MvPolynomial.pderiv i Q) := by
    unfold Matrix.trace gram; simp_rw [gsq_eq]; rfl
  rw [h]
  simp_rw [energy_wgt D _ Q hQ]
  rw [sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  rw [← sum_mul, Nat.cast_sum]

/-- `V ≤ tr Γ ≤ D V`. -/
theorem trace_bounds (D : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gvar Q ≤ (gram Q).trace ∧ (gram Q).trace ≤ D * gvar Q := by
  have h0 : (0 : ι → ℕ) ∈ idxLe ι D := mem_idxLe.2 (by simp)
  rw [trace_wgt D Q hQ, gvar_wgt D Q hQ, ← add_sum_erase _ _ h0]
  simp only [Pi.zero_apply, sum_const_zero, Nat.cast_zero, zero_mul, zero_add]
  rw [mul_sum]
  constructor <;> refine sum_le_sum fun ν hν => ?_
  · have hne : (∑ i, ν i) ≠ 0 := fun h => (mem_erase.1 hν).1 (by
      funext i; exact (sum_eq_zero_iff.1 h) i (mem_univ i))
    have : (1 : ℝ) ≤ ((∑ i, ν i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    nlinarith [wgt_nonneg Q ν]
  · have : ((∑ i, ν i : ℕ) : ℝ) ≤ D := by exact_mod_cast mem_idxLe.1 (mem_erase.1 hν).2
    exact mul_le_mul_of_nonneg_right this (wgt_nonneg Q ν)

/-! ### Rotation -/

/-- `Q(U x)`. -/
def rotP (U : Matrix ι ι ℝ) (Q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => linP (U i)) Q

theorem eval_rot (U : Matrix ι ι ℝ) (Q : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (rotP U Q) = MvPolynomial.eval (U.mulVec x) Q := by
  unfold rotP
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, eval_linP]; rfl

theorem linP_degree (a : ι → ℝ) : (linP a).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X i).le

theorem pderiv_linP (a : ι → ℝ) (j : ι) :
    MvPolynomial.pderiv j (linP a) = MvPolynomial.C (a j) := by
  unfold linP
  rw [map_sum, sum_eq_single j]
  · rw [Derivation.map_smul, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
  · intro i _ hi; rw [Derivation.map_smul, MvPolynomial.pderiv_X_of_ne hi, smul_zero]
  · intro h; exact absurd (mem_univ j) h

/-- Chain rule. -/
theorem pderiv_rot (U : Matrix ι ι ℝ) (Q : MvPolynomial ι ℝ) (j : ι) :
    MvPolynomial.pderiv j (rotP U Q) = ∑ i, U i j • rotP U (MvPolynomial.pderiv i Q) := by
  unfold rotP
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, smul_add, sum_add_distrib, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, MvPolynomial.aeval_X, pderiv_linP]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, smul_add,
      sum_add_distrib]
    congr 1
    · rw [sum_eq_single k]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, MvPolynomial.smul_eq_C_mul, mul_comm]
      · intro i _ hi; rw [MvPolynomial.pderiv_X_of_ne hi.symm]; simp
      · intro h; exact absurd (mem_univ k) h
    · rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_smul_comm]

theorem ip_rot (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ)
    (P Q : MvPolynomial ι ℝ) : ip (rotP U P) (rotP U Q) = ip P Q := by
  unfold ip
  simp_rw [eval_rot]
  have h := gauss_orthogonal U hU
  have hm := integral_map (f := fun x => MvPolynomial.eval x P * MvPolynomial.eval x Q)
    h.measurable.aemeasurable (by rw [h.map_eq]; exact (ip_integrable P Q).aestronglyMeasurable)
  rw [h.map_eq] at hm
  exact hm.symm

theorem gram_rot (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ)
    (Q : MvPolynomial ι ℝ) : gram (rotP U Q) = U.transpose * gram Q * U := by
  ext j k
  show ip (MvPolynomial.pderiv j (rotP U Q)) (MvPolynomial.pderiv k (rotP U Q)) = _
  rw [pderiv_rot, pderiv_rot, ip_sum_left]
  simp_rw [ip_sum_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k' _ => sum_congr rfl fun j' _ => ?_
  rw [ip_smul, ip_comm, ip_smul, ip_comm, ip_rot U hU]
  unfold gram; ring

/-- Rotation of a ridge polynomial along a column of `U`. -/
theorem rot_ridge (U : Matrix ι ι ℝ) (hU : U.transpose * U = 1) (k : ι) (h : Polynomial ℝ) :
    rotP U (ridge (fun i => U i k) h) = Polynomial.aeval (MvPolynomial.X k) h := by
  have h1 : MvPolynomial.aeval (fun i => linP (U i)) (linP fun i => U i k) =
      (MvPolynomial.X k : MvPolynomial ι ℝ) := by
    have e : ∀ j, ∑ i, U i k * U i j = if j = k then 1 else 0 := fun j => by
      have := congrFun (congrFun hU k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp_rw [Matrix.transpose_apply] at this
      rw [this]; simp [eq_comm]
    conv_lhs => rw [linP, map_sum]
    simp_rw [map_smul, MvPolynomial.aeval_X, linP, smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [← sum_smul, e, ite_smul, one_smul, zero_smul]
    rw [sum_ite_eq', if_pos (mem_univ k)]
  unfold rotP ridge
  rw [← Polynomial.aeval_algHom_apply, h1]

theorem gsq_rot (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (Q : MvPolynomial ι ℝ) :
    gsq (rotP U Q) = gsq Q := by rw [gsq_eq, gsq_eq, ip_rot U hU]

/-- Keep the indices supported on `k`. -/
def keep (k : ι) (ν : ι → ℕ) : ℝ := if ∀ j, j ≠ k → ν j = 0 then 1 else 0

/-- The part of `Q` depending on `x_k` only, as a univariate polynomial. -/
def axis (D : ℕ) (k : ι) (Q : MvPolynomial ι ℝ) : Polynomial ℝ :=
  ∑ ν ∈ idxLe ι D, (keep k ν * hcoef Q ν) • He (ν k)

theorem axis_degree (D : ℕ) (k : ι) (Q : MvPolynomial ι ℝ) : (axis D k Q).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν hν => ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ((He_degree _).trans ?_)
  exact (single_le_sum (f := ν) (fun j _ => Nat.zero_le _) (mem_univ k)).trans (mem_idxLe.1 hν)

theorem aeval_axis (D : ℕ) (k : ι) (Q : MvPolynomial ι ℝ) :
    Polynomial.aeval (MvPolynomial.X k) (axis D k Q) = dg D (keep k) Q := by
  unfold axis dg
  rw [map_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [map_smul]
  unfold keep
  split_ifs with h
  · congr 1
    unfold HeM
    rw [← mul_prod_erase _ _ (mem_univ k), prod_eq_one, mul_one]
    intro j hj
    rw [h j (mem_erase.1 hj).1]; simp [He]
  · simp

theorem dg_sub (D : ℕ) (m k : (ι → ℕ) → ℝ) (Q : MvPolynomial ι ℝ) :
    dg D m Q - dg D k Q = dg D (fun ν => m ν - k ν) Q := by
  unfold dg
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun ν _ => by rw [← sub_smul, sub_mul]

/-- Transverse energy bounds the distance from the axis part. -/
theorem axis_error (D : ℕ) (k : ι) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    gsq (Q - Polynomial.aeval (MvPolynomial.X k) (axis D k Q)) ≤
      ∑ j ∈ univ.erase k, gsq (MvPolynomial.pderiv j Q) ∧
    gsq Q = gsq (Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℝ) (axis D k Q)) +
      gsq (Q - Polynomial.aeval (MvPolynomial.X k) (axis D k Q)) := by
  have e : Q - Polynomial.aeval (MvPolynomial.X k) (axis D k Q) =
      dg D (fun ν => 1 - keep k ν) Q := by
    rw [aeval_axis, ← dg_sub, ← expand_idx D Q hQ]
  rw [e, aeval_axis, gsq_dg, gsq_dg, gsq_wgt D Q hQ]
  constructor
  · simp_rw [energy_wgt D _ Q hQ]
    rw [sum_comm]
    refine sum_le_sum fun ν _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (wgt_nonneg Q ν)
    have h0 : ∀ j, (0:ℝ) ≤ ν j := fun j => Nat.cast_nonneg _
    unfold keep
    split_ifs with h
    · rw [sub_self, zero_pow two_ne_zero]; exact sum_nonneg fun j _ => h0 j
    · push Not at h
      obtain ⟨j, hj, hν⟩ := h
      have h1 : (1:ℝ) ≤ ν j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hν
      have h2 := single_le_sum (f := fun j => (ν j : ℝ)) (fun j _ => h0 j)
        (mem_erase.2 ⟨hj, mem_univ j⟩)
      rw [sub_zero, one_pow]; exact h1.trans h2
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun ν _ => ?_
    unfold keep; split_ifs <;> ring

theorem one_direction : OneDirection ι := by
  intro D δ Q hQ hδ0 hδ1 hV hpl
  have hsym : (gram Q).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    exact ip_comm _ _
  set U : Matrix ι ι ℝ := (hsym.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : U ∈ Matrix.orthogonalGroup ι ℝ := hsym.eigenvectorUnitary.2
  have hstar : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUU : U.transpose * U = 1 := by
    rw [← hstar]; exact (Matrix.mem_unitaryGroup_iff').1 hU
  have hUU' : U * U.transpose = 1 := by
    rw [← hstar]; exact (Matrix.mem_unitaryGroup_iff).1 hU
  set lam := hsym.eigenvalues
  have hdiag : U.transpose * gram Q * U = Matrix.diagonal lam := by
    have h := hsym.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [← hstar]; exact h
  have hback : gram Q = U * Matrix.diagonal lam * U.transpose := by
    rw [← hdiag]
    calc gram Q = (U * U.transpose) * gram Q * (U * U.transpose) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  set R := rotP U Q
  have hR : R.totalDegree ≤ D := (subst_degree _ (fun i => linP_degree (U i)) Q).trans hQ
  have hgR : gram R = Matrix.diagonal lam := by rw [gram_rot U hU, hdiag]
  have hlam : ∀ j, lam j = gsq (MvPolynomial.pderiv j R) := fun j => by
    have := congrFun (congrFun hgR j) j
    rw [Matrix.diagonal_apply_eq] at this
    rw [← this, gsq_eq]; rfl
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    rw [hlam]; exact integral_nonneg fun x => sq_nonneg _
  have ht1 : (gram Q).trace = ∑ j, lam j := by
    rw [hback, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.trace_diagonal]
  have ht2 : (gram Q * gram Q).trace = ∑ j, lam j ^ 2 := by
    have : gram Q * gram Q = U * (Matrix.diagonal lam * Matrix.diagonal lam) * U.transpose := by
      rw [hback]
      calc _ = U * Matrix.diagonal lam * (U.transpose * U) * Matrix.diagonal lam * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact sum_congr rfl fun j _ => by ring
  obtain ⟨hb1, hb2⟩ := trace_bounds D Q hQ
  have hVpos : 0 < gvar Q := lt_of_le_of_ne (gvar_nonneg Q) (Ne.symm hV)
  have hT : 0 < ∑ j, lam j := by rw [← ht1]; linarith
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.1 h] at hT; simp at hT
  obtain ⟨k, -, hk⟩ := exists_max_image univ lam hne
  have hsq : ∑ j, lam j ^ 2 ≤ lam k * ∑ j, lam j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by nlinarith [hk j hj, hlam0 j]
  unfold Planar at hpl
  rw [ht1, ht2] at hpl
  have hl : (1 - δ) * ∑ j, lam j ≤ lam k := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hT
    nlinarith
  rw [ht1] at hb1 hb2
  have hrid := rot_ridge U hUU k (axis D k R)
  have hrot : rotP U (Q - ridge (fun i => U i k) (axis D k R)) =
      R - Polynomial.aeval (MvPolynomial.X k) (axis D k R) := by
    rw [← hrid]; exact map_sub (MvPolynomial.aeval fun i => linP (U i)) _ _
  obtain ⟨ha1, ha2⟩ := axis_error D k R hR
  rw [← hrot, gsq_rot U hU] at ha1 ha2
  rw [← hrid, gsq_rot U hU, gsq_rot U hU] at ha2
  have htrans : ∑ j ∈ univ.erase k, gsq (MvPolynomial.pderiv j R) = (∑ j, lam j) - lam k := by
    simp_rw [← hlam]
    rw [← add_sum_erase _ _ (mem_univ k)]; ring
  rw [htrans] at ha1
  refine ⟨fun i => U i k, lam k, axis D k R, ?_, ?_, axis_degree D k R, ?_, ?_, ha2, ?_⟩
  · have := congrFun (congrFun hUU k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp_rw [Matrix.transpose_apply] at this
    simpa [pow_two] using this
  · exact hsym.mulVec_eigenvectorBasis k
  · nlinarith
  · have h1 : (∑ j, lam j) - lam k ≤ δ * ∑ j, lam j := by linarith
    have h2 : δ * ∑ j, lam j ≤ δ * (D * gvar Q) := mul_le_mul_of_nonneg_left hb2 hδ0
    linarith
  · intro i
    have h1 : gsq (MvPolynomial.pderiv i Q) = ∑ j, lam j * U i j ^ 2 := by
      have := congrFun (congrFun hback i) i
      rw [gsq_eq]
      refine Eq.trans this ?_
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    rw [h1]
    exact single_le_sum (f := fun j => lam j * U i j ^ 2)
      (fun j _ => mul_nonneg (hlam0 j) (sq_nonneg _)) (mem_univ k)

#print axioms one_direction
end
end Sharp
