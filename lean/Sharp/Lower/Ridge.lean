import Sharp.Lower.Multilinear

/-! §6.1. Closeness to a polynomial of one regular linear form passes from
Gaussian space to the cube, with an explicit rate and no sequences. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

/-- §6.1 in quantitative form. For coefficientwise bounded `h` the last integral
is bounded, so both errors tend to zero with `τ` and the Gaussian distance. -/
def RidgeTransfer : Prop := ∀ D : ℕ, ∃ K : ℝ, 0 ≤ K ∧
  ∀ (n : ℕ) (a : Fin n → ℝ) (τ : ℝ) (h : Polynomial ℝ) (q : MvPolynomial (Fin n) ℝ),
    0 ≤ τ → τ ≤ 1 → ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) → h.natDegree ≤ D →
    Multi q → q.totalDegree ≤ D →
      𝔼 x, (MvPolynomial.eval (coord x) q - h.eval (clin a x)) ^ 2 ≤
        2 * gsq (q - ridge a h) + K * τ ^ 2 * ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ridge_degree (a : ι → ℝ) (h : Polynomial ℝ) : (ridge a h).totalDegree ≤ h.natDegree := by
  unfold ridge
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
  have := linP_degree a
  have := mem_range.1 hj
  nlinarith

theorem pderiv_ridge (a : ι → ℝ) (h : Polynomial ℝ) (i : ι) :
    MvPolynomial.pderiv i (ridge a h) = a i • ridge a (Polynomial.derivative h) := by
  unfold ridge
  rw [Derivation.map_aeval, pderiv_linP, MvPolynomial.smul_eq_C_mul, smul_eq_mul, mul_comm]

theorem gsq_ridge (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) (h : Polynomial ℝ) :
    gsq (ridge a h) = ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1 := by
  unfold gsq
  simp_rw [eval_ridge]
  rw [integral_lin a (fun t => h.eval t ^ 2) (h.continuous.pow 2).measurable, ha, Real.toNNReal_one]

theorem gsq_smul (c : ℝ) (Q : MvPolynomial ι ℝ) : gsq (c • Q) = c ^ 2 * gsq Q := by
  rw [gsq_eq, ip_smul, ip_comm, ip_smul, gsq_eq]; ring

theorem ridge_second (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) {τ : ℝ} (hτ : ∀ i, |a i| ≤ τ)
    (h : Polynomial ℝ) :
    ∑ i, gsq (MvPolynomial.pderiv i (MvPolynomial.pderiv i (ridge a h))) ≤
      τ ^ 2 * ∫ t, (Polynomial.derivative (Polynomial.derivative h)).eval t ^ 2
        ∂gaussianReal 0 1 := by
  set I := ∫ t, (Polynomial.derivative (Polynomial.derivative h)).eval t ^ 2 ∂gaussianReal 0 1
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  have e : ∀ i, gsq (MvPolynomial.pderiv i (MvPolynomial.pderiv i (ridge a h))) =
      a i ^ 2 * (a i ^ 2 * I) := fun i => by
    rw [pderiv_ridge, Derivation.map_smul, pderiv_ridge, gsq_smul, gsq_smul, gsq_ridge a ha]
  simp_rw [e]
  calc _ ≤ ∑ i, a i ^ 2 * (τ ^ 2 * I) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ?_ hI) (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hτ i) 2
    _ = _ := by rw [← sum_mul, ha, one_mul]

theorem ip_smul_right (c : ℝ) (P Q : MvPolynomial ι ℝ) : ip P (c • Q) = c * ip P Q := by
  rw [ip_comm, ip_smul, ip_comm]

/-- The ridge of `He_l` lies in level `l`. -/
theorem num_ridge (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) (l : ℕ) :
    numL (ridge a (He l)) = (l : ℝ) • ridge a (He l) := by
  have h1 : numL (ridge a (He l)) = linP a * ridge a (Polynomial.derivative (He l)) -
      ridge a (Polynomial.derivative (Polynomial.derivative (He l))) := by
    rw [numL_apply, sum_sub_distrib]
    simp_rw [pderiv_ridge, Derivation.map_smul, pderiv_ridge, smul_smul]
    congr 1
    · unfold linP; rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc]
    · rw [← sum_smul]
      simp_rw [← pow_two]; rw [ha, one_smul]
  have h2 := congrArg (Polynomial.aeval (linP a)) (He_number l)
  rw [map_sub, map_mul, Polynomial.aeval_X, map_smul] at h2
  rw [h1]; exact h2

theorem hcoef_ridge (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) (l : ℕ) (ν : ι → ℕ)
    (hν : ∑ i, ν i ≠ l) : hcoef (ridge a (He l)) ν = 0 := by
  have h1 := grad_ip (HeM ν) (ridge a (He l))
  have h2 := grad_ip (ridge a (He l)) (HeM ν)
  have h3 : ∑ i, ip (MvPolynomial.pderiv i (HeM ν)) (MvPolynomial.pderiv i (ridge a (He l))) =
      ∑ i, ip (MvPolynomial.pderiv i (ridge a (He l))) (MvPolynomial.pderiv i (HeM ν)) :=
    sum_congr rfl fun i _ => ip_comm _ _
  rw [h1, h2, num_ridge a ha, num_HeM, ip_smul_right, ip_smul_right, ip_comm (HeM ν)] at h3
  have h4 : ((l : ℝ) - ((∑ i, ν i : ℕ) : ℝ)) * ip (ridge a (He l)) (HeM ν) = 0 := by linarith
  have h5 : (l : ℝ) - ((∑ i, ν i : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hν.symm
  unfold hcoef
  rw [show (∫ x, MvPolynomial.eval x (ridge a (He l)) * MvPolynomial.eval x (HeM ν) ∂gauss ι) =
    ip (ridge a (He l)) (HeM ν) from rfl, (mul_eq_zero.1 h4).resolve_left h5, zero_div]

theorem hcoef_add (P Q : MvPolynomial ι ℝ) (ν : ι → ℕ) :
    hcoef (P + Q) ν = hcoef P ν + hcoef Q ν := by
  unfold hcoef
  rw [← add_div]; congr 1
  exact map_add ((ipL (ι := ι)).flip (HeM ν)) P Q

theorem hcoef_smul (c : ℝ) (P : MvPolynomial ι ℝ) (ν : ι → ℕ) :
    hcoef (c • P) ν = c * hcoef P ν := by
  unfold hcoef
  rw [← mul_div_assoc]; congr 1
  exact map_smul ((ipL (ι := ι)).flip (HeM ν)) c P

/-- The multiplier as a linear map. -/
def dgL (D : ℕ) (m : (ι → ℕ) → ℝ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun := dg D m
  map_add' P Q := by
    unfold dg; rw [← sum_add_distrib]
    exact sum_congr rfl fun ν _ => by rw [hcoef_add, mul_add, add_smul]
  map_smul' c P := by
    unfold dg; rw [smul_sum]
    exact sum_congr rfl fun ν _ => by
      rw [hcoef_smul, smul_smul, RingHom.id_apply]; congr 1; ring
end

/-! ### Moments of univariate polynomials -/

theorem uni_gap (p : Polynomial ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (a : Fin n → ℝ) (τ : ℝ),
    0 ≤ τ → τ ≤ 1 → ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) →
      |𝔼 x, p.eval (clin a x) - ∫ t, p.eval t ∂gaussianReal 0 1| ≤ K * τ ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K, hK, h⟩ := hp
    obtain ⟨L, hL, h'⟩ := hq
    refine ⟨K + L, by linarith, fun n a τ h0 h1 ha hτ => ?_⟩
    simp only [Polynomial.eval_add]
    rw [expect_add_distrib, integral_add (integrable_uni p) (integrable_uni q), add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [h n a τ h0 h1 ha hτ, h' n a τ h0 h1 ha hτ])
  | monomial k c =>
    obtain ⟨K, hK, h⟩ := moment_gap k
    refine ⟨|c| * K, by positivity, fun n a τ h0 h1 ha hτ => ?_⟩
    simp only [Polynomial.eval_monomial]
    rw [← mul_expect, integral_const_mul, ← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have h2 := h τ h0 h1 n a ha.le hτ
    have h3 := (cm_le_gm n a k).2
    have h4 : gm a k = gmom k := by rw [gm_eq, ha]; simp
    rw [h4] at h2 h3
    change |cm a k - gmom k| ≤ _
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2

/-- Univariate Hermite expansion with its norm. -/
theorem uni_expand (D : ℕ) (h : Polynomial ℝ) (hD : h.natDegree ≤ D) : ∃ c : ℕ → ℝ,
    h = ∑ l ∈ range (D + 1), c l • He l ∧
      ∑ l ∈ range (D + 1), c l ^ 2 ≤ ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1 := by
  have hspan : ∃ c : ℕ → ℝ, h = ∑ l ∈ range (D + 1), c l • He l := by
    choose b hb using pow_expand
    refine ⟨fun l => ∑ k ∈ range (D + 1), h.coeff k * (if l ≤ k then b k l else 0), ?_⟩
    have h1 : h = ∑ k ∈ range (D + 1), h.coeff k • (Polynomial.X ^ k : Polynomial ℝ) := by
      conv_lhs => rw [h.as_sum_range' (D + 1) (by omega)]
      exact sum_congr rfl fun k _ => by rw [Polynomial.smul_X_eq_monomial]
    conv_lhs => rw [h1]
    simp_rw [sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [hb k, smul_sum]
    have hs : range (k + 1) ⊆ range (D + 1) := range_subset_range.2 (by
      have := mem_range.1 hk; omega)
    refine sum_subset_zero_on_sdiff hs (fun l hl => ?_) fun l hl => ?_
    · have : ¬ l ≤ k := fun h => (mem_sdiff.1 hl).2 (mem_range.2 (by omega))
      rw [if_neg this, mul_zero, zero_smul]
    · rw [if_pos (by have := mem_range.1 hl; omega), smul_smul]
  obtain ⟨c, hc⟩ := hspan
  refine ⟨c, hc, ?_⟩
  have hi : ∀ l m, Integrable (fun t => (He l).eval t * (He m).eval t) (gaussianReal 0 1) :=
    fun l m => by
      have := integrable_uni (He l * He m)
      simp only [Polynomial.eval_mul] at this; exact this
  have e : ∀ t, h.eval t ^ 2 = ∑ l ∈ range (D + 1), ∑ m ∈ range (D + 1),
      c l * c m * ((He l).eval t * (He m).eval t) := fun t => by
    conv_lhs => rw [hc]
    rw [Polynomial.eval_finsetSum, pow_two, sum_mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => (hi l m).const_mul _]
  refine sum_le_sum fun l hl => ?_
  rw [integral_finsetSum _ fun m _ => (hi l m).const_mul _]
  simp_rw [integral_const_mul, He_ortho, mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos hl]
  have : (1:ℝ) ≤ l.factorial := by exact_mod_cast l.factorial_pos
  nlinarith [sq_nonneg (c l)]

/-! ### One Hermite ridge -/

theorem hermite_ridge (D l : ℕ) (hl : l ≤ D) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ) (a : Fin n → ℝ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) →
      𝔼 x, (MvPolynomial.eval (coord x) (ridge a (He l)) -
        MvPolynomial.eval (coord x) (dg D sf (ridge a (He l)))) ^ 2 ≤ K * τ ^ 2 := by
  obtain ⟨K, hK, hgap⟩ := uni_gap (He l ^ 2)
  set I := ∫ t, (Polynomial.derivative (Polynomial.derivative (He l))).eval t ^ 2 ∂gaussianReal 0 1
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  refine ⟨K + I, by linarith, fun n a τ h0 h1 ha hτ => ?_⟩
  set R := ridge a (He l)
  set B := dg D sf R
  have hR : R.totalDegree ≤ D := (ridge_degree a _).trans ((He_degree l).trans hl)
  have hB : Multi B := multi_dg D R
  have hBR : cip B R = gsq B := by
    rw [cip_top l hB (fun k hk => ?_) ((ridge_degree a _).trans (He_degree l))]
    · have h2 := ip_dg D sf (fun _ => 1) R
      rw [← expand_idx D R hR] at h2
      rw [show ip B (ridge a (He l)) = _ from h2, gsq_dg]
      exact sum_congr rfl fun ν _ => by unfold sf; split_ifs <;> ring
    · by_contra hc
      exact (dg_sf_support D R k hk).2 (hcoef_ridge a ha l k hc)
  have hBB : cip B B = gsq B := by rw [cip_multi hB hB, gsq_eq]
  have e : 𝔼 x, (MvPolynomial.eval (coord x) R - MvPolynomial.eval (coord x) B) ^ 2 =
      𝔼 x, (He l ^ 2).eval (clin a x) - gsq B := by
    have : ∀ x : Cube n, (MvPolynomial.eval (coord x) R - MvPolynomial.eval (coord x) B) ^ 2 =
        (He l ^ 2).eval (clin a x) - 2 * (MvPolynomial.eval (coord x) B * MvPolynomial.eval (coord x) R)
          + MvPolynomial.eval (coord x) B * MvPolynomial.eval (coord x) B := fun x => by
      have : (He l ^ 2).eval (clin a x) = MvPolynomial.eval (coord x) R ^ 2 := by
        rw [eval_ridge, Polynomial.eval_pow]; rfl
      rw [this]; ring
    simp_rw [this]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect]
    change _ - 2 * cip B R + cip B B = _
    rw [hBR, hBB]; ring
  rw [e]
  have g1 := (abs_le.1 (hgap n a τ h0 h1 ha hτ)).2
  have g2 := proj_loss D R hR
  have g3 := ridge_second a ha hτ (He l)
  have g4 : gsq R = ∫ t, (He l ^ 2).eval t ∂gaussianReal 0 1 := by
    rw [gsq_ridge a ha]; simp_rw [Polynomial.eval_pow]
  rw [← g4] at g1
  change _ ≤ τ ^ 2 * I at g3
  linarith

theorem ridge_transfer : RidgeTransfer := by
  intro D
  have hex : ∀ l : ℕ, ∃ K : ℝ, 0 ≤ K ∧ (l ≤ D → ∀ (n : ℕ) (a : Fin n → ℝ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) →
      𝔼 x, (MvPolynomial.eval (coord x) (ridge a (He l)) -
        MvPolynomial.eval (coord x) (dg D sf (ridge a (He l)))) ^ 2 ≤ K * τ ^ 2) := fun l => by
    by_cases hl : l ≤ D
    · obtain ⟨K, hK, h⟩ := hermite_ridge D l hl
      exact ⟨K, hK, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hl⟩
  choose K hK hKb using hex
  refine ⟨2 * ∑ l ∈ range (D + 1), K l, by
    have := sum_nonneg fun l (_ : l ∈ range (D + 1)) => hK l
    linarith, fun n a τ h q h0 h1 ha hτ hD hm hq => ?_⟩
  obtain ⟨c, hc, hcs⟩ := uni_expand D h hD
  set I := ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  set R := ridge a h
  have hRd : R.totalDegree ≤ D := (ridge_degree a h).trans hD
  have hR : R = ∑ l ∈ range (D + 1), c l • ridge a (He l) := by
    show Polynomial.aeval (linP a) h = _
    conv_lhs => rw [hc]
    rw [map_sum]; exact sum_congr rfl fun l _ => map_smul _ _ _
  have hB : dg D sf R = ∑ l ∈ range (D + 1), c l • dg D sf (ridge a (He l)) := by
    rw [hR]
    exact (map_sum (dgL D sf) _ _).trans (sum_congr rfl fun l _ => map_smul (dgL D sf) _ _)
  set P := dg D sf R
  have b1 : 𝔼 x, (MvPolynomial.eval (coord x) q - MvPolynomial.eval (coord x) P) ^ 2 ≤
      gsq (q - R) := by
    have hd : Multi (q - P) := fun k hk i => by
      rcases mem_union.1 (MvPolynomial.support_sub _ q P hk) with h | h
      · exact hm k h i
      · exact multi_dg D R k h i
    have := cip_multi hd hd
    rw [← gsq_eq] at this
    refine le_trans (le_of_eq ?_) (proj_contract D q R hq hRd hm)
    rw [← this]; unfold cip
    exact expect_congr rfl fun x _ => by rw [map_sub]; ring
  have b2 : 𝔼 x, (MvPolynomial.eval (coord x) P - MvPolynomial.eval (coord x) R) ^ 2 ≤
      I * ((∑ l ∈ range (D + 1), K l) * τ ^ 2) := by
    let E : ℕ → Cube n → ℝ := fun l x => MvPolynomial.eval (coord x) (ridge a (He l)) -
      MvPolynomial.eval (coord x) (dg D sf (ridge a (He l)))
    have hp : ∀ x : Cube n, (MvPolynomial.eval (coord x) P - MvPolynomial.eval (coord x) R) ^ 2 ≤
        I * ∑ l ∈ range (D + 1), E l x ^ 2 := fun x => by
      have e : MvPolynomial.eval (coord x) P - MvPolynomial.eval (coord x) R =
          -∑ l ∈ range (D + 1), c l * E l x := by
        rw [hB, hR, map_sum, map_sum, ← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval]; simp only [E]; ring
      rw [e, neg_sq]
      exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right hcs (sum_nonneg fun l _ => sq_nonneg _))
    refine (expect_le_expect fun x _ => hp x).trans ?_
    rw [← mul_expect, expect_sum_comm, sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun l hl =>
      hKb l (by have := mem_range.1 hl; omega) n a τ h0 h1 ha hτ) hI
  have hx : ∀ x : Cube n, (MvPolynomial.eval (coord x) q - h.eval (clin a x)) ^ 2 ≤
      2 * (MvPolynomial.eval (coord x) q - MvPolynomial.eval (coord x) P) ^ 2 +
        2 * (MvPolynomial.eval (coord x) P - MvPolynomial.eval (coord x) R) ^ 2 := fun x => by
    have : h.eval (clin a x) = MvPolynomial.eval (coord x) R := (eval_ridge a (coord x) h).symm
    rw [this]
    nlinarith [sq_nonneg (MvPolynomial.eval (coord x) q - 2 * MvPolynomial.eval (coord x) P +
      MvPolynomial.eval (coord x) R)]
  refine (expect_le_expect fun x _ => hx x).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  linarith

#print axioms ridge_transfer
end
end Sharp
