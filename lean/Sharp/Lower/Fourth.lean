import Sharp.Lower.HermiteStatements
import Sharp.Lower.Moments

/-! The Gaussian part of §1.2. The fourth moment bound is deduced from its sign
version by replacing each Gaussian by a normalized sum of fresh signs. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

/-- The bound on the cube, proved in `Sharp/Fourth.lean` as `sign_fourth`. -/
def SignFourth : Prop := ∀ (n D : ℕ) (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ D →
  (𝔼 x, MvPolynomial.eval (coord x) p ^ 4) ≤ 9 ^ D * (𝔼 x, MvPolynomial.eval (coord x) p ^ 2) ^ 2

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Block sums of signs. -/
def blk (N : ℕ) (x : ι → Cube N) (i : ι) : ℝ := clin (fun _ => (√(N : ℝ))⁻¹) (x i)

theorem expect_prod_cube (N : ℕ) (F : ι → Cube N → ℝ) :
    𝔼 x : ι → Cube N, ∏ i, F i (x i) = ∏ i, 𝔼 y, F i y := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  simp [Fintype.card_pi]

theorem moment_seq (k : ℕ) :
    Tendsto (fun N : ℕ => cm (fun _ : Fin N => (√(N : ℝ))⁻¹) k) atTop (𝓝 (gmom k)) := by
  obtain ⟨K, hK, h⟩ := moment_gap k
  have hz : Tendsto (fun N : ℕ => gmom k - K / N) atTop (𝓝 (gmom k - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  rw [sub_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with N hN <;>
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
  all_goals
    have hs : ∑ _i : Fin N, ((√(N : ℝ))⁻¹) ^ 2 = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hN'.le]
      field_simp
    have hg : gm (fun _ : Fin N => (√(N : ℝ))⁻¹) k = gmom k := by rw [gm_eq, hs]; simp
  · have h1 : (√(N : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))
    have := h (√(N : ℝ))⁻¹ (by positivity) h1 N (fun _ => (√(N : ℝ))⁻¹) hs.le
      (fun i => by rw [abs_of_nonneg (by positivity)])
    rw [hg, inv_pow, Real.sq_sqrt hN'.le, ← div_eq_mul_inv] at this
    linarith
  · have := (cm_le_gm N (fun _ => (√(N : ℝ))⁻¹) k).2
    rwa [hg] at this

/-- Every polynomial moment of the block sums converges. -/
theorem blk_tendsto (P : MvPolynomial ι ℝ) :
    Tendsto (fun N : ℕ => 𝔼 x : ι → Cube N, MvPolynomial.eval (blk N x) P) atTop
      (𝓝 (∫ x, MvPolynomial.eval x P ∂gauss ι)) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [map_add, expect_add_distrib]
    rw [integral_add (integrable_poly p) (integrable_poly q)]
    exact hp.add hq
  | monomial k a =>
    rw [integral_monomial]
    simp_rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← mul_expect]
    refine Tendsto.const_mul a ?_
    have e : ∀ N : ℕ, 𝔼 x : ι → Cube N, ∏ i, blk N x i ^ k i =
        ∏ i, cm (fun _ : Fin N => (√(N : ℝ))⁻¹) (k i) := fun N =>
      expect_prod_cube N fun i y => clin (fun _ => (√(N : ℝ))⁻¹) y ^ k i
    simp_rw [e]
    exact tendsto_finsetProd _ fun i _ => moment_seq (k i)

/-- Substituting affine polynomials does not raise the degree. -/
theorem subst_degree {κ : Type} (B : ι → MvPolynomial κ ℝ) (hB : ∀ i, (B i).totalDegree ≤ 1)
    (Q : MvPolynomial ι ℝ) : (MvPolynomial.aeval B Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have := MvPolynomial.le_totalDegree hk
  rw [Finsupp.sum_fintype _ _ fun i => rfl] at this
  refine le_trans (sum_le_sum fun i _ => ?_) this
  exact (MvPolynomial.totalDegree_pow _ _).trans (by have := hB i; nlinarith)

theorem eval_subst {κ : Type} (B : ι → MvPolynomial κ ℝ) (x : κ → ℝ) (Q : MvPolynomial ι ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval B Q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (B i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem blk_fourth (H : SignFourth) (D N : ℕ) (Q : MvPolynomial ι ℝ) (hQ : Q.totalDegree ≤ D) :
    𝔼 x : ι → Cube N, MvPolynomial.eval (blk N x) (Q ^ 4) ≤
      9 ^ D * (𝔼 x : ι → Cube N, MvPolynomial.eval (blk N x) (Q ^ 2)) ^ 2 := by
  let e : ι × Fin N ≃ Fin (Fintype.card (ι × Fin N)) := Fintype.equivFin _
  let B : ι → MvPolynomial (Fin (Fintype.card (ι × Fin N))) ℝ := fun i =>
    ∑ j, MvPolynomial.C (√(N : ℝ))⁻¹ * MvPolynomial.X (e (i, j))
  have hB : ∀ i, (B i).totalDegree ≤ 1 := fun i =>
    MvPolynomial.totalDegree_finsetSum_le fun j _ => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have h := H _ D (MvPolynomial.aeval B Q) ((subst_degree B hB Q).trans hQ)
  let E : Cube (Fintype.card (ι × Fin N)) ≃ (ι → Cube N) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry ι (Fin N) Bool)
  have hev : ∀ x, MvPolynomial.eval (coord x) (MvPolynomial.aeval B Q) =
      MvPolynomial.eval (blk N (E x)) Q := by
    intro x
    have h1 : (fun i => MvPolynomial.eval (coord x) (B i)) = blk N (E x) := by
      funext i
      simp only [B, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, blk, clin, lin]
      rfl
    rw [← h1]
    exact eval_subst B _ Q
  have hk : ∀ k : ℕ, 𝔼 x, MvPolynomial.eval (coord x) (MvPolynomial.aeval B Q) ^ k =
      𝔼 x : ι → Cube N, MvPolynomial.eval (blk N x) (Q ^ k) := fun k =>
    Fintype.expect_equiv E _ _ fun x => by rw [hev, map_pow]
  rw [hk, hk] at h
  exact h

theorem gauss_fourth (H : SignFourth) : GaussFourth ι := by
  intro D Q hQ
  have h4 := blk_tendsto (Q ^ 4)
  have h2 := ((blk_tendsto (Q ^ 2)).pow 2).const_mul ((9 : ℝ) ^ D)
  have h := le_of_tendsto_of_tendsto' h4 h2 fun N => blk_fourth H D N Q hQ
  simpa only [map_pow, gsq] using h
end

theorem lower_tail : LowerTail := by
  intro Ω _ μ _ U hU hL
  set m := ∫ y, U y ∂μ
  have hi : Integrable U μ := hL.integrable (by norm_num)
  have hi2 : Integrable (fun x => U x ^ 2) μ := hL.integrable_sq
  have hm : 0 ≤ m := integral_nonneg hU
  obtain ⟨V, hVm, hV⟩ := hL.aestronglyMeasurable.aemeasurable
  set A := toMeasurable μ {x | m / 2 ≤ U x}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAμ : μ.real A = μ.real {x | m / 2 ≤ U x} := by
    unfold Measure.real; rw [measure_toMeasurable]
  have hAs : ∀ x, m / 2 ≤ U x → x ∈ A := fun x hx => subset_toMeasurable _ _ hx
  set B := ∫ x, A.indicator U x ∂μ
  have hiA : Integrable (A.indicator U) μ := hi.indicator hA
  have hB : m / 2 ≤ B := by
    have h1 : m ≤ ∫ x, (A.indicator U x + m / 2) ∂μ := by
      refine integral_mono hi (hiA.add (integrable_const _)) fun x => ?_
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx]; linarith
      · simp only [Set.indicator_of_notMem hx, zero_add]
        exact (not_le.1 fun h => hx (hAs x h)).le
    rw [integral_add hiA (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith
  have hq : ∀ t : ℝ, 0 ≤ μ.real A * (t * t) + (-2 * B) * t + ∫ x, U x ^ 2 ∂μ := by
    intro t
    have i1 : Integrable (fun x => t ^ 2 * A.indicator (1 : Ω → ℝ) x) μ :=
      ((integrable_const (1:ℝ)).indicator hA).const_mul _
    have h : 0 ≤ ∫ x, (U x ^ 2 - 2 * t * A.indicator U x + t ^ 2 * A.indicator (1 : Ω → ℝ) x) ∂μ := by
      refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, Pi.zero_apply]; nlinarith [sq_nonneg (U x - t)]
      · simp only [Set.indicator_of_notMem hx, Pi.zero_apply]; nlinarith [sq_nonneg (U x)]
    have i2 : Integrable (fun x => U x ^ 2 - 2 * t * A.indicator U x) μ :=
      hi2.sub (hiA.const_mul _)
    rw [integral_add i2 i1, integral_sub hi2 (hiA.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_one hA] at h
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← hAμ]
  nlinarith

#print axioms gauss_fourth
#print axioms lower_tail
end
end Sharp
