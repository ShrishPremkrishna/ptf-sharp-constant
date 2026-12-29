import Sharp.Lower.Statements
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Linear changes of variables for products of standard Gaussians. All of them
follow from the characteristic function. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

instance : IsProbabilityMeasure (gauss ι) := by unfold gauss; infer_instance

/-- Squared length of a functional. -/
def sq [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) : ℝ := ∑ i, L (Pi.single i 1) ^ 2

theorem charFunDual_gaussReal (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (((-(L 1) ^ 2 / 2 : ℝ)) : ℂ) := by
  have h : ∀ v : ℝ, L v = L 1 * v := fun v => by
    have := L.map_smul v 1; simpa [mul_comm] using this
  rw [charFunDual_apply]
  have := charFun_gaussianReal (μ := 0) (v := 1) (L 1)
  rw [charFun_apply_real] at this
  have e : (fun v : ℝ => Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) =
      fun v : ℝ => Complex.exp ((L 1 : ℂ) * v * Complex.I) := by
    funext v; rw [h v]; push_cast; rfl
  rw [e, this]
  congr 1; push_cast; ring

theorem charFunDual_gauss [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (gauss ι) L = Complex.exp ((-sq L / 2 : ℝ) : ℂ) := by
  unfold gauss
  rw [charFunDual_pi]
  simp_rw [charFunDual_gaussReal, ← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  simp [sq, neg_div, sum_div]

theorem dual_apply [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul]; congr 1
  rw [← Pi.single_smul]; simp

/-- A linear map between Gaussian spaces preserves the law if it preserves
squared lengths of functionals. -/
theorem gauss_map [DecidableEq ι] [DecidableEq κ] (T : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (h : ∀ L, sq (L.comp T) = sq L) : MeasurePreserving T (gauss ι) (gauss κ) := by
  refine ⟨T.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_map, charFunDual_gauss, charFunDual_gauss, h]

/-- Selecting and renaming coordinates: marginals and permutations. -/
theorem gauss_comp {e : κ → ι} (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (gauss ι) (gauss κ) := by
  classical
  let T : (ι → ℝ) →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (e k)
  refine gauss_map T fun L => ?_
  unfold sq
  have h1 : ∀ k, (L.comp T) (Pi.single (e k) 1) = L (Pi.single k 1) := by
    intro k
    show L (T _) = _
    congr 1; ext j
    simp [T, Pi.single_apply, he.eq_iff]
  have h2 : ∀ i, i ∉ Set.range e → (L.comp T) (Pi.single i 1) = 0 := by
    intro i hi
    show L (T _) = _
    rw [show T (Pi.single i 1) = 0 from ?_, map_zero]
    ext j
    have : e j ≠ i := fun h => hi ⟨j, h⟩
    simp [T, this]
  simp_rw [← h1]
  rw [← sum_image (s := univ) (g := e) (f := fun i => (L.comp T) (Pi.single i 1) ^ 2) he.injOn]
  refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
  rw [h2 i (by simpa using hi)]; ring

theorem gauss_lin [DecidableEq ι] : GaussLin ι := by
  intro a
  let T : (ι → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i
  have hT : lin a = T := by ext x; simp [lin, T]
  rw [hT]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_gauss]
  have h : ∀ v : ℝ, L v = L 1 * v := fun v => by
    have := L.map_smul v 1; simpa [mul_comm] using this
  have hs : sq (L.comp T) = L 1 ^ 2 * ∑ i, a i ^ 2 := by
    unfold sq
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (L.comp T) (Pi.single i 1) = L (T (Pi.single i 1)) from rfl, h]
    simp [T, Pi.single_apply]; ring
  have := charFun_gaussianReal (μ := 0) (v := Real.toNNReal (∑ i, a i ^ 2)) (L 1)
  rw [charFun_apply_real] at this
  rw [charFunDual_apply]
  have e : (fun v : ℝ => Complex.exp (((L v : ℝ) : ℂ) * Complex.I)) =
      fun v : ℝ => Complex.exp ((L 1 : ℂ) * v * Complex.I) := by
    funext v; rw [h v]; push_cast; rfl
  rw [e, this, hs]
  have hv : ((Real.toNNReal (∑ i, a i ^ 2) : NNReal) : ℂ) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    rw [show ((Real.toNNReal (∑ i, a i ^ 2) : NNReal) : ℂ) =
      (((Real.toNNReal (∑ i, a i ^ 2) : NNReal) : ℝ) : ℂ) from rfl,
      Real.coe_toNNReal _ (sum_nonneg fun i _ => sq_nonneg _)]
  rw [hv]; congr 1; push_cast; ring

theorem gauss_orthogonal [DecidableEq ι] : GaussOrthogonal ι := by
  intro U hU
  let T : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap U.mulVecLin
  refine gauss_map T fun L => ?_
  set l : ι → ℝ := fun i => L (Pi.single i 1)
  have h : ∀ j, (L.comp T) (Pi.single j 1) = Matrix.vecMul l U j := by
    intro j
    rw [show (L.comp T) (Pi.single j 1) = L (U.mulVec (Pi.single j 1)) from rfl, dual_apply]
    simp [Matrix.vecMul, dotProduct, l, mul_comm]
  unfold sq
  simp_rw [h]
  have h2 : ∀ v : ι → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp [dotProduct, pow_two]
  rw [h2, h2, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff ι ℝ).1 hU |> fun h => (by simpa using h : U * U.transpose = 1),
    Matrix.vecMul_one]

theorem gauss_mix [DecidableEq ι] : GaussMix ι := by
  intro c s hcs
  let T : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    c • ContinuousLinearMap.fst ℝ _ _ + s • ContinuousLinearMap.snd ℝ _ _
  refine ⟨T.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [show (fun z : (ι → ℝ) × (ι → ℝ) => c • z.1 + s • z.2) = T from rfl, charFunDual_map,
    charFunDual_prod, charFunDual_gauss, charFunDual_gauss, charFunDual_gauss, ← Complex.exp_add,
    ← Complex.ofReal_add]
  congr 2
  simp only [sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, T, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_zero, add_zero, zero_add, map_smul, smul_eq_mul, mul_pow,
    ← mul_sum]
  linear_combination (-(∑ i, L (Pi.single i 1) ^ 2) / 2) * hcs

theorem gauss_rotate [DecidableEq ι] : GaussRotate ι := by
  intro c s hcs
  let T : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    ContinuousLinearMap.prod
      (c • ContinuousLinearMap.fst ℝ _ _ + s • ContinuousLinearMap.snd ℝ _ _)
      (-s • ContinuousLinearMap.fst ℝ _ _ + c • ContinuousLinearMap.snd ℝ _ _)
  refine ⟨T.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [show (fun z : (ι → ℝ) × (ι → ℝ) => (c • z.1 + s • z.2, -s • z.1 + c • z.2)) = T from rfl,
    charFunDual_map, charFunDual_prod, charFunDual_prod]
  simp_rw [charFunDual_gauss, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have hL : ∀ u v, L (u, v) = L (u, 0) + L (0, v) := fun u v => by rw [← map_add]; simp
  have h1 : ∀ i, (L.comp T) (ContinuousLinearMap.inl ℝ _ _ (Pi.single i (1:ℝ))) =
      c * L (Pi.single i 1, 0) - s * L (0, Pi.single i 1) := by
    intro i
    show L (c • Pi.single i (1:ℝ) + s • (0 : ι → ℝ), -s • Pi.single i (1:ℝ) + c • (0 : ι → ℝ)) = _
    rw [hL, sub_eq_add_neg, ← neg_mul, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
    simp
  have h2 : ∀ i, (L.comp T) (ContinuousLinearMap.inr ℝ _ _ (Pi.single i (1:ℝ))) =
      s * L (Pi.single i 1, 0) + c * L (0, Pi.single i 1) := by
    intro i
    show L (c • (0 : ι → ℝ) + s • Pi.single i (1:ℝ), -s • (0 : ι → ℝ) + c • Pi.single i (1:ℝ)) = _
    rw [hL, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
    simp
  have key : sq ((L.comp T).comp (.inl ℝ _ _)) + sq ((L.comp T).comp (.inr ℝ _ _)) =
      sq (L.comp (.inl ℝ _ _)) + sq (L.comp (.inr ℝ _ _)) := by
    simp only [sq, ContinuousLinearMap.comp_apply] at h1 h2 ⊢
    simp_rw [h1, h2, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (L (Pi.single i 1, 0) ^ 2 + L (0, Pi.single i 1) ^ 2) * hcs
  linarith

theorem gauss_split [DecidableEq ι] : GaussSplit ι := by
  intro a ha
  let A : (ι → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i
  have hA : ∀ x, A x = lin a x := by intro x; simp [lin, A]
  let T : ℝ × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).smulRight a +
      (ContinuousLinearMap.snd ℝ _ _ - (A.comp (ContinuousLinearMap.snd ℝ _ _)).smulRight a)
  have hT : (fun z : ℝ × (ι → ℝ) => z.1 • a + (z.2 - lin a z.2 • a)) = T := by
    ext z i; simp [T, hA]
  rw [hT]
  refine ⟨T.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_map, charFunDual_prod, charFunDual_gauss, charFunDual_gauss,
    charFunDual_gaussReal, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have h1 : ((L.comp T).comp (.inl ℝ _ _)) (1:ℝ) = L a := by
    show L (T (1, 0)) = _
    rw [← hT]
    simp [lin]
  have h2 : ∀ i, ((L.comp T).comp (.inr ℝ _ _)) (Pi.single i (1:ℝ)) =
      L (Pi.single i 1) - a i * L a := by
    intro i
    show L (T (0, Pi.single i 1)) = _
    rw [← hT]
    simp [lin, Pi.single_apply]
  rw [h1]
  unfold sq
  simp_rw [h2, sub_sq, sum_add_distrib, sum_sub_distrib, mul_pow, ← sum_mul, ha]
  have : ∑ i, 2 * L (Pi.single i 1) * (a i * L a) = 2 * L a ^ 2 := by
    rw [pow_two]; nth_rewrite 3 [dual_apply L a]
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

#print axioms gauss_comp
#print axioms gauss_lin
#print axioms gauss_orthogonal
#print axioms gauss_mix
#print axioms gauss_rotate
#print axioms gauss_split
end
end Sharp
