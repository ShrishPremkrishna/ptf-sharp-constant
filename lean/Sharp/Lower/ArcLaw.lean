import Sharp.Lower.GaussLinear
import Sharp.Arc.Gauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Two independent points of one random slice have the law of an arc pair. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two pairs built linearly from independent Gaussian vectors with the same covariance. -/
theorem slice_pair_law (c s a b : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) (ha : a = c ^ 2)
    (hb : a ^ 2 + b ^ 2 = 1) :
    ((gauss ι).prod ((gauss ι).prod (gauss ι))).map
      (fun p => (c • p.1 + s • p.2.1, c • p.1 + s • p.2.2)) =
    ((gauss ι).prod (gauss ι)).map (fun p => (p.1, a • p.1 + b • p.2)) := by
  let T : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    ContinuousLinearMap.prod
      (c • ContinuousLinearMap.fst ℝ _ _ +
        s • (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      (c • ContinuousLinearMap.fst ℝ _ _ +
        s • (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let S : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ _ _)
      (a • ContinuousLinearMap.fst ℝ _ _ + b • ContinuousLinearMap.snd ℝ _ _)
  change Measure.map T _ = Measure.map S _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_map, charFunDual_prod, charFunDual_prod, charFunDual_prod]
  simp_rw [charFunDual_gauss, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have hL : ∀ u v, L (u, v) = L (u, 0) + L (0, v) := fun u v => by rw [← map_add]; simp
  have hl : ∀ (r : ℝ) u, L (r • u, 0) = r * L (u, 0) := fun r u => by
    rw [← smul_eq_mul, ← map_smul]; simp
  have hr : ∀ (r : ℝ) u, L (0, r • u) = r * L (0, u) := fun r u => by
    rw [← smul_eq_mul, ← map_smul]; simp
  have t1 : ∀ i, ((L.comp T).comp (.inl ℝ _ _)) (Pi.single i (1:ℝ)) =
      c * L (Pi.single i 1, 0) + c * L (0, Pi.single i 1) := fun i => by
    show L (c • Pi.single i (1:ℝ) + s • (0 : ι → ℝ), c • Pi.single i (1:ℝ) + s • (0 : ι → ℝ)) = _
    rw [smul_zero, add_zero, hL, hl, hr]
  have t2 : ∀ i, (((L.comp T).comp (.inr ℝ _ _)).comp (.inl ℝ _ _)) (Pi.single i (1:ℝ)) =
      s * L (Pi.single i 1, 0) := fun i => by
    show L (c • (0 : ι → ℝ) + s • Pi.single i (1:ℝ), c • (0 : ι → ℝ) + s • (0 : ι → ℝ)) = _
    rw [smul_zero, smul_zero, add_zero, zero_add, hl]
  have t3 : ∀ i, (((L.comp T).comp (.inr ℝ _ _)).comp (.inr ℝ _ _)) (Pi.single i (1:ℝ)) =
      s * L (0, Pi.single i 1) := fun i => by
    show L (c • (0 : ι → ℝ) + s • (0 : ι → ℝ), c • (0 : ι → ℝ) + s • Pi.single i (1:ℝ)) = _
    rw [smul_zero, smul_zero, add_zero, zero_add, hr]
  have s1 : ∀ i, ((L.comp S).comp (.inl ℝ _ _)) (Pi.single i (1:ℝ)) =
      L (Pi.single i 1, 0) + a * L (0, Pi.single i 1) := fun i => by
    show L (Pi.single i (1:ℝ), a • Pi.single i (1:ℝ) + b • (0 : ι → ℝ)) = _
    rw [smul_zero, add_zero, hL, hr]
  have s2 : ∀ i, ((L.comp S).comp (.inr ℝ _ _)) (Pi.single i (1:ℝ)) =
      b * L (0, Pi.single i 1) := fun i => by
    show L ((0 : ι → ℝ), a • (0 : ι → ℝ) + b • Pi.single i (1:ℝ)) = _
    rw [smul_zero, zero_add, hr]
  have key : sq ((L.comp T).comp (.inl ℝ _ _)) + (sq (((L.comp T).comp (.inr ℝ _ _)).comp (.inl ℝ _ _))
      + sq (((L.comp T).comp (.inr ℝ _ _)).comp (.inr ℝ _ _))) =
      sq ((L.comp S).comp (.inl ℝ _ _)) + sq ((L.comp S).comp (.inr ℝ _ _)) := by
    unfold sq
    simp_rw [t1, t2, t3, s1, s2]
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    subst ha
    linear_combination (L (Pi.single i 1, 0) ^ 2 + L (0, Pi.single i 1) ^ 2) * h1 -
      L (0, Pi.single i 1) ^ 2 * hb
  linarith [key]

/-- The arc form, at angle `arccos (1 - η)`. -/
theorem slice_arc_law {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((gauss ι).prod ((gauss ι).prod (gauss ι))).map
      (fun p => (√(1 - η) • p.1 + √η • p.2.1, √(1 - η) • p.1 + √η • p.2.2)) =
    ((gauss ι).prod (gauss ι)).map (fun p => (p.1, (rot (Real.arccos (1 - η)) p).1)) := by
  have hc : Real.cos (Real.arccos (1 - η)) = 1 - η := Real.cos_arccos (by linarith) (by linarith)
  rw [slice_pair_law √(1 - η) √η (1 - η) (Real.sin (Real.arccos (1 - η)))
    (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]; ring)
    (Real.sq_sqrt (by linarith)).symm
    (by nlinarith [Real.sin_sq_add_cos_sq (Real.arccos (1 - η))])]
  congr 1
  funext p
  refine Prod.ext rfl ?_
  funext i
  simp only [rot, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end
end Sharp
