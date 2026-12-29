import Sharp.Arc.Defs
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Pairs of independent standard normal vectors are invariant under `rot`. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Rotation of the plane, as a continuous linear map. -/
def rotPlane (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Real.cos s • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.sin s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.cos s • ContinuousLinearMap.snd ℝ ℝ ℝ - Real.sin s • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem charFunDual_gaussian (L : ℝ →L[ℝ] ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  have h : L = (InnerProductSpace.toDualMap ℝ ℝ (L 1)).toContinuousLinearMap := by
    ext; simp
  have h' : charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFun_eq_charFunDual_toDualMap]
    congr 1
  rw [h', charFun_gaussianReal]
  congr 1
  push_cast
  ring

theorem measurePreserving_rotPlane (s : ℝ) :
    MeasurePreserving (rotPlane s) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨(rotPlane s).continuous.measurable, ?_⟩
  have : IsProbabilityMeasure
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (rotPlane s)) :=
    Measure.isProbabilityMeasure_map (rotPlane s).continuous.aemeasurable
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  simp only [charFunDual_gaussian, ← Complex.exp_add]
  congr 1
  have hL (x y : ℝ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← L.map_smul, ← L.map_smul, ← L.map_add]
    simp
  have h1 : (((L.comp (rotPlane s)).comp (.inl ℝ ℝ ℝ)) 1 : ℝ) =
      Real.cos s * L (1, 0) - Real.sin s * L (0, 1) := by
    simp only [ContinuousLinearMap.comp_apply, rotPlane, ContinuousLinearMap.inl_apply]
    simp [hL (Real.cos s) (-Real.sin s)]
    ring
  have h2 : (((L.comp (rotPlane s)).comp (.inr ℝ ℝ ℝ)) 1 : ℝ) =
      Real.sin s * L (1, 0) + Real.cos s * L (0, 1) := by
    simp only [ContinuousLinearMap.comp_apply, rotPlane, ContinuousLinearMap.inr_apply]
    simp [hL (Real.sin s) (Real.cos s)]
  rw [h1, h2]
  have h3 := Real.cos_sq_add_sin_sq s
  have h4 : -((Real.cos s * L (1, 0) - Real.sin s * L (0, 1) : ℝ)) ^ 2 / 2 +
      -((Real.sin s * L (1, 0) + Real.cos s * L (0, 1) : ℝ)) ^ 2 / 2 =
      -(L (1, 0)) ^ 2 / 2 + -(L (0, 1)) ^ 2 / 2 := by
    linear_combination (-(L (1, 0)) ^ 2 / 2 - (L (0, 1)) ^ 2 / 2) * h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  exact_mod_cast h4

/-- Independent standard Gaussian vectors are invariant under rotation of the pair. -/
theorem rot_gaussian {ι : Type*} [Fintype ι] (s : ℝ) :
    let ν : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    MeasurePreserving (rot s) (ν.prod ν) (ν.prod ν) := by
  intro ν
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hp := measurePreserving_pi (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => measurePreserving_rotPlane s)
  have h := (he.comp hp).comp he.symm
  convert h using 1
  funext p
  ext i <;> simp [rot, rotPlane, MeasurableEquiv.arrowProdEquivProdArrow,
    Equiv.arrowProdEquivProdArrow, mul_comm]

end
end Sharp
