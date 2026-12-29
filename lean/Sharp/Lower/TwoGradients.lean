import Sharp.Lower.GradPair
import Sharp.Lower.ArcLaw
import Sharp.Arc.Subst

/-! §4.3. Nonplanar slices are detected by two gradients along an arc. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem pderiv_aeval_scaled (f : ι → MvPolynomial ι ℝ) (r : ℝ) (i : ι)
    (hf : ∀ j, MvPolynomial.pderiv i (f j) = if j = i then MvPolynomial.C r else 0)
    (P : MvPolynomial ι ℝ) : MvPolynomial.pderiv i (MvPolynomial.aeval f P) =
      MvPolynomial.C r * MvPolynomial.aeval f (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, MvPolynomial.aeval_X, hf, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.aeval_X]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, MvPolynomial.pderiv_X_self, map_one]; ring
    · rw [if_neg h, MvPolynomial.pderiv_X_of_ne h, map_zero]; ring

omit [Fintype ι] in
theorem pderiv_gslice (η : ℝ) (z : ι → ℝ) (P : MvPolynomial ι ℝ) (i : ι) :
    MvPolynomial.pderiv i (gslice η z P) = √η • gslice η z (MvPolynomial.pderiv i P) := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine pderiv_aeval_scaled _ _ i (fun j => ?_) P
  rw [map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_C_mul]
  by_cases h : j = i
  · subst h; rw [if_pos rfl, MvPolynomial.pderiv_X_self, mul_one]
  · rw [if_neg h, MvPolynomial.pderiv_X_of_ne h, mul_zero]

theorem grad_gslice (η : ℝ) (z w : ι → ℝ) (P : MvPolynomial ι ℝ) :
    grad (gslice η z P) w = √η • grad P (√(1 - η) • z + √η • w) := by
  ext i
  simp [grad, pderiv_gslice, MvPolynomial.smul_eval, eval_gslice]

theorem badPair_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (δ r : ℝ)
    (hr : 0 < r) (x y : E) : Mesh.badPair δ (r • x) (r • y) ↔ Mesh.badPair δ x y := by
  unfold Mesh.badPair
  have h4 : 0 < r ^ 4 := by positivity
  rw [smul_ne_zero_iff, smul_ne_zero_iff, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg hr.le]
  refine and_congr (by simp [hr.ne']) (and_congr (by simp [hr.ne']) ?_)
  rw [← mul_le_mul_iff_right₀ h4 (b := δ / 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2))]
  ring_nf

theorem two_gradients : TwoGradients := by
  intro D
  refine ⟨4 * 81 ^ D, by positivity, fun ι _ _ P δ η hP hδ hδ1 h0 h1 => ?_⟩
  set ν := gauss ι
  set F := {p : (ι → ℝ) × (ι → ℝ) | Mesh.badPair δ (grad P p.1) (grad P p.2)}
  have hF : MeasurableSet F := measurableSet_bad δ ((continuous_grad P).comp continuous_fst)
    ((continuous_grad P).comp continuous_snd)
  set T : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) :=
    fun p => (√(1 - η) • p.1 + √η • p.2.1, √(1 - η) • p.1 + √η • p.2.2)
  have hTc : Continuous T := by fun_prop
  have hSc : Continuous fun p : (ι → ℝ) × (ι → ℝ) => (p.1, (rot (Real.arccos (1 - η)) p).1) := by
    unfold rot; fun_prop
  -- the right side is the measure of the bad set in the triple product
  have hR : (ν.prod ν) {p | Mesh.badPair δ (grad P p.1) (grad P (rot (Real.arccos (1 - η)) p).1)} =
      (ν.prod (ν.prod ν)) (T ⁻¹' F) := by
    rw [← Measure.map_apply hTc.measurable hF, slice_arc_law h0.le h1.le,
      Measure.map_apply hSc.measurable hF]
    rfl
  set c := δ ^ 2 / (4 * 81 ^ D)
  have hc : 0 < c := by positivity
  set f : (ι → ℝ) → ENNReal := fun z => (ν.prod ν) (Prod.mk z ⁻¹' (T ⁻¹' F))
  have hf : Measurable f := measurable_measure_prodMk_left (hTc.measurable hF)
  have hsub : {z | ¬ Planar δ (gslice η z P)} ⊆ {z | ENNReal.ofReal c ≤ f z} := by
    intro z hz
    have h := bad_fraction D (gslice η z P) ((totalDegree_gslice η z P).trans hP) δ hδ hz
    have hs : {p : (ι → ℝ) × (ι → ℝ) | Mesh.badPair δ (grad (gslice η z P) p.1)
        (grad (gslice η z P) p.2)} = Prod.mk z ⁻¹' (T ⁻¹' F) := by
      ext p
      simp only [Set.mem_ofPred_eq, grad_gslice, badPair_smul δ √η (Real.sqrt_pos.2 h0)]
      rfl
    rw [hs] at h
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h
  have hm := mul_meas_ge_le_lintegral (μ := ν) hf (ENNReal.ofReal c)
  rw [← Measure.prod_apply (hTc.measurable hF), ← hR] at hm
  have h2 := (mul_le_mul_right (measure_mono (μ := ν) hsub) (ENNReal.ofReal c)).trans hm
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h3
  change c * ν.real _ ≤ (ν.prod ν).real _ at h3
  have h4 : 4 * 81 ^ D / δ ^ 2 = c⁻¹ := by simp [c]
  rw [h4, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h3

#print axioms two_gradients
end
end Sharp
