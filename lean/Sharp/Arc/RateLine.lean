import Sharp.Arc.Crossing
import Sharp.Arc.Subst

/-! Lemma 5.4: the limit of the crossing rate for a polynomial of one linear form. -/
namespace Sharp
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

theorem measurePreserving_lin {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    MeasurePreserving (lin a) (gauss ι) (gaussianReal 0 1) := by
  classical
  exact ⟨(continuous_lin a).measurable, by rw [gauss_lin, ha]; simp⟩

/-- Probability of strictly opposite signs at angle `θ` for one real polynomial. -/
def crossProb (H : Polynomial ℝ) (θ : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {p | H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0}

theorem measurableSet_cross (H : Polynomial ℝ) (θ : ℝ) : MeasurableSet
    {p : ℝ × ℝ | H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0} := by
  have h : Continuous fun p : ℝ × ℝ =>
      H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) :=
    (H.continuous.comp (by fun_prop)).mul (H.continuous.comp (by fun_prop))
  exact (isOpen_lt h continuous_const).measurableSet

theorem sgn_ne_of_mul_neg {a b : ℝ} (h : a * b < 0) : sgn a ≠ sgn b := by
  unfold sgn
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1.le, if_neg (not_le.2 h2)]; norm_num
  · rw [if_neg (not_le.2 h1), if_pos h2.le]; norm_num

theorem crossProb_le (H : Polynomial ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    crossProb H θ ≤ H.natDegree * θ / Real.pi := by
  have hpi := Real.pi_pos
  let a : Fin 1 → ℝ := fun _ => 1
  have ha : ∑ i, a i ^ 2 = 1 := by simp [a]
  have hl := measurePreserving_lin a ha
  have h := (hl.prod hl).measure_preimage (measurableSet_cross H θ).nullMeasurableSet
  rw [crossProb, Measure.real, ← h]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono fun p hp => ?_).trans (rotation_disagree _ measurePreserving_rot_gauss
    H.natDegree (ridge a H) (totalDegree_ridge a H) θ hθ)
  have hp' : H.eval (lin a p.1) * H.eval (lin a p.1 * Real.cos θ + lin a p.2 * Real.sin θ) < 0 := hp
  simp only [Set.mem_ofPred_eq, eval_ridge, lin_rot]
  exact sgn_ne_of_mul_neg hp'

theorem rate_ridge {ι : Type} [Fintype ι] (h : Polynomial ℝ) (β θ : ℝ) (a : ι → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) : rate β θ (ridge a h) =
      ∫ y, crossProb (displaced h β y) θ / (θ * cstar) ∂gaussianReal 0 1 := by
  have hc : Continuous fun p : ℝ × ℝ => (displaced h β p.1).eval p.2 := by
    simp only [eval_displaced]
    exact Complex.continuous_re.comp ((h.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop))
  let S : Set (ℝ × (ℝ × ℝ)) := {p | (displaced h β p.1).eval p.2.1 *
    (displaced h β p.1).eval (p.2.1 * Real.cos θ + p.2.2 * Real.sin θ) < 0}
  have hS : MeasurableSet S := by
    have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => (displaced h β p.1).eval p.2.1 *
        (displaced h β p.1).eval (p.2.1 * Real.cos θ + p.2.2 * Real.sin θ) :=
      (hc.comp (f := fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) (by fun_prop)).mul
        (hc.comp (f := fun p : ℝ × (ℝ × ℝ) =>
          (p.1, p.2.1 * Real.cos θ + p.2.2 * Real.sin θ)) (by fun_prop))
    exact (isOpen_lt h1 continuous_const).measurableSet
  have hl := measurePreserving_lin a ha
  have h1 := (hl.prod (hl.prod hl)).measure_preimage hS.nullMeasurableSet
  have h2 : {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
      cval β (ridge a h) p.2.1 p.1 * cval β (ridge a h) (rot θ p.2).1 p.1 < 0} =
      Prod.map (lin a) (Prod.map (lin a) (lin a)) ⁻¹' S := by
    ext p
    simp only [Set.mem_ofPred_eq, cval_ridge, lin_rot, Set.mem_preimage, S, Prod.map]
  rw [rate, h2, Measure.real, gauss3, h1, Measure.prod_apply hS, integral_div, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hS).aemeasurable
  · exact Eventually.of_forall fun y => measure_lt_top _ _

theorem displaced_ne_zero {h : Polynomial ℝ} (hh : h ≠ 0) (β y : ℝ) : displaced h β y ≠ 0 := by
  intro h0
  have hα : (0 : ℝ) < Real.sqrt (1 + β ^ 2) := by linarith [one_le_alpha β]
  -- the leading coefficient is that of `h` times a power of `α`
  set q : Polynomial ℂ := (h.map (algebraMap ℝ ℂ)).comp
    (Polynomial.C ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) * Polynomial.X +
      Polynomial.C (Complex.I * (β * y : ℝ))) with hq
  have hα' : ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hld := Polynomial.leadingCoeff_comp (p := h.map (algebraMap ℝ ℂ))
    (q := Polynomial.C ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) * Polynomial.X +
      Polynomial.C (Complex.I * (β * y : ℝ))) (by rw [Polynomial.natDegree_linear hα']; norm_num)
  rw [Polynomial.leadingCoeff_linear hα', Polynomial.leadingCoeff_map, ← hq, Complex.coe_algebraMap,
    Polynomial.natDegree_map, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hld
  have h1 : (displaced h β y).coeff q.natDegree = (q.coeff q.natDegree).re := by
    rw [displaced, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, ← hq]
    rw [Finset.sum_ite_eq' (Finset.range (q.natDegree + 1)) q.natDegree
      (fun k => (q.coeff k).re), if_pos (Finset.self_mem_range_succ _)]
  rw [h0, Polynomial.coeff_zero, Polynomial.coeff_natDegree, hld, Complex.ofReal_re] at h1
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hh) (pow_ne_zero _ hα.ne') h1.symm

/-- Lemma 5.4. -/
theorem rate_limit {ι : Type} [Fintype ι] (h : Polynomial ℝ) (hh : h ≠ 0) (β : ℝ) (a : ι → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) : Tendsto (fun θ : ℝ => rate β θ (ridge a h)) (𝓝[>] 0)
      (𝓝 (∫ y, zSum (displaced h β y) ∂gaussianReal 0 1)) := by
  have hpi := Real.pi_pos
  have hcs := cstar_pos
  simp only [rate_ridge h β _ a ha]
  have hc : Continuous fun p : ℝ × ℝ => (displaced h β p.1).eval p.2 := by
    simp only [eval_displaced]
    exact Complex.continuous_re.comp ((h.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => h.natDegree / (Real.pi * cstar)) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun θ => ?_
    have hS : MeasurableSet {p : ℝ × (ℝ × ℝ) | (displaced h β p.1).eval p.2.1 *
        (displaced h β p.1).eval (p.2.1 * Real.cos θ + p.2.2 * Real.sin θ) < 0} := by
      have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => (displaced h β p.1).eval p.2.1 *
          (displaced h β p.1).eval (p.2.1 * Real.cos θ + p.2.2 * Real.sin θ) :=
        (hc.comp (f := fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) (by fun_prop)).mul
          (hc.comp (f := fun p : ℝ × (ℝ × ℝ) =>
            (p.1, p.2.1 * Real.cos θ + p.2.2 * Real.sin θ)) (by fun_prop))
      exact (isOpen_lt h1 continuous_const).measurableSet
    exact ((measurable_measure_prodMk_left hS).ennreal_toReal.div_const _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : 0 < θ := hθ
    refine Eventually.of_forall fun y => ?_
    have h0 : 0 ≤ crossProb (displaced h β y) θ := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h1 := crossProb_le (displaced h β y) hθ'.le
    have h2 : ((displaced h β y).natDegree : ℝ) ≤ h.natDegree := by
      exact_mod_cast natDegree_displaced_le h β y
    rw [le_div_iff₀ hpi] at h1
    have h3 : crossProb (displaced h β y) θ * Real.pi ≤ h.natDegree * θ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hθ'.le)
    calc crossProb (displaced h β y) θ * (Real.pi * cstar)
        = crossProb (displaced h β y) θ * Real.pi * cstar := by ring
      _ ≤ h.natDegree * θ * cstar := mul_le_mul_of_nonneg_right h3 hcs.le
      _ = h.natDegree * (θ * cstar) := by ring
  · exact Eventually.of_forall fun y => crossing_limit _ (displaced_ne_zero hh β y)

end
end Sharp
