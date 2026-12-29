import Sharp.Mesh.Geometry
import Sharp.Mesh.Probability
import Sharp.Lower.GaussLinear

/-! The separation bound required by §§4.4 and 4.5. It suffices to have a
strictly positive dimension-free probability for either relative sign. Split
the Gaussian into the midpoint direction and its orthogonal complement, and
force a small positive value in the first direction and either sign of a
large value in the second. This bypasses polar coordinates. -/
namespace Sharp.Mesh
open MeasureTheory ProbabilityTheory Set Submodule
open scoped NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "γ" => gaussianReal 0 1
local notation "ν" => gauss (Fin n)

def proj (x : V) (u : Fin n → ℝ) : ℝ := lin (fun i => x i) u
def cut (x : V) (u : Fin n → ℝ) : ℝ := sgn (proj x u)

lemma measurable_proj (x : V) : Measurable (proj x) := by
  unfold proj lin
  fun_prop

lemma measurable_cut (x : V) : Measurable (cut x) := by
  unfold cut sgn
  exact Measurable.ite (measurableSet_le measurable_const (measurable_proj x))
    measurable_const measurable_const

lemma signed_cut (x : V) : signed (cut x) := fun _ => sgn_cases _

lemma proj_smul (x : V) (c : ℝ) (u : Fin n → ℝ) :
    proj (c • x) u = c * proj x u := by
  simp [proj, lin, Finset.mul_sum, mul_assoc]

lemma proj_inner (x y : V) :
    proj x (fun i => y i) = ⟪x,y⟫_ℝ := by
  simp [proj, lin, PiLp.inner_apply, mul_comm]

def redraw (a : V) (p : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => p.1 * a i + (p.2 i - proj a p.2 * a i)

lemma redraw_preserving {a : V} (ha : ‖a‖ = 1) :
    MeasurePreserving (redraw a) ((γ).prod ν) ν := by
  have hs : ∑ i, a i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, ha, one_pow]
  exact gauss_split (ι := Fin n) (fun i => a i) hs

lemma proj_redraw (x a : V) (p : ℝ × (Fin n → ℝ)) :
    proj x (redraw a p) =
      p.1 * ⟪a,x⟫_ℝ + (proj x p.2 - ⟪a,x⟫_ℝ * proj a p.2) := by
  rw [real_inner_comm x a, ← proj_inner]
  unfold redraw
  generalize proj a p.2 = b
  simp only [proj, lin, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma proj_redraw_unit {a : V} (ha : ‖a‖ = 1) (x : V) (p : ℝ × (Fin n → ℝ)) :
    proj x (redraw a p) = p.1 * ⟪a,x⟫_ℝ + proj (transverse a x) p.2 := by
  rw [proj_redraw, transverse, starProjection_orthogonal, sub_apply,
    starProjection_unit_singleton ℝ ha]
  have h (u v : V) : proj (u - v) p.2 = proj u p.2 - proj v p.2 := by
    simp [proj, lin, sub_mul, Finset.sum_sub_distrib]
  rw [h, proj_smul]
  rfl

lemma proj_unit_law {a : V} (ha : ‖a‖ = 1) : (ν).map (proj a) = γ := by
  have hs : ∑ i, a i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, ha, one_pow]
  change (ν).map (lin (fun i => a i)) = γ
  rw [gauss_lin, hs]
  simp

def smallRect (r : ℝ) : ℝ :=
  (γ).real (Ioo 0 r) * min ((γ).real (Ioo 1 2)) ((γ).real (Ioo (-2) (-1)))

lemma interval_pos {a b : ℝ} (h : a < b) : 0 < (γ).real (Ioo a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro he
  have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0) he
  rw [Real.volume_Ioo] at hv
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hv

lemma smallRect_pos {r : ℝ} (hr : 0 < r) : 0 < smallRect r :=
  mul_pos (interval_pos hr) (lt_min (interval_pos (by norm_num)) (interval_pos (by norm_num)))

lemma rectangle_le {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (r : ℝ) (I : Set ℝ) (hi : MeasurableSet I) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (h : ∀ p : ℝ × (Fin n → ℝ), p.1 ∈ Ioo 0 r → proj b p.2 ∈ I → redraw a p ∈ A) :
    (γ).real (Ioo 0 r) * (γ).real I ≤ (ν).real A := by
  have hm := (redraw_preserving ha).measure_preimage hA.nullMeasurableSet
  have he : ν (proj b ⁻¹' I) = γ I := by rw [← Measure.map_apply (measurable_proj b) hi, proj_unit_law hb]
  simp only [measureReal_def, ← hm, ← he, ← ENNReal.toReal_mul, ← Measure.prod_prod]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun p hp => h p hp.1 hp.2

lemma rate_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    rate μ f g = μ.real {u | f u ≠ g u} := by
  have h : (fun u => changes (f u) (g u)) =
      {u | f u ≠ g u}.indicator (1 : Ω → ℝ) := by
    funext u
    by_cases he : f u = g u <;> simp [indicator, changes, he]
  unfold rate
  rw [h]
  exact integral_indicator_one (measurableSet_eq_fun hf hg).compl

lemma direction {x : V} (hx : 0 < ‖x‖) :
    ∃ a : V, ‖a‖ = 1 ∧ x = ‖x‖ • a := by
  exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne'],
    (smul_inv_smul₀ hx.ne' _).symm⟩

lemma transverse_scaling {a z : V} (hz : z ≠ 0) (he : z = ‖z‖ • a) :
    transverse z = transverse a := by
  have eq : (ℝ ∙ z) = (ℝ ∙ a) := by
    conv_lhs => rw [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) a
  unfold transverse
  simp only [eq]

theorem separation_lower {x z : V} {r : ℝ} (hr : 0 < r) (hz : z ≠ 0)
    (hfar : far r z x) :
    smallRect r ≤ lineRate ν (cut z) (cut x) := by
  obtain ⟨hx, hf⟩ := hfar
  obtain ⟨a,ha,hza⟩ := direction (norm_pos_iff.mpr hz)
  rw [transverse_scaling hz hza] at hf
  have ht := (mul_pos hr hx).trans_le hf
  obtain ⟨b,hb,hb'⟩ := direction ht
  have hcut (p : ℝ × (Fin n → ℝ)) (h : p.1 ∈ Ioo 0 r) : cut z (redraw a p) = 1 := by
    unfold cut
    rw [hza, proj_smul, proj_redraw, real_inner_self_eq_norm_sq, ha]
    have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    simp [sgn, (mul_pos h0 h.1).le]
  have hsmall (p : ℝ × (Fin n → ℝ)) (h : p.1 ∈ Ioo 0 r) :
      |p.1 * ⟪a,x⟫_ℝ| < ‖transverse a x‖ := by
    rw [abs_mul, abs_of_pos h.1]
    have hv := abs_real_inner_le_norm a x
    rw [ha, one_mul] at hv
    exact (mul_le_mul_of_nonneg_left hv h.1.le).trans_lt
      ((mul_lt_mul_of_pos_right h.2 hx).trans_le hf)
  have hproj (p : ℝ × (Fin n → ℝ)) :
      proj x (redraw a p) = p.1 * ⟪a,x⟫_ℝ + ‖transverse a x‖ * proj b p.2 := by
    rw [proj_redraw_unit ha]
    conv_lhs => rw [hb', proj_smul]
  let A := {u | cut z u ≠ cut x u}
  have hA : MeasurableSet A := (measurableSet_eq_fun (measurable_cut z) (measurable_cut x)).compl
  rw [lineRate, rate_measure ν (measurable_cut z) (measurable_cut x)]
  change smallRect r ≤ min ((ν).real A) (1 - (ν).real A)
  rw [← show (ν).real Aᶜ = 1 - (ν).real A by simp [measureReal_compl hA]]
  refine le_min ?_ ?_
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg).trans
    refine rectangle_le ha hb _ _ measurableSet_Ioo hA ?_
    intro p hp hv
    have he : proj x (redraw a p) < 0 := by
      rw [hproj]
      linarith [(abs_lt.mp (hsmall p hp)).2, mul_lt_mul_of_pos_left hv.2 ht]
    change cut z (redraw a p) ≠ cut x (redraw a p)
    rw [hcut p hp]
    norm_num [cut, sgn, he.not_ge]
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) measureReal_nonneg).trans
    refine rectangle_le ha hb _ _ measurableSet_Ioo hA.compl ?_
    intro p hp hv
    have he : 0 < proj x (redraw a p) := by
      rw [hproj]
      linarith [(abs_lt.mp (hsmall p hp)).1, mul_lt_mul_of_pos_left hv.1 ht]
    change ¬cut z (redraw a p) ≠ cut x (redraw a p)
    rw [hcut p hp]
    simp [cut, sgn, he.le]

end
end Sharp.Mesh
