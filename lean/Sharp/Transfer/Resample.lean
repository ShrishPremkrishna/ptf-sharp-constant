import Sharp.Mask
import Sharp.Lower.Statements

/-! Drawing one coordinate again, for a Bernoulli mask, a sign vector and a
Gaussian vector. The other coordinates are never separated from it. -/
namespace Sharp.Transfer
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {n : ℕ}

lemma mask_resample (η : ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ T, mask η T * f T =
      ∑ T, mask η T * ((1-η) * f (T.erase i) + η * f (insert i T)) := by
  have hu : (univ : Finset (Finset (Fin n))) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i), powerset_univ]
  have hi : i ∉ (univ : Finset (Fin n)).erase i := notMem_erase i _
  rw [hu, sum_powerset_insert hi, sum_powerset_insert hi, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hT' := mem_powerset.mp hT
  have hiT : i ∉ T := fun h => hi (hT' h)
  have hc : T.card + 1 ≤ n := by
    have := card_le_card hT'
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    have := i.pos
    omega
  rw [erase_eq_of_notMem hiT, erase_insert hiT, insert_idem]
  unfold mask
  rw [card_insert_of_notMem hiT, show n - T.card = n - (T.card+1) + 1 by omega]
  ring

lemma cube_resample (i : Fin n) (f : Cube n → ℝ) :
    𝔼 z, f z = 𝔼 z, (f (Function.update z i true) + f (Function.update z i false)) / 2 := by
  have h : 𝔼 z, f z = 𝔼 z, f (flip i z) :=
    (Fintype.expect_equiv (Function.Involutive.toPerm (flip i) (fun z => by
      funext j; by_cases h : j = i
      · subst h; simp [flip]
      · simp [flip, h])) _ _ (fun _ => rfl)).symm
  have h2 : 𝔼 z, (f z + f (flip i z)) / 2 = 𝔼 z, f z := by
    rw [← expect_div, expect_add_distrib, ← h]
    ring
  rw [← h2]
  refine expect_congr rfl fun z _ => ?_
  cases hz : z i
  · have : flip i z = Function.update z i true := by simp [flip, hz]
    rw [this, show Function.update z i false = z by rw [← hz, Function.update_eq_self]]
    ring
  · have : flip i z = Function.update z i false := by simp [flip, hz]
    rw [this, show Function.update z i true = z by rw [← hz, Function.update_eq_self]]

lemma update_preserving (i : Fin n) : MeasurePreserving
    (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)
    ((gauss (Fin n)).prod (gaussianReal 0 1)) (gauss (Fin n)) := by
  have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h'
      · simpa [hj] using h j
  rw [he, Measure.prod_prod, gauss, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => gaussianReal 0 1 (s j)) (mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma gauss_resample (i : Fin n) (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (gauss (Fin n))) :
    Integrable (fun g => ∫ t, f (Function.update g i t) ∂gaussianReal 0 1) (gauss (Fin n)) ∧
    ∫ g, f g ∂gauss (Fin n) =
      ∫ g, ∫ t, f (Function.update g i t) ∂gaussianReal 0 1 ∂gauss (Fin n) := by
  have : IsProbabilityMeasure (gauss (Fin n)) := by unfold gauss; infer_instance
  have hp := update_preserving i
  have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => f (Function.update p.1 i p.2))
      ((gauss (Fin n)).prod (gaussianReal 0 1)) := hp.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_left, ?_⟩
  have h := integral_map (μ := (gauss (Fin n)).prod (gaussianReal 0 1)) (f := f)
    hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at h
  rw [h, integral_prod _ hi]

end
end Sharp.Transfer
