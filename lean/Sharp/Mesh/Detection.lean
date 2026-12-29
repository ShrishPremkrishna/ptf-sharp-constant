import Sharp.Mesh.Nodes
import Sharp.Mesh.Geometry
import Sharp.Mesh.Count
import Mathlib.MeasureTheory.Measure.Prod

namespace Sharp.Mesh
open MeasureTheory Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def badSet (f : ℝ → E) (t δ : ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ∈ Icc 0 t ∧ u.2 ∈ Icc 0 t ∧ badPair δ (f u.1) (f u.2)}

lemma far_volume {f : ℝ → E} {t δ p : ℝ} (ht : 0 < t) (hd : 0 < δ) (hp : 0 < p)
    (hm : f (t/2) ≠ 0)
    (hv : ENNReal.ofReal (p*t^2) ≤ (volume.prod volume) (badSet f t δ)) :
    ENNReal.ofReal (p/2*t) ≤
      volume {u ∈ Icc (0:ℝ) t | far (Real.sqrt (δ/2)/2) (f (t/2)) (f u)} := by
  let A := {u ∈ Icc (0:ℝ) t | far (Real.sqrt (δ/2)/2) (f (t/2)) (f u)}
  let I := Icc (0:ℝ) t
  have hsub : badSet f t δ ⊆ A ×ˢ I ∪ I ×ˢ A := by
    rintro ⟨u,v⟩ ⟨hu,hv',hb⟩
    rcases far_of_bad hd hm hb with h | h
    · exact Or.inl ⟨⟨hu,h⟩,hv'⟩
    · exact Or.inr ⟨hu,hv',h⟩
  have h := hv.trans ((measure_mono hsub).trans (measure_union_le _ _))
  have hI : volume I = ENNReal.ofReal t := by simp [I, Real.volume_Icc]
  rw [Measure.prod_prod, Measure.prod_prod, hI] at h
  change ENNReal.ofReal _ ≤ volume A
  by_contra! hlt
  have hA : volume A ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
  have hr := ENNReal.toReal_mono (by finiteness) h
  have ha := (ENNReal.toReal_lt_toReal hA ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal (by positivity)] at ha
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at hr
  nlinarith [mul_lt_mul_of_pos_right ha ht]

def separation (m : ℕ) (δ p : ℝ) := gain m (p/2) (Real.sqrt (δ/2)/2)

lemma separation_pos (m : ℕ) {δ p : ℝ} (hd : 0 < δ) (hp : 0 < p) :
    0 < separation m δ p := by
  unfold separation gain
  exact div_pos (by positivity) (mul_pos (subsetFactor_pos m (by positivity)) (interpFactor_pos m))

theorem detect {m : ℕ} {f : ℝ → E} {t δ p : ℝ} (hf : IsTrigV m f)
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < δ) (hp : 0 < p) (hm : f (t/2) ≠ 0)
    (hv : ENNReal.ofReal (p*t^2) ≤ (volume.prod volume) (badSet f t δ)) :
    ∃ i j : ℕ, i < 2*m+1 ∧ 2*m+1 < j ∧ j ≤ steps m ∧
      far (separation m δ p) (f (t/2)) (f (node m t i)) ∧
      far (separation m δ p) (f (t/2)) (f (node m t j)) := by
  obtain ⟨i, j, hi, hj, hj', ⟨hai, hbi⟩, ⟨haj, hbj⟩⟩ :=
    two_nodes ht ht1 (show 0 < p/2 by positivity) (show 0 < Real.sqrt (δ/2)/2 by positivity)
      hf (transverse (f (t/2))) _ (fun _ hu => hu.1) (far_volume ht hd hp hm hv) (fun _ hu => hu.2)
  exact ⟨i,j,hi,hj,hj', ⟨hai.trans_le (Submodule.norm_starProjection_apply_le _ _), hbi⟩,
    ⟨haj.trans_le (Submodule.norm_starProjection_apply_le _ _), hbj⟩⟩

end
end Sharp.Mesh
