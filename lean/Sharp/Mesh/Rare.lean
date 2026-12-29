import Sharp.Mesh.Average

/-! Lemma 4.4, second half: the bound (4.1) for the probability that a bad
pair occurs, with the constant `p(s) = Pr(0<G<s) Pr(1<G<2)` of the text. -/
namespace Sharp.Mesh
open MeasureTheory ProbabilityTheory Set
noncomputable section
variable {n : ℕ}
local notation "γ" => gaussianReal 0 1

/-- The product `Pr(0<G<s) Pr(1<G<2)` for a standard normal `G`. -/
def rectProb (s : ℝ) : ℝ := (γ).real (Ioo 0 s) * (γ).real (Ioo 1 2)

lemma interval_symm : (γ).real (Ioo (-2) (-1)) = (γ).real (Ioo 1 2) := by
  have hm : (γ).map (fun x : ℝ => -x) = γ := by
    rw [gaussianReal_map_neg, neg_zero]
  have hs : (fun x : ℝ => -x) ⁻¹' Ioo (-2) (-1) = Ioo 1 2 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [← hs, ← map_measureReal_apply measurable_neg measurableSet_Ioo, hm]

theorem smallRect_eq (s : ℝ) : smallRect s = rectProb s := by
  rw [smallRect, interval_symm, min_self, rectProb]

/-- (4.1). `half l` is the number of pairs at lag `t/2`. -/
theorem prob_bad {m : ℕ} (l : ℕ) {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    (pairs n).real {p | 0 < (badIndices l (arc P p) t δ).card} ≤
      m * t / (Real.pi * rectProb (Real.sqrt (δ/2))) := by
  have hp : 0 < smallRect (Real.sqrt (δ/2)) := smallRect_pos (by positivity)
  have hs : {p | 0 < (badIndices l (arc P p) t δ).card} ⊆
      {p | smallRect (Real.sqrt (δ/2)) ≤ singlePath l t (arc P p)} :=
    fun p h => path_of_bad hδ (Finset.card_pos.mp h)
  have hi : Integrable (fun p => singlePath l t (arc P p)) (pairs n) :=
    oneCut.length_integrable P l t
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun p => path_nonneg _ _ _) hi (smallRect (Real.sqrt (δ/2)))
  rw [← smallRect_eq, ← div_div, le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hp.le).trans
    (hm.trans (mean_singlePath l hd ht))

#print axioms smallRect_eq
#print axioms prob_bad
end
end Sharp.Mesh
