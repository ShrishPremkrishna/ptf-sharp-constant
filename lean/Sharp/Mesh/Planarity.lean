import Sharp.Lower.TwoGradients
import Sharp.Mesh.ScaleSpec
import Sharp.Mesh.Average
import Sharp.Mesh.Scale

/-! Assembly of the finite-grid argument. TwoGradients is isolated as the
separate §4.3 input, so no extra assumption is needed on the polynomial. -/
namespace Sharp.Mesh
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
variable {n : ℕ}

def rareCoeff (m : ℕ) (δ : ℝ) : ℝ := 2*m / smallRect (Real.sqrt (δ/2))
def excessCoeff (m l : ℕ) (δ : ℝ) : ℝ := (smallRect (gridGain m l δ)^2)⁻¹

lemma count_ae {m : ℕ} (l : ℕ) {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) :
    ∀ᵐ p ∂pairs n, ((badIndices l (arc P p) t δ).card:ℝ) ≤
      rareCoeff m δ * singlePath l t (arc P p) +
      ((half l:ℝ) * excessCoeff m l δ) * pairExcess m t (arc P p) := by
  by_cases h : ∃ i, MvPolynomial.pderiv i P ≠ 0
  · obtain ⟨i,hi⟩ := h
    filter_upwards [ae_midpoint hi (t/2)] with p hp
    simpa only [rareCoeff, excessCoeff, div_eq_mul_inv] using
      finite_count l (arc_trig hd p) ht ht1 hδ hp
  · push Not at h
    refine Eventually.of_forall fun p => ?_
    have hz (s : ℝ) : arc P p s = 0 := by
      ext i
      simp [arc, grad, h]
    have hbad : badIndices l (arc P p) t δ = ∅ := by
      ext i
      simp [mem_badIndices, hz, badPair]
    rw [hbad, card_empty, Nat.cast_zero]
    have hp := smallRect_pos (show 0 < Real.sqrt (δ/2) by positivity)
    have hs : 0 ≤ singlePath l t (arc P p) := path_nonneg _ _ _
    have he := pairExcess_nonneg m t (arc P p)
    unfold rareCoeff excessCoeff
    positivity

theorem finite_grid {m : ℕ} (l : ℕ) {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) :
    (marked δ).avg P (t/2) ≤
    (rareCoeff m δ * (m / Real.pi) / half l +
      excessCoeff m l δ * (speed P (t / steps m) - speed P t)) * t := by
  have hi : Integrable (fun p => singlePath l t (arc P p)) (pairs n) :=
    oneCut.length_integrable P l t
  have h₁ := hi.const_mul (rareCoeff m δ)
  have h₂ := (integrable_pairExcess m t P).const_mul ((half l:ℝ) * excessCoeff m l δ)
  have h := integral_mono_ae (integrable_card_bad l δ t P) (h₁.fun_add h₂)
    (count_ae l hd ht ht1 hδ)
  rw [mean_card_bad, integral_add h₁ h₂, integral_const_mul, integral_const_mul, mean_pairExcess _ ht] at h
  have hL : 0 < (half l:ℝ) := by unfold half; positivity
  have hc : 0 ≤ rareCoeff m δ := div_nonneg (by positivity)
    (smallRect_pos (by positivity)).le
  apply le_of_mul_le_mul_left _ hL
  apply h.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (mean_singlePath l hd ht) hc) le_rfl).trans
  exact le_of_eq (by field_simp)

theorem scale_of_two_gradients (two : TwoGradients) : ScaleSelection := by
  intro d hd δ e hδ hδ' he he'
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨K,hK,htwo⟩ := two (m+1)
    let C := K/δ^2
    have hc : 0 < C := by unfold C; positivity
    have hD (l : ℕ) : 0 < C * excessCoeff m l δ :=
      mul_pos hc (inv_pos.mpr (sq_pos_of_pos (smallRect_pos (gridGain_pos m l hδ))))
    obtain ⟨η₀,hη₀,hscale⟩ := uniform_scale m he he'
      (C * (rareCoeff m δ * (m / Real.pi))) (2*m/Real.pi)
      (fun l => C * excessCoeff m l δ) hD
    refine ⟨η₀,hη₀,fun n P hP => ?_⟩
    let G (η : ℝ) := (gauss (Fin n)).real {z | ¬ Planar δ (gslice η z P)}
    apply hscale (speed P) G (fun _ ht _ => speed_bounds hP ht)
    intro l _ t ht ht1
    obtain ⟨hη,_,_,hangle⟩ := eta_bounds ht ht1
    have hη' : eta t < 1 := by
      rw [eta_eq]
      nlinarith [Real.sin_sq_le_sq (x := t/4), mul_le_mul_of_nonneg_left ht1 ht.le]
    have h := htwo (Fin n) P δ (eta t) hP hδ hδ' hη hη'
    rw [hangle] at h
    have hh : G (eta t) ≤ C * (marked δ).avg P (t/2) := by
      rw [marked_avg]
      exact h
    exact hh.trans ((mul_le_mul_of_nonneg_left (finite_grid l hP ht ht1 hδ) hc.le).trans
      (le_of_eq (by ring)))

theorem scale_selection : ScaleSelection := scale_of_two_gradients two_gradients

#print axioms scale_selection
end
end Sharp.Mesh
