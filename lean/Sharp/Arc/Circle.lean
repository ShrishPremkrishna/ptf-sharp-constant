import Sharp.Arc.Interp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Small values on a circle (the deterministic half of Lemma 1.4), and shifts for which
an arc meets a zero (the deterministic half of Lemma 1.5). -/
namespace Sharp
open Polynomial MeasureTheory Set
open scoped Pointwise
noncomputable section

/-- An interval of length at most `π` with a set of small values of positive length. -/
theorem IsTrig.small_interval {D : ℕ} {f : ℝ → ℝ} (hf : IsTrig D f) {b u w V : ℝ}
    (hV : 0 < V) (A : Set ℝ) (hA : A ⊆ Icc b (b + Real.pi)) (hu : ∀ s ∈ A, |f s| ≤ u)
    (hvol : ENNReal.ofReal V ≤ volume A) :
    |f w| ≤ (2 * D + 1) * (3 * Real.pi * (2 * D + 1) / V) ^ (2 * D) * u := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < 2 * D + 1 := by positivity
  obtain ⟨v, hvA, hsep⟩ := exists_separated A (2 * D + 1) (V / (3 * (2 * D + 1)))
    (by positivity) (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hV).2 (by
      push_cast
      have h3 : 2 * (2 * (D : ℝ) + 1) * (V / (3 * (2 * D + 1))) = 2 / 3 * V := by
        field_simp
      rw [h3]
      linarith)) hvol)
  have h := hf.interp v (lo := 2 / Real.pi * (V / (3 * (2 * D + 1)))) (hi := 2) (u := w)
    (by positivity) (fun j => hu _ (hvA j)) (fun i j hij => ?_) fun k => ?_
  · convert h using 3
    field_simp
  · refine le_trans ?_ (le_abs_two_sin_half (abs_sub_le_of_mem_arc (hA (hvA i)) (hA (hvA j))))
    exact mul_le_mul_of_nonneg_left (hsep i j hij).le (by positivity)
  · rw [abs_mul, abs_two]
    linarith [Real.abs_sin_le_one ((w - v k) / 2)]

/-- Deterministic half of Lemma 1.4. -/
theorem circle_small_values (D : ℕ) (hD : 1 ≤ D) : ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, IsTrig D f →
    ∀ a w u : ℝ, 0 ≤ u → f w ≠ 0 →
      volume {s ∈ Ioc a (a + 2 * Real.pi) | |f s| ≤ u} ≤
        ENNReal.ofReal (K * (u / |f w|) ^ (1 / (2 * D : ℝ))) := by
  have hpi := Real.pi_pos
  have hN : (0 : ℝ) < 2 * D + 1 := by positivity
  have hD' : (0 : ℝ) < 2 * D := by positivity
  let c : ℝ := 3 * Real.pi * (2 * D + 1) * (2 * D + 1 : ℝ) ^ (1 / (2 * D : ℝ))
  have hc : 0 < c := by positivity
  refine ⟨2 * c, by positivity, fun f hf a w u hu hw => ?_⟩
  have hfw : 0 < |f w| := abs_pos.2 hw
  -- each half circle
  have half (b : ℝ) : volume {s ∈ Icc b (b + Real.pi) | |f s| ≤ u} ≤
      ENNReal.ofReal (c * (u / |f w|) ^ (1 / (2 * D : ℝ))) := by
    set A := {s ∈ Icc b (b + Real.pi) | |f s| ≤ u}
    have hfin : volume A ≠ ⊤ := measure_ne_top_of_subset (fun s hs => hs.1) (by simp)
    by_cases h0 : volume A = 0
    · simp [h0]
    have hV : 0 < (volume A).toReal := ENNReal.toReal_pos h0 hfin
    have h := hf.small_interval (w := w) hV A (fun s hs => hs.1) (fun s hs => hs.2)
      (ENNReal.ofReal_toReal hfin).le
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    set V := (volume A).toReal
    have h1 : (V / (3 * Real.pi * (2 * D + 1))) ^ (2 * D) ≤ (2 * D + 1) * (u / |f w|) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hfw]
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (2 * D : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have h3 : ((2 * D : ℕ) : ℝ) * (1 / (2 * D : ℝ)) = 1 := by
      push_cast; field_simp
    rw [h3, Real.rpow_one, Real.mul_rpow hN.le (by positivity), div_le_iff₀ (by positivity)] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [c]
    ring
  have hsub : {s ∈ Ioc a (a + 2 * Real.pi) | |f s| ≤ u} ⊆
      {s ∈ Icc a (a + Real.pi) | |f s| ≤ u} ∪
        {s ∈ Icc (a + Real.pi) (a + Real.pi + Real.pi) | |f s| ≤ u} := by
    rintro s ⟨⟨h1, h2⟩, h3⟩
    rcases le_total s (a + Real.pi) with h | h
    · exact Or.inl ⟨⟨h1.le, h⟩, h3⟩
    · exact Or.inr ⟨⟨h, by linarith⟩, h3⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (half _) (half _)).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The periodic copies of an interval cover each period with at most its own length. -/
theorem volume_periodic_copies {T : ℝ} (hT : 0 < T) (a x y : ℝ) :
    volume {s ∈ Ioc a (a + T) | ∃ k : ℤ, s - k * T ∈ Icc x y} ≤ ENNReal.ofReal (y - x) := by
  have hfd := isAddFundamentalDomain_Ioc hT a
  have h := hfd.measure_eq_tsum (Icc x y)
  rw [Real.volume_Icc] at h
  rw [h]
  have hsub : {s ∈ Ioc a (a + T) | ∃ k : ℤ, s - k * T ∈ Icc x y} ⊆
      ⋃ g : AddSubgroup.zmultiples T, (g +ᵥ Icc x y) ∩ Ioc a (a + T) := by
    rintro s ⟨hs, k, hk⟩
    exact mem_iUnion.2 ⟨⟨k * T, ⟨k, by simp⟩⟩, ⟨s - k * T, hk, by simp [AddSubgroup.vadd_def]⟩, hs⟩
  exact (measure_mono hsub).trans (measure_iUnion_le _)

/-- One representative of each zero, at most `2D` in all. -/
theorem IsTrig.zeros_period {D : ℕ} {f : ℝ → ℝ} (hf : IsTrig D f) (h0 : ∃ w, f w ≠ 0) :
    ∃ Z : Finset ℝ, Z.card ≤ 2 * D ∧ ∀ u, f u = 0 → ∃ z ∈ Z, ∃ k : ℤ, u = z + k * (2 * Real.pi) := by
  classical
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨w, hw⟩ := h0
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := he w
    rw [eval_zero, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.elim hw (pow_ne_zero _ (Complex.exp_ne_zero _))
  refine ⟨p.roots.toFinset.image Complex.arg,
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp)),
    fun u hu => ?_⟩
  refine ⟨Complex.arg (Complex.exp (Complex.I * u)), Finset.mem_image_of_mem _ ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, ← he, hu]
    simp
  · have h1 : Complex.exp (Complex.I * u) =
        Complex.exp (Complex.I * (Complex.arg (Complex.exp (Complex.I * u)) : ℝ)) := by
      have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (Complex.I * u))
      rw [norm_circle, Complex.ofReal_one, one_mul, mul_comm] at this
      exact this.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 : Complex.I * (u : ℂ) = Complex.I *
        ((Complex.arg (Complex.exp (Complex.I * u)) + k * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h2

/-- Shifts for which an arc of length `θ` meets a zero. -/
theorem shifted_arc_hit (D : ℕ) (f : ℝ → ℝ) (hf : IsTrig D f) (h0 : ∃ w, f w ≠ 0)
    (a θ : ℝ) (hθ : 0 ≤ θ) :
    volume {s ∈ Ioc a (a + 2 * Real.pi) | ∃ u ∈ Icc s (s + θ), f u = 0} ≤
      ENNReal.ofReal (2 * D * θ) := by
  obtain ⟨Z, hZ, hz⟩ := hf.zeros_period h0
  have hsub : {s ∈ Ioc a (a + 2 * Real.pi) | ∃ u ∈ Icc s (s + θ), f u = 0} ⊆
      ⋃ z ∈ Z, {s ∈ Ioc a (a + 2 * Real.pi) |
        ∃ k : ℤ, s - k * (2 * Real.pi) ∈ Icc (z - θ) z} := by
    rintro s ⟨hs, u, ⟨h1, h2⟩, hu⟩
    obtain ⟨z, hzZ, k, hk⟩ := hz u hu
    simp only [mem_iUnion]
    exact ⟨z, hzZ, hs, k, by constructor <;> linarith⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal θ) fun z _ => ?_).trans ?_
  · simpa using volume_periodic_copies Real.two_pi_pos a (z - θ) z
  · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hθ)
    exact_mod_cast hZ

end
end Sharp
