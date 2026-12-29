import Sharp.Lower.RatioCenter

/-! §4.1. Slices with a bounded ratio of mean to standard deviation are rare. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `k² V(P_z) - M(P_z)²` as a polynomial in the center `z`. -/
def ratioP (D : ℕ) (η k : ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  k ^ 2 • noiseP (2 * D) √(1 - η) (P ^ 2) - (1 + k ^ 2) • noiseP D √(1 - η) P ^ 2

theorem ratioP_degree (D : ℕ) (η k : ℝ) (P : MvPolynomial ι ℝ) :
    (ratioP D η k P).totalDegree ≤ 2 * D := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans (noiseP_degree _ _ _)
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (noiseP_degree _ _ _)))

theorem eval_ratioP (D : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) {η : ℝ} (k : ℝ)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : ι → ℝ) : MvPolynomial.eval z (ratioP D η k P) =
      k ^ 2 * gvar (gslice η z P) - gmean (gslice η z P) ^ 2 := by
  unfold ratioP gvar
  rw [gsq_gslice D P hP h0 h1, gmean_gslice D P hP h0 h1]
  simp only [map_sub, map_pow, MvPolynomial.smul_eval]
  ring

/-- The claim at a center moved by variance `b`, for every starting point. -/
theorem ratio_moved (D : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) (hV : gvar P ≠ 0)
    {η k b : ℝ} (h0 : 0 < η) (h1 : η < 1) (hk : 1 ≤ k) (hb : b = 64 * (D + 1) * 9 ^ D * k ^ 2 * η)
    (hb1 : b ≤ 1) (z : ι → ℝ) : 1 / (8 * 9 ^ D) ≤ (gauss ι).real
      {g | k ^ 2 * gvar (gslice η (√(1 - b) • z + √b • g) P) <
        gmean (gslice η (√(1 - b) • z + √b • g) P) ^ 2} := by
  have hb0 : 0 < b := by rw [hb]; positivity
  set η' := η + (1 - η) * b
  have hη' : 0 < η' := by have := mul_nonneg (by linarith : 0 ≤ 1 - η) hb0.le; positivity
  have hbη : b ≤ η' := by
    have := mul_nonneg h0.le (by linarith : 0 ≤ 1 - b)
    simp only [η']; linarith
  have hηη : η ≤ η' := by
    have := mul_nonneg (by linarith : 0 ≤ 1 - η) hb0.le
    simp only [η']; linarith
  have e1 : √(1 - η) * √(1 - b) = √(1 - η') := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; simp only [η']; ring
  have e2 : √(1 - η) * √b = √η' * √(1 - η / η') := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul hη'.le]; congr 1
    rw [mul_sub, mul_div_cancel₀ _ hη'.ne']; simp only [η']; ring
  have e3 : √η = √η' * √(η / η') := by
    rw [← Real.sqrt_mul hη'.le, mul_div_cancel₀ _ hη'.ne']
  simp_rw [fun g => gslice_gslice P η η' (η / η') √(1 - b) √b z g e1 e2 e3]
  refine ratio_center D (gslice η' z P) ((totalDegree_gslice η' z P).trans hP)
    (gvar_gslice_ne P hV hη' z) (div_pos h0 hη') hk ?_
  rw [div_mul_eq_mul_div, div_le_one hη']
  linarith

theorem bounded_ratio : BoundedRatio := by
  intro D
  set M : ℝ := 64 * (D + 1) * 9 ^ D
  have hM : 0 < M := by positivity
  refine ⟨√M * (8 * 9 ^ D * D + 2), by positivity, fun ι _ _ P η k hP hV h0 h1 hk => ?_⟩
  set ν := gauss ι
  set b := M * k ^ 2 * η
  have hb0 : 0 < b := by positivity
  have hsb : √b = √M * k * √η := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hM.le, Real.sqrt_sq (by linarith)]
  have hX : 0 ≤ √M * k * √η := by positivity
  set E := {z | gmean (gslice η z P) ^ 2 ≤ k ^ 2 * gvar (gslice η z P)}
  by_cases hb1 : 1 < b
  · have h2 : 1 ≤ √b := Real.one_le_sqrt.2 hb1.le
    have h3 : ν.real E ≤ 1 := measureReal_le_one
    have h4 : 0 ≤ 8 * 9 ^ D * D * √b := by positivity
    calc ν.real E ≤ 8 * 9 ^ D * D * √b + 2 * √b := by linarith
      _ = _ := by rw [hsb]; ring
  have hb1 := not_lt.1 hb1
  have hsb1 : √b ≤ 1 := Real.sqrt_le_one.2 hb1
  set α := Real.arcsin √b
  have hsin : Real.sin α = √b := Real.sin_arcsin (by linarith [Real.sqrt_nonneg b]) hsb1
  have hcos : Real.cos α = √(1 - b) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hb0.le]
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.2 (Real.sqrt_nonneg b)
  set A := ratioP D η k P
  have hAe : ∀ z, MvPolynomial.eval z A = k ^ 2 * gvar (gslice η z P) - gmean (gslice η z P) ^ 2 :=
    eval_ratioP D P hP k h0.le h1.le
  have hrot : ∀ z g : ι → ℝ, (rot α (z, g)).1 = √(1 - b) • z + √b • g := fun z g => by
    funext i; simp only [rot, hsin, hcos, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- the sign of `A` changes between the two centers
  set S := {p : (ι → ℝ) × (ι → ℝ) | 0 ≤ MvPolynomial.eval p.1 A ∧
    MvPolynomial.eval (rot α p).1 A < 0}
  have hc1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) => MvPolynomial.eval p.1 A :=
    (continuous_mvEval A).comp continuous_fst
  have hc2 : Continuous fun p : (ι → ℝ) × (ι → ℝ) => MvPolynomial.eval (rot α p).1 A :=
    (continuous_mvEval A).comp (by unfold rot; fun_prop)
  have hS : MeasurableSet S := (isClosed_le continuous_const hc1).measurableSet.inter
    (isOpen_lt hc2 continuous_const).measurableSet
  have hup : (ν.prod ν) S ≤ ENNReal.ofReal (D * √b) := by
    refine (measure_mono fun p hp => ?_).trans ((rotation_disagree (ν.prod ν)
      measurePreserving_rot_gauss (2 * D) A (ratioP_degree D η k P) α hα0).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · have h2 := hp.1
      have h3 := hp.2
      show sgn _ ≠ sgn _
      unfold sgn
      rw [if_pos h2, if_neg (not_le.2 h3)]; norm_num
    · have h2 := Real.mul_le_sin hα0 (Real.arcsin_le_pi_div_two _)
      rw [hsin] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D : (0:ℝ) ≤ D)
      push_cast
      refine le_trans (le_of_eq ?_) h3
      ring
  set c : ℝ := 1 / (8 * 9 ^ D)
  have hc : 0 < c := by positivity
  have hf : Measurable fun z => ν (Prod.mk z ⁻¹' S) := measurable_measure_prodMk_left hS
  have hsub : E ⊆ {z | ENNReal.ofReal c ≤ ν (Prod.mk z ⁻¹' S)} := by
    intro z hz
    have h := ratio_moved D P hP hV h0 h1 hk (b := b) rfl hb1 z
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (h.trans ?_)
    refine measureReal_mono fun g hg => ⟨?_, ?_⟩
    · show 0 ≤ MvPolynomial.eval z A
      rw [hAe]; exact sub_nonneg.2 hz
    · show MvPolynomial.eval (rot α (z, g)).1 A < 0
      rw [hrot, hAe]; exact sub_neg.2 hg
  have hm := mul_meas_ge_le_lintegral (μ := ν) hf (ENNReal.ofReal c)
  rw [← Measure.prod_apply hS] at hm
  have h2 := ((mul_le_mul_right (measure_mono (μ := ν) hsub) (ENNReal.ofReal c)).trans hm).trans hup
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at h3
  change c * ν.real E ≤ _ at h3
  have h4 : ν.real E ≤ 8 * 9 ^ D * (D * √b) := by
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8 * 9 ^ D)
    rwa [← mul_assoc, show (8:ℝ) * 9 ^ D * c = 1 by simp only [c]; field_simp, one_mul] at h5
  calc ν.real E ≤ 8 * 9 ^ D * (D * √b) + 2 * √b := by linarith [Real.sqrt_nonneg b]
    _ = _ := by rw [hsb]; ring

#print axioms bounded_ratio
end
end Sharp
