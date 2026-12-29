import Sharp.Arc.Loss

/-! §6.2, first step. At a fixed angle the crossing rate is stable under small changes of the
polynomial in Gaussian norm, with constants independent of the dimension. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem cval_sub (β : ℝ) (p q : MvPolynomial ι ℝ) (w w' : ι → ℝ) :
    cval β (p - q) w w' = cval β p w w' - cval β q w w' := by
  unfold cval; rw [map_sub, Complex.sub_re]

theorem mul_pos_of_close {W U s : ℝ} (h1 : s < |W|) (h2 : |U - W| < s) : 0 < W * U := by
  have h3 : |W| * |U - W| < |W| * |W| :=
    mul_lt_mul_of_pos_left (h2.trans h1) ((abs_nonneg _).trans_lt (h2.trans h1))
  have h4 := neg_abs_le (W * (U - W))
  rw [abs_mul] at h4
  nlinarith [abs_mul_abs_self W]

theorem rate_stable (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι]
    (q g : MvPolynomial ι ℝ), q.totalDegree ≤ d → g.totalDegree ≤ d → g ≠ 0 →
    ∀ β θ u : ℝ, 0 < θ → 0 < u → rate β θ g - rate β θ q ≤
      2 * (K * u ^ (1 / (2 * d : ℝ)) + (1 + 2 * β ^ 2) ^ d * gnorm (q - g) ^ 2 /
        (u * gnorm g) ^ 2) / (θ * cstar) := by
  obtain ⟨K, hK, hsmall⟩ := cval_small d hd
  refine ⟨K, hK, fun {ι} _ q g hq hg hg0 β θ u hθ hu => ?_⟩
  have hcs := cstar_pos
  have hN := gnorm_pos hg0
  set s := u * gnorm g
  have hs : 0 < s := mul_pos hu hN
  have hr : (q - g).totalDegree ≤ d := (MvPolynomial.totalDegree_sub _ _).trans (max_le hq hg)
  set ν := (gauss ι).prod (gauss ι)
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | |cval β g p.2 p.1| ≤ s}
  let T : Set ((ι → ℝ) × (ι → ℝ)) := {p | s ^ 2 ≤ cval β (q - g) p.2 p.1 ^ 2}
  have hS : MeasurableSet S := (isClosed_le
    (continuous_cval_comp β g _ _ continuous_snd continuous_fst).abs continuous_const).measurableSet
  have hT : MeasurableSet T := (isClosed_le continuous_const
    ((continuous_cval_comp β (q - g) _ _ continuous_snd continuous_fst).pow 2)).measurableSet
  have hSm : ν.real S ≤ K * u ^ (1 / (2 * d : ℝ)) := hsmall g hg hg0 β u hu.le
  obtain ⟨hi, -, hup⟩ := cval_norm d (q - g) hr β
  have hTm : ν.real T ≤ (1 + 2 * β ^ 2) ^ d * gnorm (q - g) ^ 2 / s ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun p => sq_nonneg _)
      hi (s ^ 2)).trans hup
  let e₀ : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) := fun p => (p.1, p.2.1)
  let e₁ : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) := fun p => (p.1, (rot θ p.2).1)
  have he₀ : MeasurePreserving e₀ (gauss3 ι) ν :=
    (MeasurePreserving.id (gauss ι)).prod measurePreserving_fst
  have he₁ : MeasurePreserving e₁ (gauss3 ι) ν := measurePreserving_endpoint θ
  set A := {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
      cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0}
  set B := {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
      cval β g p.2.1 p.1 * cval β g (rot θ p.2).1 p.1 < 0}
  have hsub : B ⊆ A ∪ (e₀ ⁻¹' (S ∪ T) ∪ e₁ ⁻¹' (S ∪ T)) := by
    intro p hp
    by_contra hn
    simp only [Set.mem_union, Set.preimage_union, not_or] at hn
    obtain ⟨hA, ⟨h1, h2⟩, h3, h4⟩ := hn
    have k1 : s < |cval β g p.2.1 p.1| := not_le.1 h1
    have k2 : cval β (q - g) p.2.1 p.1 ^ 2 < s ^ 2 := not_le.1 h2
    have k3 : s < |cval β g (rot θ p.2).1 p.1| := not_le.1 h3
    have k4 : cval β (q - g) (rot θ p.2).1 p.1 ^ 2 < s ^ 2 := not_le.1 h4
    rw [cval_sub] at k2 k4
    have m1 := mul_pos_of_close k1 (abs_lt_of_sq_lt_sq k2 hs.le)
    have m2 := mul_pos_of_close k3 (abs_lt_of_sq_lt_sq k4 hs.le)
    have m3 := mul_pos m1 m2
    have hp' : cval β g p.2.1 p.1 * cval β g (rot θ p.2).1 p.1 < 0 := hp
    have key : cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0 := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg hp'.le (not_lt.1 hc)
      nlinarith
    exact hA key
  have hm : (gauss3 ι).real B ≤ (gauss3 ι).real A + 2 * (K * u ^ (1 / (2 * d : ℝ)) +
      (1 + 2 * β ^ 2) ^ d * gnorm (q - g) ^ 2 / s ^ 2) := by
    have h1 := (measureReal_mono (μ := gauss3 ι) hsub).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le (μ := gauss3 ι) (e₀ ⁻¹' (S ∪ T)) (e₁ ⁻¹' (S ∪ T))
    rw [he₀.measureReal_preimage (hS.union hT).nullMeasurableSet,
      he₁.measureReal_preimage (hS.union hT).nullMeasurableSet] at h2
    have h3 := measureReal_union_le (μ := ν) S T
    linarith
  unfold rate
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Repeated halving of the angle. -/
theorem rate_dyadic (q : MvPolynomial ι ℝ) (β : ℝ) {m k : ℕ} (h : m ≤ k) :
    rate β ((1 / 2 : ℝ) ^ m) q ≤ rate β ((1 / 2 : ℝ) ^ k) q := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ((rate_half q β _ (by positivity)).trans (le_of_eq ?_))
    rw [pow_succ, one_div, div_eq_mul_inv]

end
end Sharp
