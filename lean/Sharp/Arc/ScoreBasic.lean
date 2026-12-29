import Sharp.Arc.Subst
import Sharp.Arc.Crossing

/-! The smooth score is a minorant of the crossing rate. -/
namespace Sharp
open MeasureTheory ProbabilityTheory Filter
noncomputable section

theorem cut_nonneg (x : ℝ) : 0 ≤ cut x := Real.smoothTransition.nonneg x
theorem cut_le_one (x : ℝ) : cut x ≤ 1 := Real.smoothTransition.le_one x
theorem cut_of_nonpos {x : ℝ} (h : x ≤ 0) : cut x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem cut_of_one_le {x : ℝ} (h : 1 ≤ x) : cut x = 1 := Real.smoothTransition.one_of_one_le h
theorem continuous_cut : Continuous cut := Real.smoothTransition.continuous

theorem psi_nonneg (ℓ u v : ℝ) : 0 ≤ psi ℓ u v :=
  add_nonneg (mul_nonneg (cut_nonneg _) (cut_nonneg _)) (mul_nonneg (cut_nonneg _) (cut_nonneg _))

theorem psi_of_nonneg {ℓ u v : ℝ} (hℓ : 0 < ℓ) (h : 0 ≤ u * v) : psi ℓ u v = 0 := by
  unfold psi
  have key : ∀ a b : ℝ, 0 ≤ a * b → cut (a / ℓ) * cut (-b / ℓ) = 0 := by
    intro a b hab
    rcases le_or_gt a 0 with h1 | h1
    · rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 hℓ.le), zero_mul]
    · have h2 : 0 ≤ b := by
        by_contra h3
        exact (mul_neg_of_pos_of_neg h1 (not_le.1 h3)).not_ge hab
      rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h2) hℓ.le), mul_zero]
  have h1 := key u v h
  have h2 := key v u (by rwa [mul_comm])
  rw [h1, mul_comm (cut (-u / ℓ)), h2, add_zero]

theorem psi_le_one {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : ℝ) : psi ℓ u v ≤ 1 := by
  unfold psi
  rcases le_total u 0 with h | h
  · rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hℓ.le), zero_mul, zero_add]
    exact mul_le_one₀ (cut_le_one _) (cut_nonneg _) (cut_le_one _)
  · rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) hℓ.le), zero_mul, add_zero]
    exact mul_le_one₀ (cut_le_one _) (cut_nonneg _) (cut_le_one _)

/-- Full weight when both arguments are at least the width. -/
theorem psi_of_large {ℓ u v : ℝ} (hℓ : 0 < ℓ) (h : u * v < 0) (hu : ℓ ≤ |u|) (hv : ℓ ≤ |v|) :
    psi ℓ u v = 1 := by
  unfold psi
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at hu
    rw [abs_of_neg h2] at hv
    rw [cut_of_one_le ((one_le_div hℓ).2 hu), cut_of_one_le ((one_le_div hℓ).2 hv),
      cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg h2.le hℓ.le)]
    ring
  · rw [abs_of_neg h1] at hu
    rw [abs_of_pos h2] at hv
    rw [cut_of_one_le ((one_le_div hℓ).2 hu), cut_of_one_le ((one_le_div hℓ).2 hv),
      cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1.le hℓ.le)]
    ring

theorem continuous_psi (ℓ : ℝ) : Continuous fun p : ℝ × ℝ => psi ℓ p.1 p.2 := by
  unfold psi
  have h := continuous_cut
  fun_prop

/-- The minorant property, for any normalisation. -/
theorem psi_le_indicator {ℓ : ℝ} (hℓ : 0 < ℓ) (N u v : ℝ) :
    psi ℓ (u / N) (v / N) ≤ Set.indicator {p : ℝ × ℝ | p.1 * p.2 < 0} 1 (u, v) := by
  by_cases h : u * v < 0
  · rw [Set.indicator_of_mem (show (u, v) ∈ {p : ℝ × ℝ | p.1 * p.2 < 0} from h)]
    exact psi_le_one hℓ _ _
  · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : ℝ × ℝ | p.1 * p.2 < 0} from h)]
    refine (psi_of_nonneg hℓ ?_).le
    rw [div_mul_div_comm]
    exact div_nonneg (not_lt.1 h) (mul_self_nonneg N)

variable {ι : Type} [Fintype ι]

instance : IsProbabilityMeasure (gauss3 ι) := by unfold gauss3; infer_instance

theorem gnorm_nonneg (q : MvPolynomial ι ℝ) : 0 ≤ gnorm q := Real.sqrt_nonneg _

omit [Fintype ι] in
theorem continuous_pair (β θ : ℝ) (q : MvPolynomial ι ℝ) :
    Continuous fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) =>
      (cval β q p.2.1 p.1, cval β q (rot θ p.2).1 p.1) := by
  have h : Continuous fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => (rot θ p.2).1 :=
    continuous_fst.comp (continuous_rot.comp (continuous_const.prodMk continuous_snd))
  exact (continuous_cval_comp β q _ _ (by fun_prop) (by fun_prop)).prodMk
    (continuous_cval_comp β q _ _ h (by fun_prop))

theorem measurableSet_rate (β θ : ℝ) (q : MvPolynomial ι ℝ) :
    MeasurableSet {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
      cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0} := by
  have h := continuous_pair β θ q
  exact (isOpen_lt ((continuous_fst.comp h).mul (continuous_snd.comp h))
    continuous_const).measurableSet

theorem integrable_psi {ℓ : ℝ} (hℓ : 0 < ℓ) (β θ N : ℝ) (q : MvPolynomial ι ℝ) :
    Integrable (fun p => psi ℓ (cval β q p.2.1 p.1 / N) (cval β q (rot θ p.2).1 p.1 / N))
      (gauss3 ι) := by
  have h := continuous_pair β θ q
  have h1 : Continuous fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) =>
      psi ℓ (cval β q p.2.1 p.1 / N) (cval β q (rot θ p.2).1 p.1 / N) :=
    (continuous_psi ℓ).comp (((continuous_fst.comp h).div_const N).prodMk
      ((continuous_snd.comp h).div_const N))
  refine Integrable.of_bound h1.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psi_nonneg _ _ _)]
  exact psi_le_one hℓ _ _

theorem rate_nonneg {θ : ℝ} (hθ : 0 < θ) (β : ℝ) (q : MvPolynomial ι ℝ) : 0 ≤ rate β θ q :=
  div_nonneg measureReal_nonneg (mul_pos hθ cstar_pos).le

theorem rate_le {θ : ℝ} (hθ : 0 < θ) (β : ℝ) (q : MvPolynomial ι ℝ) :
    rate β θ q ≤ 1 / (θ * cstar) :=
  div_le_div_of_nonneg_right measureReal_le_one (mul_pos hθ cstar_pos).le

theorem score_nonneg {θ : ℝ} (hθ : 0 < θ) (β ℓ : ℝ) (q : MvPolynomial ι ℝ) :
    0 ≤ score β θ ℓ q :=
  div_nonneg (integral_nonneg fun _ => psi_nonneg _ _ _) (mul_pos hθ cstar_pos).le

theorem score_le_rate {θ ℓ : ℝ} (hθ : 0 < θ) (hℓ : 0 < ℓ) (β : ℝ) (q : MvPolynomial ι ℝ) :
    score β θ ℓ q ≤ rate β θ q := by
  refine div_le_div_of_nonneg_right ?_ (mul_pos hθ cstar_pos).le
  rw [← integral_indicator_one (measurableSet_rate β θ q)]
  refine integral_mono (integrable_psi hℓ _ _ _ _)
    ((integrable_const (1 : ℝ)).indicator (measurableSet_rate β θ q)) fun p => ?_
  exact psi_le_indicator hℓ _ _ _

theorem gnorm_smul (q : MvPolynomial ι ℝ) {c : ℝ} (hc : 0 < c) :
    gnorm (MvPolynomial.C c * q) = c * gnorm q := by
  unfold gnorm
  simp only [map_mul, MvPolynomial.eval_C, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

omit [Fintype ι] in
theorem cval_smul (β c : ℝ) (q : MvPolynomial ι ℝ) (w w' : ι → ℝ) :
    cval β (MvPolynomial.C c * q) w w' = c * cval β q w w' := by
  unfold cval
  rw [map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap, Complex.re_ofReal_mul]

/-- Positive rescaling changes neither score. -/
theorem score_smul (q : MvPolynomial ι ℝ) (β θ ℓ c : ℝ) (hc : 0 < c) :
    rate β θ (MvPolynomial.C c * q) = rate β θ q ∧
    score β θ ℓ (MvPolynomial.C c * q) = score β θ ℓ q := by
  constructor
  · unfold rate
    congr 2
    ext p
    simp only [Set.mem_ofPred_eq, cval_smul]
    rw [show ∀ a b : ℝ, c * a * (c * b) = c * c * (a * b) from fun a b => by ring]
    constructor
    · intro h
      by_contra h1
      exact h.not_ge (mul_nonneg (mul_self_nonneg c) (not_lt.1 h1))
    · exact fun h => mul_neg_of_pos_of_neg (mul_pos hc hc) h
  · unfold score
    simp only [cval_smul, gnorm_smul q hc, mul_div_mul_left _ _ hc.ne']

end
end Sharp
