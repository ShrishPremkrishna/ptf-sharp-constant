import Sharp.Lower.GaussPoly
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The space of univariate polynomials of degree at most `d` with its Gaussian norm.
Its shells are compact. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators
noncomputable section

/-- The polynomial with the given coefficients. -/
def pol (d : ℕ) (c : Fin (d + 1) → ℝ) : ℝ[X] := ∑ k, C (c k) * X ^ (k : ℕ)

theorem pol_degree (d : ℕ) (c : Fin (d + 1) → ℝ) : (pol d c).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)

theorem pol_coeff (d : ℕ) (h : ℝ[X]) (hh : h.natDegree ≤ d) : pol d (fun k => h.coeff k) = h := by
  unfold pol
  rw [Fin.sum_univ_eq_sum_range (fun k => C (h.coeff k) * X ^ k) (d + 1)]
  conv_rhs => rw [h.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hh)]

theorem pol_sub (d : ℕ) (a b : Fin (d + 1) → ℝ) : pol d a - pol d b = pol d (a - b) := by
  unfold pol
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [← sub_mul, ← C_sub]; rfl

/-- Squared Gaussian norm of a univariate polynomial. -/
def usq (h : ℝ[X]) : ℝ := ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1

theorem usq_nonneg (h : ℝ[X]) : 0 ≤ usq h := integral_nonneg fun _ => sq_nonneg _

theorem usq_int (h : ℝ[X]) : Integrable (fun t => h.eval t) (gaussianReal 0 1) := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun k _ => (integrable_pow_gauss k).const_mul _

theorem usq_int2 (h : ℝ[X]) : Integrable (fun t => h.eval t ^ 2) (gaussianReal 0 1) := by
  have := usq_int (h ^ 2)
  simp only [eval_pow] at this
  exact this

theorem usq_pos {h : ℝ[X]} (hh : h ≠ 0) : 0 < usq h := by
  refine lt_of_le_of_ne (usq_nonneg h) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) (usq_int2 h)).1 h0.symm
  have h2 : gaussianReal 0 1 {t | h.eval t = 0} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    refine (Set.Finite.subset (h.roots.toFinset.finite_toSet) fun t ht => ?_).measure_zero _
    simpa [hh] using ht
  have h3 : ∀ᵐ t ∂gaussianReal 0 1, h.eval t ≠ 0 := by rw [ae_iff]; simpa using h2
  obtain ⟨t, ht, ht'⟩ := (h1.and h3).exists
  exact ht' (by simpa using ht)

theorem usq_pol (d : ℕ) (c : Fin (d + 1) → ℝ) : usq (pol d c) =
    ∑ i, ∑ j, c i * c j * ∫ t, t ^ ((i : ℕ) + j) ∂gaussianReal 0 1 := by
  have e : ∀ t : ℝ, (pol d c).eval t ^ 2 =
      ∑ i, ∑ j, c i * c j * t ^ ((i : ℕ) + (j : ℕ)) := fun t => by
    simp only [pol, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold usq
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_pow_gauss _).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_pow_gauss _).const_mul _]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

theorem continuous_usq (d : ℕ) : Continuous fun c : Fin (d + 1) → ℝ => usq (pol d c) := by
  simp_rw [usq_pol]; fun_prop

theorem usq_smul (d : ℕ) (r : ℝ) (c : Fin (d + 1) → ℝ) :
    usq (pol d (r • c)) = r ^ 2 * usq (pol d c) := by
  simp_rw [usq_pol, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem pol_ne_zero {d : ℕ} {c : Fin (d + 1) → ℝ} (hc : c ≠ 0) : pol d c ≠ 0 := by
  intro h
  apply hc
  funext k
  have h1 := congrArg (fun p => p.coeff (k : ℕ)) h
  simp only [pol, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
  rw [sum_eq_single k (fun j _ hj => by
      rw [if_neg fun h : (k : ℕ) = j => hj (Fin.ext h.symm), mul_zero])
    (by simp)] at h1
  simpa using h1

theorem usq_coercive (d : ℕ) : ∃ m : ℝ, 0 < m ∧ ∀ c : Fin (d + 1) → ℝ,
    m * ‖c‖ ^ 2 ≤ usq (pol d c) := by
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : Fin (d + 1) → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (continuous_usq d).continuousOn
  have hne : c₀ ≠ 0 := by
    rintro rfl; simp at hc₀
  refine ⟨usq (pol d c₀), usq_pos (pol_ne_zero hne), fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [usq_nonneg]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : usq (pol d c₀) ≤ usq (pol d (‖c‖⁻¹ • c)) := hmin (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [usq_smul, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- Shells in the Gaussian norm are compact. -/
theorem isCompact_shell (d : ℕ) (r R : ℝ) :
    IsCompact {c : Fin (d + 1) → ℝ | r ≤ usq (pol d c) ∧ usq (pol d c) ≤ R} := by
  obtain ⟨m, hm, h⟩ := usq_coercive d
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const
    (continuous_usq d)).inter (isClosed_le (continuous_usq d) continuous_const)) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(R / m), fun c hc => ?_⟩
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hm, mul_comm]
  exact (h c).trans hc.2

end
end Sharp
