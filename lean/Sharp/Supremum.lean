import Sharp.Statement
import Mathlib.Tactic.Linarith

/-! The literal supremum formulation, derived from the upper and lower
inequalities. This file, like the target, depends on Mathlib alone. -/
namespace Sharp
open Filter Topology Finset
noncomputable section

def sensitivities (d n : ℕ) : Set ℝ :=
  {r | ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ AS (threshold p) = r}

def peak (d n : ℕ) := sSup (sensitivities d n)

lemma sensitivities_nonempty (d n : ℕ) : (sensitivities d n).Nonempty :=
  ⟨_, 0, by simp, rfl⟩

lemma sensitivities_bounded (d n : ℕ) : BddAbove (sensitivities d n) := by
  refine ⟨n, ?_⟩
  rintro r ⟨p, _, rfl⟩
  have h (i : Fin n) : influence (threshold p) i ≤ 1 := by
    apply expect_le univ_nonempty
    intro x _
    unfold changes
    split <;> simp
  unfold AS cost
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem limit_of_sharp {d : ℕ} (h : SharpBound d) :
    Tendsto (fun n : ℕ => peak d n / Real.sqrt n) atTop
      (𝓝 (d * Real.sqrt (2 / Real.pi))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε), eventually_gt_atTop 0] with n hn hn'
  obtain ⟨upper,p,hp,lower⟩ := hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  have hu : peak d n / Real.sqrt n ≤ d * Real.sqrt (2 / Real.pi) + ε/2 := by
    rw [div_le_iff₀ hs]
    apply csSup_le (sensitivities_nonempty d n)
    rintro _ ⟨q,hq,rfl⟩
    exact upper q hq
  have hl : d * Real.sqrt (2 / Real.pi) - ε/2 ≤ peak d n / Real.sqrt n := by
    rw [le_div_iff₀ hs]
    exact lower.trans (le_csSup (sensitivities_bounded d n) ⟨p,hp,rfl⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Conversely, the limit gives both eventual inequalities, even without
assuming that a maximizing polynomial has been chosen. -/
theorem sharp_of_limit {d : ℕ}
    (h : Tendsto (fun n : ℕ => peak d n / Real.sqrt n) atTop
      (𝓝 (d * Real.sqrt (2 / Real.pi)))) : SharpBound d := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε, eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq, abs_lt] at hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  constructor
  · intro p hp
    have hu : peak d n / Real.sqrt n < d * Real.sqrt (2 / Real.pi) + ε := by linarith [hn.2]
    exact (le_csSup (sensitivities_bounded d n) ⟨p,hp,rfl⟩).trans ((div_lt_iff₀ hs).mp hu).le
  · have hl : d * Real.sqrt (2 / Real.pi) - ε < peak d n / Real.sqrt n := by linarith [hn.1]
    obtain ⟨_,⟨p,hp,rfl⟩,hval⟩ := exists_lt_of_lt_csSup (sensitivities_nonempty d n)
      ((lt_div_iff₀ hs).mp hl)
    exact ⟨p,hp,hval.le⟩

theorem peak_zero (n : ℕ) : peak 0 n = 0 := by
  have he (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 0) : AS (threshold p) = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
    simp [AS, cost, influence, changes, threshold]
  apply le_antisymm
  · refine csSup_le (sensitivities_nonempty 0 n) ?_
    rintro _ ⟨p,hp,rfl⟩
    exact (he p hp).le
  · exact le_csSup (sensitivities_bounded 0 n) ⟨0,by simp,he _ (by simp)⟩

end
end Sharp
