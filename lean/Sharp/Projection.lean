import Sharp.Fourier

/-! Conditional means are orthogonal projections retaining precisely those
Walsh characters supported outside the free set. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def project (T : Finset (Fin n)) (q : Cube n → ℝ) (z : Cube n) : ℝ :=
  mean (slice T z q)

theorem mean_project (T : Finset (Fin n)) (q : Cube n → ℝ) :
    mean (project T q) = mean q := expect_splice T q

theorem coeff_project (T : Finset (Fin n)) (q : Cube n → ℝ) (J : Finset (Fin n)) :
    coeff (project T q) J = if Disjoint J T then coeff q J else 0 := by
  split
  · rename_i h
    have hw (z y : Cube n) : walsh J (splice T z y) = walsh J z := by
      refine prod_congr rfl fun i hi => ?_
      simp [coord, splice, disjoint_left.mp h hi]
    simpa only [coeff, project, mean, slice, expect_mul, hw] using
      expect_splice T (fun x => q x * walsh J x)
  · rename_i h
    obtain ⟨i, hi, hit⟩ := not_disjoint_iff.mp h
    apply coeff_eq_zero _ _ hi
    intro z
    apply expect_congr rfl
    intro y _
    unfold slice
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [splice, hit]
    · simp [splice, flip, hj]

theorem total_variance (T : Finset (Fin n)) (q : Cube n → ℝ) :
    (𝔼 z, variance (slice T z q)) + variance (project T q) = variance q := by
  simp only [variance_eq, expect_sub_distrib, mean_project]
  have h : (𝔼 z, 𝔼 y, slice T z q y ^ 2) = 𝔼 x, q x ^ 2 :=
    expect_splice T (fun x => q x ^ 2)
  rw [h]
  unfold project
  ring

theorem expect_mean_error (T : Finset (Fin n)) (q : Cube n → ℝ) :
    (𝔼 z, (mean q - mean (slice T z q)) ^ 2) ≤ variance q := by
  have h : 0 ≤ 𝔼 z, variance (slice T z q) := expect_nonneg fun _ _ => variance_nonneg _
  rw [← total_variance T q]
  apply le_add_of_nonneg_of_le h
  apply le_of_eq
  unfold variance
  rw [mean_project]
  exact expect_congr rfl fun _ _ => (sub_sq_comm _ _)

theorem expect_variance_slice (T : Finset (Fin n)) (q : Cube n → ℝ) :
    (𝔼 z, variance (slice T z q)) = ∑ J, if Disjoint J T then 0 else coeff q J ^ 2 := by
  have h := total_variance T q
  rw [eq_sub_iff_add_eq.mpr h]
  rw [variance_eq, variance_eq, mean_project, parseval, parseval, sub_sub_sub_cancel_right,
    ← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [coeff_project]
  split <;> simp

end
end Sharp
