import Sharp.Fourier

namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem influence_nonneg (f : Cube n → ℝ) (i : Fin n) : 0 ≤ influence f i := by
  refine expect_nonneg fun _ _ => ?_
  unfold changes
  split <;> norm_num

theorem as_nonneg (f : Cube n → ℝ) : 0 ≤ AS f :=
  sum_nonneg (s := univ) fun i _ => influence_nonneg f i

theorem variance_zero {q : Cube n → ℝ} (h : variance q = 0) (x : Cube n) :
    q x = mean q := by
  have h0 := (expect_eq_zero_iff_of_nonneg (f := fun x => (q x - mean q)^2)
    (fun _ _ => sq_nonneg _)).mp h x (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

theorem as_eq_zero_of_variance_zero {q : Cube n → ℝ} (h : variance q = 0) :
    AS (signFn q) = 0 := by
  simp [AS, cost, influence, changes, signFn, variance_zero h]

lemma crossing_square (a b μ : ℝ) :
    μ^2 * changes (sgn a) (sgn b) ≤ (a-μ)^2 + (b-μ)^2 := by
  unfold changes
  split
  · rw [mul_zero]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rename_i h
    rw [mul_one]
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> norm_num [sgn, ha, hb] at h
    · rcases le_total 0 μ with hμ | hμ
      · nlinarith [sq_nonneg (a-μ), mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hμ]
      · nlinarith [sq_nonneg (b-μ), mul_nonpos_of_nonneg_of_nonpos ha hμ]
    · rcases le_total 0 μ with hμ | hμ
      · nlinarith [sq_nonneg (b-μ), mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hμ]
      · nlinarith [sq_nonneg (a-μ), mul_nonpos_of_nonneg_of_nonpos hb hμ]

theorem mean_sq_influence_le (q : Cube n → ℝ) (i : Fin n) :
    mean q ^ 2 * influence (signFn q) i ≤ 2 * variance q := by
  have h := expect_le_expect (s := (univ : Finset (Cube n))) fun x _ =>
    crossing_square (q x) (q (flip i x)) (mean q)
  rw [← mul_expect, expect_add_distrib, expect_flip i (fun x => (q x-mean q)^2),
    ← two_mul] at h
  exact h

theorem mean_sq_as_base (q : Cube n → ℝ) :
    mean q ^ 2 * AS (signFn q) ≤ 2 * n * variance q := by
  unfold AS cost
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun i _ => mean_sq_influence_le q i)).trans
  simp
  linarith

end
end Sharp
