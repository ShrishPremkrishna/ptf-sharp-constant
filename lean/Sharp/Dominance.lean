import Sharp.Blocks
import Sharp.Subset
import Sharp.Base

/-! §2.2. Suppress sensitivity by the square of the mean-to-sd ratio.
The proof is finite and does not use a tree or a stopping time. -/
namespace Sharp
open Finset Real
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

def blockCount (d : ℕ) := 128*d^2
def largeConstant (d : ℕ) : ℝ := 8 * coarseConstant d * √(blockCount d)

lemma largeConstant_nonneg (hd : 1 ≤ d) : 0 ≤ largeConstant d :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (coarseConstant_ge_one hd))) (sqrt_nonneg _)

lemma blockCount_gt_two (hd : 1 ≤ d) : 2 < blockCount d := by
  unfold blockCount
  have : 1 ≤ d^2 := one_le_pow₀ hd
  omega

lemma block_smaller {m : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (h : blockCount d * m ≤ 2*n) :
    m < n := by
  by_contra! hmn
  exact (Nat.mul_lt_mul_of_pos_right (blockCount_gt_two hd) hn).not_ge
    ((Nat.mul_le_mul_left _ hmn).trans h)

lemma block_root_le {m : ℕ} (hd : 1 ≤ d) (h : blockCount d * m ≤ 2*n) :
    √(m:ℝ) ≤ √(n:ℝ) / (8*d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have h' : (128:ℝ)*d^2*m ≤ 2*n := by exact_mod_cast h
  linarith

lemma absorb_blocks (hd : 1 ≤ d) (n : ℕ) :
    (2 * largeConstant d * d + 2 * coarseConstant d * blockCount d) *
      (√(n:ℝ) / (8*d)) ≤ largeConstant d * √(n:ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hA : 0 ≤ coarseConstant d := zero_le_one.trans (coarseConstant_ge_one hd)
  have hB : (blockCount d : ℝ) = 128*(d:ℝ)^2 := by simp [blockCount]
  have hr : 8 * (d:ℝ) ≤ √(blockCount d) := by
    rw [hB, le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg (d:ℝ)]
  have hl : 64 * coarseConstant d * d ≤ largeConstant d := by
    unfold largeConstant
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 8 * coarseConstant d by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (largeConstant d * (8*d)) * √(n:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      rw [hB]
      linarith [mul_le_mul_of_nonneg_right hl hd'.le,
        mul_nonneg (largeConstant_nonneg hd) hd'.le]
    _ = _ := by ring

lemma small_dimension (hd : 1 ≤ d) (hn : n ≤ blockCount d) :
    2 * (n:ℝ) ≤ largeConstant d * √(n:ℝ) := by
  have hs : √(n:ℝ) ≤ √(blockCount d) := sqrt_le_sqrt (by exact_mod_cast hn)
  have hc : 2 * √(n:ℝ) ≤ largeConstant d := by
    unfold largeConstant
    linarith [mul_le_mul_of_nonneg_right (coarseConstant_ge_one hd) (sqrt_nonneg (blockCount d)),
      sqrt_nonneg (blockCount d)]
  calc
    _ = 2 * √(n:ℝ) * √(n:ℝ) := by rw [mul_assoc, mul_self_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)

private lemma one_block (hd : 1 ≤ d) {q : Cube n → ℝ} (hq : HasDegree d q)
    (T : Finset (Fin n)) (z : Cube n) (R : ℝ) (hr : √(T.card:ℝ) ≤ R)
    (ih : mean (restrict T z q)^2 * AS (signFn (restrict T z q)) ≤
      largeConstant d * variance (restrict T z q) * √(T.card:ℝ)) :
    mean q ^ 2 * AS (restrict T z (signFn q)) ≤
      (2 * largeConstant d * variance (slice T z q) +
        2 * coarseConstant d * (mean q - mean (slice T z q)) ^ 2) * R := by
  let F := AS (signFn (restrict T z q))
  let ν := mean (slice T z q)
  have hf : 0 ≤ F := as_nonneg _
  have hA : 0 ≤ coarseConstant d := zero_le_one.trans (coarseConstant_ge_one hd)
  have hc : F ≤ coarseConstant d * R :=
    ((hq.restrict T z).as_le hd).trans (mul_le_mul_of_nonneg_left hr hA)
  rw [mean_restrict, variance_restrict] at ih
  have hind : ν^2 * F ≤ largeConstant d * variance (slice T z q) * R :=
    ih.trans (mul_le_mul_of_nonneg_left hr
      (mul_nonneg (largeConstant_nonneg hd) (variance_nonneg _)))
  have hμ : mean q ^ 2 ≤ 2 * ν^2 + 2 * (mean q - ν)^2 := by
    nlinarith [sq_nonneg (mean q - 2*ν)]
  change mean q ^ 2 * F ≤ (2 * largeConstant d * variance (slice T z q) +
    2 * coarseConstant d * (mean q - ν)^2) * R
  linarith only [mul_le_mul_of_nonneg_right hμ hf, hind,
    mul_le_mul_of_nonneg_left hc (sq_nonneg (mean q - ν))]

theorem mean_sq_as (hd : 1 ≤ d) {q : Cube n → ℝ} (hq : HasDegree d q) :
    mean q ^ 2 * AS (signFn q) ≤ largeConstant d * variance q * √(n:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv := variance_nonneg q
    have hA : 0 ≤ coarseConstant d := zero_le_one.trans (coarseConstant_ge_one hd)
    by_cases hn : n ≤ blockCount d
    · apply (mean_sq_as_base q).trans
      rw [mul_right_comm (largeConstant d)]
      exact mul_le_mul_of_nonneg_right (small_dimension hd hn) hv
    have hn' : 0 < n := by omega
    obtain ⟨σ,hσ⟩ := balanced_blocks (show 0 < blockCount d by
      have := blockCount_gt_two hd
      omega) (Nat.le_of_not_ge hn)
    let R := √(n:ℝ)/(8*d)
    have hr : 0 ≤ R := by unfold R; positivity
    have hs (j : Fin (blockCount d)) (z : Cube n) := one_block hd hq (block σ j) z R
      (block_root_le hd (hσ j)) (ih _ (block_smaller hd hn' (hσ j)) (hq.restrict _ _))
    rw [← sum_restricted_cost σ, mul_sum]
    simp only [mul_expect]
    apply (sum_le_sum (s := univ) fun j _ =>
      expect_le_expect (s := univ) fun z _ => hs j z).trans
    simp only [← expect_mul, expect_add_distrib, ← mul_expect, ← sum_mul, sum_add_distrib, ← mul_sum]
    calc
      _ ≤ (2 * largeConstant d * (d * variance q) +
          2 * coarseConstant d * (blockCount d * variance q)) * R :=
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left (sum_block_variance σ hq)
            (mul_nonneg (by norm_num) (largeConstant_nonneg hd)))
          (mul_le_mul_of_nonneg_left (sum_block_mean_error σ q)
            (mul_nonneg (by norm_num) hA))) hr
      _ = ((2 * largeConstant d * d + 2 * coarseConstant d * blockCount d) * R) *
          variance q := by ring
      _ ≤ _ := by
        rw [mul_right_comm (largeConstant d)]
        exact mul_le_mul_of_nonneg_right (absorb_blocks hd n) hv

theorem large_mean_bound (hd : 1 ≤ d) {q : Cube n → ℝ} (hq : HasDegree d q)
    {k : ℝ} (hk : 0 < k) (hr : k^2 * variance q ≤ mean q ^ 2) :
    AS (signFn q) ≤ largeConstant d * √(n:ℝ) / k^2 := by
  rcases (variance_nonneg q).eq_or_lt with hv | hv
  · rw [as_eq_zero_of_variance_zero hv.symm]
    exact div_nonneg (mul_nonneg (largeConstant_nonneg hd) (sqrt_nonneg _)) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hv
  have h := (mul_le_mul_of_nonneg_right hr (as_nonneg (signFn q))).trans (mean_sq_as hd hq)
  linarith only [h]

end
end Sharp
