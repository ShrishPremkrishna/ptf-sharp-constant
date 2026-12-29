import Sharp.Pivot
import Mathlib.Tactic.Positivity

/-! The finite summation used before the iterated limit in §3.6. Class labels
can have empty fibers at individual dimensions. -/
namespace Sharp
open Finset Real
open scoped BigOperators
noncomputable section
variable {n H : ℕ}

lemma class_roots_le (C : Fin H → Finset (Fin n)) (hc : ∑ j, (C j).card ≤ n) :
    ∑ j, √((C j).card : ℝ) ≤ √(H:ℝ) * √(n:ℝ) := by
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => sqrt_nonneg _)) (by positivity)).mp
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin H => (1:ℝ))
    (fun j => √((C j).card : ℝ))
  simp only [one_mul, one_pow, sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))

/-- x is the cost on each retained class, y its derivative-field cost,
z its correlation, m the mismatch allowance and s its linear weight.
The class cost and weight bounds may already be normalized. -/
lemma class_sum {x y z m s : Fin H → ℝ} (j : ℕ) (c : ℝ) (u v : Fin H → ℝ)
    (hstep : ∀ k, x k ≤ z k + y k + 4*m k)
    (hder : ∀ k, y k - j*c*s k ≤ u k)
    (hcor : ∀ k, z k - c*s k ≤ v k) :
    (∑ k, x k) - ((j:ℝ)+1)*c*(∑ k, s k) ≤
      (∑ k, u k) + (∑ k, v k) + 4*∑ k, m k := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun k _ => by linarith [hstep k, hder k, hcor k]

lemma mismatch_sum {C : Fin H → Finset (Fin n)} (hc : ∑ j, (C j).card ≤ n)
    {M : Fin H → ℝ} {σ : ℝ} (hs : 0 ≤ σ)
    (hm : ∀ j, M j ≤ σ * √((C j).card:ℝ)) :
    ∑ j, M j ≤ σ * √(H:ℝ) * √(n:ℝ) := by
  apply (sum_le_sum (s := univ) fun j _ => hm j).trans
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (class_roots_le C hc) hs

lemma slopeError_combine (q g target : Cube n → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    slopeError q target b k ≤
      2 * (𝔼 x, (slope (fun y => q y - g y) k x / b k) ^ 2) + 2 * slopeError g target b k := by
  unfold slopeError
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have hs : slope (fun y => q y - g y) k x = slope q k x - slope g k x := by
    unfold slope
    ring
  rw [hs, sub_div]
  nlinarith [sq_nonneg ((slope q k x / b k - slope g k x / b k) -
    (slope g k x / b k - target x))]

end
end Sharp
