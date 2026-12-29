import Sharp.Edge
import Sharp.Lower.Logistic

/-! Conditional differences in one coordinate, by pairing `x` with its flip. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem coord_flip_linear (i : Fin n) (x : Cube n) : coord (flip i x) i = -coord x i := by
  unfold coord flip; cases h : x i <;> simp

theorem clin_flip (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    clin a (flip i x) = clin a x + -(2 * a i * coord x i) := by
  unfold clin lin
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), coord_flip_linear]
  have : ∑ j ∈ univ.erase i, a j * coord (flip i x) j = ∑ j ∈ univ.erase i, a j * coord x j := by
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≠ i := (mem_erase.1 hj).1
    simp [coord, flip, hj']
  rw [this]; ring

theorem coord_sign (x : Cube n) (i : Fin n) : coord x i = 1 ∨ coord x i = -1 := by
  unfold coord; split_ifs <;> simp

theorem pair_diff {f f1 f2 : ℝ → ℝ} {K : ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
    (h1 : ∀ x, HasDerivAt f1 (f2 x) x) (hK : ∀ x, |f2 x| ≤ K) (a : Fin n → ℝ) (i : Fin n) :
    |𝔼 x, coord x i * f (clin a x) - a i * 𝔼 x, f1 (clin a x)| ≤ 3 * K * a i ^ 2 := by
  have e : 𝔼 x, coord x i * f (clin a x) - a i * 𝔼 x, f1 (clin a x) =
      𝔼 x, ((coord x i * f (clin a x) - a i * f1 (clin a x)) +
        (coord (flip i x) i * f (clin a (flip i x)) - a i * f1 (clin a (flip i x)))) / 2 := by
    rw [← expect_div, expect_add_distrib,
      expect_flip i fun x => coord x i * f (clin a x) - a i * f1 (clin a x), expect_sub_distrib,
      ← mul_expect]
    ring
  rw [e]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
  rw [coord_flip_linear, clin_flip]
  set t := clin a x
  set y := coord x i
  have t1 := taylor_two h0 h1 hK t (-(2 * a i * y))
  have t2 := diff_bound (z := t) h1 (fun x _ => hK x) (-(2 * a i * y)) le_rfl
  have hy : |y| = 1 := by rcases coord_sign x i with h | h <;> simp [y, h]
  have hy2 : y ^ 2 = 1 := by rw [← sq_abs, hy]; norm_num
  have ha : |-(2 * a i * y)| = 2 * |a i| := by rw [abs_neg, abs_mul, abs_mul, hy]; simp
  rw [ha] at t1 t2
  have id : (y * f t - a i * f1 t + (-y * f (t + -(2 * a i * y)) -
      a i * f1 (t + -(2 * a i * y)))) / 2 =
      -(y / 2) * (f (t + -(2 * a i * y)) - f t - f1 t * -(2 * a i * y)) -
        a i / 2 * (f1 (t + -(2 * a i * y)) - f1 t) := by
    linear_combination (a i * f1 t) * hy2
  rw [id]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, hy, abs_two]
  have h3 := mul_le_mul_of_nonneg_left t2 (abs_nonneg (a i))
  have h4 : |a i| ^ 2 = a i ^ 2 := sq_abs _
  have h5 : K * (2 * |a i|) ^ 2 = 4 * (K * a i ^ 2) := by rw [mul_pow, h4]; ring
  have h6 : |a i| * (K * (2 * |a i|)) = 2 * (K * a i ^ 2) := by rw [← h4]; ring
  rw [h5] at t1
  rw [h6] at h3
  linarith

#print axioms pair_diff
end
end Sharp
