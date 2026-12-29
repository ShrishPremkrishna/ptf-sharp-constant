import Sharp.Influence
import Sharp.Lower.Flip
import Sharp.Lower.Moments
import Mathlib.Algebra.Polynomial.Taylor

/-! The derivative approximation in §3.6. Expand about the actual vertex
value of the linear form, so the error is a sum of higher Taylor terms. -/
namespace Sharp.Multiplicity
open Finset Polynomial
open scoped BigOperators
noncomputable section
variable {n : ℕ}

lemma square_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

def polyBound (p : ℝ[X]) : ℝ :=
  (p.natDegree + 1 : ℕ) * ∑ j ∈ range (p.natDegree+1), (p.coeff j)^2 * evenMoment j

lemma polynomial_second (p : ℝ[X]) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) :
    (𝔼 x, p.eval (clin a x) ^ 2) ≤ polyBound p := by
  simp only [eval_eq_sum_range]
  refine (expect_le_expect (s := univ) fun x _ => square_sum _ _).trans ?_
  rw [← mul_expect, expect_sum_comm, card_range]
  unfold polyBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun j _ => ?_
  simp only [mul_pow, ← mul_expect, ← pow_mul]
  rw [Nat.mul_comm j 2]
  exact mul_le_mul_of_nonneg_left (cube_moments j n a ha).1 (sq_nonneg _)

lemma taylor_error (h : ℝ[X]) (z u : ℝ) (hu : u ≠ 0) :
    (h.eval (z+u) - h.eval z) / u - h.derivative.eval z =
      ∑ k ∈ range h.natDegree, (hasseDeriv (k+2) h).eval z * u^(k+1) := by
  have he : h.eval (z+u) =
      ∑ k ∈ range (h.natDegree+1+1), (taylor z h).coeff k * u^k := by
    rw [add_comm z u, ← taylor_eval]
    apply eval_eq_sum_range'
    rw [natDegree_taylor]
    omega
  rw [he, sum_range_succ', sum_range_succ']
  simp only [Nat.zero_add, taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, add_sub_cancel_right]
  rw [add_div, mul_div_cancel_right₀ _ hu, add_sub_cancel_right, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [taylor_coeff, pow_succ u (k+1), ← mul_assoc, mul_div_cancel_right₀ _ hu]

lemma difference_bound (h : ℝ[X]) (z u : ℝ) (hu : u ≠ 0) (hu' : |u| ≤ 2) :
    ((h.eval (z+u)-h.eval z)/u - h.derivative.eval z)^2 ≤
      h.natDegree * ∑ k ∈ range h.natDegree,
        ((hasseDeriv (k+2) h).eval z)^2 * (2:ℝ)^(2*k) * u^2 := by
  rw [taylor_error h z u hu]
  apply (square_sum _ _).trans
  rw [card_range]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun k _ => ?_
  rw [pow_succ u k, mul_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs, abs_pow, ← pow_mul, Nat.mul_comm k 2]
  exact pow_le_pow_left₀ (abs_nonneg _) hu' _

lemma slope_quotient (h : ℝ[X]) (a : Fin n → ℝ) (i : Fin n) (ha : a i ≠ 0)
    (x : Cube n) :
    slope (fun y => h.eval (clin a y)) i x / a i =
    (h.eval (clin a x + -(2*a i*coord x i)) - h.eval (clin a x)) / (-(2*a i*coord x i)) := by
  rw [slope_eq, clin_flip]
  rcases coord_sign x i with he | he <;> rw [he] <;> field_simp <;> ring

def differenceConstant (h : ℝ[X]) : ℝ :=
  h.natDegree * ∑ k ∈ range h.natDegree,
    polyBound (hasseDeriv (k+2) h) * (2:ℝ)^(2*k) * 4

theorem difference_second (h : ℝ[X]) (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1)
    (i : Fin n) (hi : a i ≠ 0) :
    (𝔼 x, (slope (fun y => h.eval (clin a y)) i x / a i -
      h.derivative.eval (clin a x))^2) ≤ differenceConstant h * a i ^ 2 := by
  let u (x : Cube n) := -(2 * a i * coord x i)
  have hi' : |a i| ≤ 1 := by
    have hv := (single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _)
      (mem_univ i)).trans ha
    exact abs_le_of_sq_le_sq (by simpa using hv) zero_le_one
  have hu (x : Cube n) : u x ≠ 0 := by
    rcases coord_sign x i with he|he <;> simp [u, he, hi]
  have hub (x : Cube n) : |u x| ≤ 2 := by
    rcases coord_sign x i with he|he <;>
      simp [u, he, abs_mul] <;> linarith
  have hsq (x : Cube n) : u x ^ 2 = 4 * a i ^ 2 := by
    simp only [u, neg_sq, mul_pow, coord_sq, mul_one]
    ring
  simp only [slope_quotient h a i hi]
  apply (expect_le_expect (s := univ) fun x _ =>
    difference_bound h (clin a x) (u x) (hu x) (hub x)).trans
  simp only [hsq, ← mul_expect, expect_sum_comm, ← expect_mul]
  unfold differenceConstant
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc _ 4]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (polynomial_second _ _ ha) (by positivity)) (by norm_num)) (sq_nonneg _)

end
end Sharp.Multiplicity
