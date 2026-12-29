import Sharp.Edge
import Sharp.Slicing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-! Walsh analysis with real coefficients and uniform expectation. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def mean (q : Cube n → ℝ) : ℝ := 𝔼 x, q x
def variance (q : Cube n → ℝ) : ℝ := 𝔼 x, (q x - mean q)^2
def walsh (J : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ J, coord x i
def coeff (q : Cube n → ℝ) (J : Finset (Fin n)) : ℝ := 𝔼 x, q x * walsh J x

@[simp] theorem coord_sq (x : Cube n) (i : Fin n) : coord x i ^ 2 = 1 := by
  unfold coord
  split <;> norm_num

@[simp] theorem coord_mul_self (x : Cube n) (i : Fin n) : coord x i * coord x i = 1 := by
  rw [← sq, coord_sq]

@[simp] theorem coord_flip (x : Cube n) (i : Fin n) : coord (flip i x) i = -coord x i := by
  cases hx : x i <;> simp [coord, flip, hx]

theorem coord_flip_ne (x : Cube n) {i j : Fin n} (h : j ≠ i) :
    coord (flip i x) j = coord x j := by simp [coord, flip, h]

@[simp] theorem coeff_empty (q : Cube n → ℝ) : coeff q ∅ = mean q := by
  simp [mean, coeff, walsh]

theorem variance_nonneg (q : Cube n → ℝ) : 0 ≤ variance q :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem variance_eq (q : Cube n → ℝ) :
    variance q = (𝔼 x, q x ^ 2) - mean q ^ 2 := by
  simp only [variance, sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const, mean]
  ring

theorem walsh_flip (J : Finset (Fin n)) {i : Fin n} (hi : i ∈ J) (x : Cube n) :
    walsh J (flip i x) = -walsh J x := by
  unfold walsh
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase J (coord x) hi, coord_flip, neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => coord_flip_ne x (mem_erase.mp hj).1

theorem coeff_eq_zero (q : Cube n → ℝ) {i : Fin n} (hi : ∀ x, q (flip i x) = q x)
    {J : Finset (Fin n)} (hJ : i ∈ J) : coeff q J = 0 := by
  have h := expect_flip i (fun x => q x * walsh J x)
  simp only [hi, walsh_flip J hJ, mul_neg, expect_neg_distrib] at h
  unfold coeff
  linarith

theorem walsh_kernel (x y : Cube n) :
    ∑ J : Finset (Fin n), walsh J x * walsh J y = if x = y then (2 : ℝ)^n else 0 := by
  have h := prod_one_add (f := fun i => coord x i * coord y i) univ
  simp only [powerset_univ, prod_mul_distrib] at h
  unfold walsh
  rw [← h]
  split
  · subst y
    simp [one_add_one_eq_two]
  · rename_i hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [coord]

theorem expansion (q : Cube n → ℝ) (x : Cube n) :
    ∑ J, coeff q J * walsh J x = q x := by
  simp only [coeff, expect_mul, ← expect_sum_comm, mul_assoc, ← mul_sum, walsh_kernel]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite, Cube]

theorem parseval_pair (q r : Cube n → ℝ) :
    (𝔼 x, q x * r x) = ∑ J, coeff q J * coeff r J := by
  calc
    _ = 𝔼 x, q x * ∑ J, coeff r J * walsh J x := by simp only [expansion]
    _ = _ := by
      simp only [mul_sum, expect_sum_comm]
      refine sum_congr rfl fun J _ => ?_
      conv_rhs => lhs; unfold coeff
      rw [expect_mul]
      apply expect_congr rfl
      intros
      ring

theorem parseval (q : Cube n → ℝ) :
    (𝔼 x, q x ^ 2) = ∑ J, coeff q J ^ 2 := by
  simpa only [sq] using parseval_pair q q

theorem variance_fourier (q : Cube n → ℝ) :
    variance q = ∑ J, if J = ∅ then 0 else coeff q J ^ 2 := by
  rw [variance_eq, parseval]
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n))), coeff_empty]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
  rw [if_pos rfl, zero_add, add_sub_cancel_left]
  exact sum_congr rfl fun _ h => (if_neg (mem_erase.mp h).1).symm

end
end Sharp
