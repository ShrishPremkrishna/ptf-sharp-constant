import Sharp.Projection
import Sharp.Degree

namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

/-- L² influence of the polynomial itself, distinct from sign sensitivity. -/
def energy (q : Cube n → ℝ) (i : Fin n) := 𝔼 x, slope q i x ^ 2

lemma energy_nonneg (q : Cube n → ℝ) (i : Fin n) : 0 ≤ energy q i :=
  expect_nonneg fun _ _ => sq_nonneg _

lemma slope_eq (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    slope q i x = coord x i * (q x - q (flip i x)) / 2 := by
  cases hi : x i <;> have hu := (update_eq_self_iff (f := x) (a := i)).mpr hi.symm <;>
    simp [slope, coord, flip, hi, hu]

lemma coeff_flip (q : Cube n → ℝ) (i : Fin n) (J : Finset (Fin n)) :
    coeff (fun x => q (flip i x)) J = if i ∈ J then -coeff q J else coeff q J := by
  have h := expect_flip i (fun x => q (flip i x) * walsh J x)
  simp only [flip_flip] at h
  by_cases hi : i ∈ J
  · simp only [walsh_flip J hi, mul_neg, expect_neg_distrib] at h
    exact h.symm.trans (if_pos hi).symm
  · have hw (x : Cube n) : walsh J (flip i x) = walsh J x := by
      refine prod_congr rfl fun j hj => coord_flip_ne x ?_
      exact fun h' => hi (h' ▸ hj)
    simp only [hw] at h
    exact h.symm.trans (if_neg hi).symm

lemma energy_fourier (q : Cube n → ℝ) (i : Fin n) :
    energy q i = ∑ J, if i ∈ J then coeff q J ^ 2 else 0 := by
  let r (x : Cube n) := (q x - q (flip i x))/2
  have he : energy q i = 𝔼 x, r x ^ 2 := by
    refine expect_congr rfl fun x _ => ?_
    rw [slope_eq, div_pow, mul_pow, coord_sq, one_mul]
    simp only [r, div_pow]
  rw [he, parseval]
  refine sum_congr rfl fun J _ => ?_
  have hc : coeff r J = (coeff q J - coeff (fun x => q (flip i x)) J) / 2 := by
    simp only [coeff, r, div_mul_eq_mul_div, sub_mul, expect_sub_distrib, ← expect_div]
  rw [hc, coeff_flip]
  split <;> ring

lemma sum_energy_eq (q : Cube n → ℝ) :
    ∑ i, energy q i = ∑ J, (J.card : ℝ) * coeff q J ^ 2 := by
  simp only [energy_fourier]
  rw [sum_comm]
  simp

lemma HasDegree.sum_energy_le {q : Cube n → ℝ} (h : HasDegree d q) :
    ∑ i, energy q i ≤ d * variance q := by
  rw [sum_energy_eq, variance_fourier, mul_sum]
  refine sum_le_sum fun J _ => ?_
  by_cases he : J = ∅
  · simp [he]
  rw [if_neg he]
  rcases le_or_gt J.card d with hJ | hJ
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (sq_nonneg _)
  · simp [h.coeff_zero hJ]

lemma variance_le_sum_energy (q : Cube n → ℝ) : variance q ≤ ∑ i, energy q i := by
  rw [variance_fourier, sum_energy_eq]
  refine sum_le_sum fun J _ => ?_
  by_cases he : J = ∅
  · simp [he]
  rw [if_neg he]
  have hJ : 1 ≤ J.card := one_le_card.mpr (nonempty_iff_ne_empty.mpr he)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hJ)

lemma expect_energy_slice (T : Finset (Fin n)) (q : Cube n → ℝ) {i : Fin n} (hi : i ∈ T) :
    (𝔼 z, energy (slice T z q) i) = energy q i := by
  have he (z x : Cube n) : slope (slice T z q) i x = slope q i (splice T z x) := by
    simp [slope_eq, slice, splice_flip_of_mem hi, show coord (splice T z x) i = coord x i by
      simp [coord, splice, hi]]
  simpa only [energy, he] using expect_splice T (fun x => slope q i x ^ 2)

end
end Sharp
