import Sharp.Mask
import Sharp.Lower.Moments
import Sharp.Lower.Flip

/-! §3.5, moments of the retained part of a linear form under a random mask. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem clin_moment_two (a : Fin n → ℝ) : 𝔼 x, clin a x ^ 2 ≤ ∑ i, a i ^ 2 := by
  have h := (cm_le_gm n a 2).2
  have h2 : gmom 2 = 1 := by
    rw [show 2 = 2 * 1 by rfl, gmom_even]; norm_num [evenMoment]
  rw [gm_eq, h2, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _), mul_one] at h
  exact h

theorem clin_moment_four (a : Fin n → ℝ) : 𝔼 x, clin a x ^ 4 ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  have h := (cm_le_gm n a 4).2
  have h2 : gmom 4 = 3 := by
    rw [show 4 = 2 * 2 by rfl, gmom_even]; norm_num [evenMoment, Nat.factorial]
  rw [gm_eq, h2, show √(∑ i, a i ^ 2) ^ 4 = (√(∑ i, a i ^ 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _), mul_comm] at h
  exact h

/-- Inclusion probabilities of a random mask. -/
theorem mask_subset (η : ℝ) (J : Finset (Fin n)) :
    ∑ T : Finset (Fin n), (if J ⊆ T then mask η T else 0) = η ^ J.card := by
  have h := prod_add (fun _ : Fin n => η) (fun i => if i ∈ J then 0 else 1 - η) univ
  rw [powerset_univ] at h
  have e : ∏ i, (η + if i ∈ J then 0 else 1 - η) = η ^ J.card := by
    have : ∀ i, (η + if i ∈ J then 0 else 1 - η) = if i ∈ J then η else 1 := fun i => by
      split_ifs <;> ring
    simp only [this]
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [← e, h]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_const]
  unfold mask
  split_ifs with hJ
  · congr 1
    rw [prod_congr rfl (g := fun _ => 1 - η) fun i hi => if_neg fun h =>
      (mem_sdiff.1 hi).2 (hJ h), prod_const, card_univ_sdiff, Fintype.card_fin]
  · obtain ⟨i, hi, hiT⟩ := not_subset.1 hJ
    rw [prod_eq_zero (i := i) (mem_sdiff.2 ⟨mem_univ i, hiT⟩) (by rw [if_pos hi]), mul_zero]

theorem mask_linear (η : ℝ) (c : Fin n → ℝ) :
    ∑ T : Finset (Fin n), mask η T * ∑ i ∈ T, c i = η * ∑ i, c i := by
  have e : ∀ T : Finset (Fin n), mask η T * ∑ i ∈ T, c i =
      ∑ i, c i * if i ∈ T then mask η T else 0 := fun T => by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ T)]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [sum_eq_zero (s := filter (· ∉ T) univ) fun i hi => by simp [(mem_filter.1 hi).2], add_zero]
    exact sum_congr rfl fun i hi => by rw [if_pos hi, mul_comm]
  simp only [e]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, mask_marginal, mul_comm]

theorem mask_square {η : ℝ} (_h0 : 0 ≤ η) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ T : Finset (Fin n), mask η T * (∑ i ∈ T, c i) ^ 2 ≤
      η * ∑ i, c i ^ 2 + η ^ 2 * (∑ i, c i) ^ 2 := by
  have e : ∀ T : Finset (Fin n), mask η T * (∑ i ∈ T, c i) ^ 2 =
      ∑ i, ∑ j, c i * c j * if {i, j} ⊆ T then mask η T else 0 := fun T => by
    have h1 : ∑ i ∈ T, c i = ∑ i, if i ∈ T then c i else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [h1, pow_two, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [insert_subset_iff, hi, hj]; ring
  simp only [e]
  rw [sum_comm]
  have e2 : ∀ i, ∑ T : Finset (Fin n), ∑ j, (c i * c j * if {i, j} ⊆ T then mask η T else 0) =
      ∑ j, c i * c j * η ^ ({i, j} : Finset (Fin n)).card := fun i => by
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← mul_sum, mask_subset]
  simp only [e2]
  have h3 : ∀ i j, c i * c j * η ^ ({i, j} : Finset (Fin n)).card ≤
      (if i = j then η * c i ^ 2 else 0) + η ^ 2 * (c i * c j) := fun i j => by
    have hij := mul_nonneg (hc i) (hc j)
    by_cases h : i = j
    · subst h
      have : 0 ≤ η ^ 2 * (c i * c i) := by positivity
      simp only [pair_eq_singleton, card_singleton, pow_one, if_true]
      nlinarith
    · rw [card_pair h, if_neg h]; linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h3 i j).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
  rw [pow_two (∑ i, c i), sum_mul_sum]
  simp only [mul_sum]

end
end Sharp
