import Sharp.Slicing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bernoulli masks. The inclusion-weighted cardinality has the law of one
plus a binomial variable. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def mask (η : ℝ) (T : Finset (Fin n)) := η ^ T.card * (1-η) ^ (n-T.card)

def binAvg (m : ℕ) (η : ℝ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ) * (η^k * (1-η)^(m-k)) * f k

lemma mask_nonneg {η : ℝ} (h : 0 ≤ η) (h' : η ≤ 1) (T : Finset (Fin n)) :
    0 ≤ mask η T :=
  mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr h') _)

lemma binAvg_one (m : ℕ) (η : ℝ) : binAvg m η (fun _ => 1) = 1 := by
  unfold binAvg
  simp only [mul_one, mul_comm ((Nat.choose _ _ : ℕ) : ℝ), ← add_pow]
  rw [show η + (1-η) = 1 by ring, one_pow]

lemma subset_sizes {α : Type*} (U : Finset α) (F : ℕ → ℝ) :
    ∑ T ∈ U.powerset, F T.card =
      ∑ k ∈ range (U.card+1), (U.card.choose k : ℝ) * F k := by
  classical
  have h : ∀ T ∈ U.powerset, T.card ∈ range (U.card+1) := fun _ hT =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT)))
  rw [← sum_fiberwise_of_maps_to' (g := Finset.card) h F]
  simp only [← powersetCard_eq_filter, sum_const, nsmul_eq_mul, card_powersetCard]

lemma mask_total (n : ℕ) (η : ℝ) : ∑ T : Finset (Fin n), mask η T = 1 := by
  have h := subset_sizes (univ : Finset (Fin n)) (fun k => η^k * (1-η)^(n-k))
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  unfold mask
  rw [h]
  simpa only [binAvg, mul_one] using binAvg_one n η

lemma sum_containing (i : Fin n) (F : ℕ → ℝ) :
    (∑ T : Finset (Fin n), if i ∈ T then F T.card else 0) =
      ∑ k ∈ range (n-1+1), ((n-1).choose k : ℝ) * F (k+1) := by
  let U := univ.erase i
  have hu : U.card = n-1 := by simp [U]
  have h := subset_sizes U (fun k => F (k+1))
  rw [hu] at h
  rw [← h, ← sum_filter]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ T))
  · intro T _
    simp
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2
  · intro T hT
    have hi : i ∉ T := fun hi => (mem_erase.mp (mem_powerset.mp hT hi)).1 rfl
    exact erase_insert hi
  · intro T hT
    rw [card_erase_add_one (mem_filter.mp hT).2]

theorem mask_size (η : ℝ) (i : Fin n) (F : ℕ → ℝ) :
    (∑ T : Finset (Fin n), if i ∈ T then mask η T * F T.card else 0) =
      η * binAvg (n-1) η (fun k => F (k+1)) := by
  unfold mask binAvg
  rw [sum_containing i (fun k => η^k * (1-η)^(n-k) * F k), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ, show n-(k+1) = n-1-k by omega]
  ring

theorem mask_marginal (η : ℝ) (i : Fin n) :
    (∑ T : Finset (Fin n), if i ∈ T then mask η T else 0) = η := by
  simpa only [mul_one, binAvg_one] using mask_size η i (fun _ => 1)

theorem mask_slicing (η : ℝ) (S : Finset (Fin n)) (f : Cube n → ℝ) :
    (∑ T, mask η T * 𝔼 z, cost S (slice T z f)) = η * cost S f :=
  weighted_slicing S f (mask η) η (fun i _ => mask_marginal η i)

theorem normalized_slicing (η : ℝ) (f : Cube n → ℝ) :
    (∑ T, mask η T * 𝔼 z, AS (slice T z f) / Real.sqrt T.card) =
      η * AS f * binAvg (n-1) η (fun k => 1 / Real.sqrt (k+1 : ℕ)) := by
  let F (k : ℕ) := 1 / Real.sqrt k
  have h := weighted_slicing univ f (fun T => mask η T * F T.card)
    (η * binAvg (n-1) η (fun k => F (k+1))) (fun i _ => mask_size η i F)
  rw [mul_right_comm η (AS f)]
  unfold AS
  apply Eq.trans _ h
  refine sum_congr rfl fun T _ => ?_
  rw [← expect_div]
  unfold F
  ring

end
end Sharp
