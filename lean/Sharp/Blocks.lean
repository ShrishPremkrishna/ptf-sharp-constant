import Sharp.Restriction

/-! Balanced blocks for the large-mean induction. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n d B : ℕ}

def block (σ : Fin n → Fin B) (j : Fin B) := univ.filter (fun i => σ i = j)

lemma balanced_blocks (hB : 0 < B) (hn : B ≤ n) :
    ∃ σ : Fin n → Fin B, ∀ j, B * (block σ j).card ≤ 2*n := by
  let σ (i : Fin n) : Fin B := ⟨i.val % B, Nat.mod_lt i.val hB⟩
  refine ⟨σ, fun j => ?_⟩
  have hcard : (block σ j).card ≤ (range (n/B+1)).card := by
    refine card_le_card_of_injOn (fun i : Fin n => i.val / B) ?_ ?_
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
    · intro i hi k hk h
      have e : σ i = σ k := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
      have em : i.val % B = k.val % B := congrArg Fin.val e
      change i.val / B = k.val / B at h
      apply Fin.ext
      calc
        _ = i.val % B + B * (i.val / B) := (Nat.mod_add_div _ _).symm
        _ = k.val % B + B * (k.val / B) := by rw [em, h]
        _ = _ := Nat.mod_add_div _ _
  rw [card_range] at hcard
  apply (Nat.mul_le_mul_left B hcard).trans
  rw [Nat.mul_add, Nat.mul_one, two_mul]
  exact Nat.add_le_add (Nat.mul_div_le _ _) hn

lemma sum_block_cost (σ : Fin n → Fin B) (f : Cube n → ℝ) :
    ∑ j, cost (block σ j) f = AS f :=
  sum_fiberwise univ σ (influence f)

lemma sum_restricted_cost (σ : Fin n → Fin B) (f : Cube n → ℝ) :
    (∑ j, 𝔼 z, AS (restrict (block σ j) z f)) = AS f := by
  simp only [as_restrict, expect_cost_slice, inter_self, sum_block_cost]

lemma sum_block_variance (σ : Fin n → Fin B) {q : Cube n → ℝ} (hq : HasDegree d q) :
    (∑ j, 𝔼 z, variance (slice (block σ j) z q)) ≤ d * variance q := by
  simp only [expect_variance_slice]
  rw [sum_comm, variance_fourier, mul_sum]
  refine sum_le_sum fun J _ => ?_
  by_cases hJ : J = ∅
  · simp [hJ]
  rw [if_neg hJ]
  by_cases hd : d < J.card
  · simp [hq.coeff_zero hd]
  have hh (j : Fin B) : ¬ Disjoint J (block σ j) ↔ j ∈ J.image σ := by
    simp [not_disjoint_iff, block]
  calc
    _ = ∑ j : Fin B, if j ∈ J.image σ then coeff q J ^ 2 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [← hh, ite_not]
    _ = ((J.image σ).card : ℝ) * coeff q J ^ 2 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le.trans (le_of_not_gt hd))
      (sq_nonneg _)

lemma sum_block_mean_error (σ : Fin n → Fin B) (q : Cube n → ℝ) :
    (∑ j, 𝔼 z, (mean q - mean (slice (block σ j) z q))^2) ≤ B * variance q := by
  simpa using sum_le_sum (s := univ) (fun j _ => expect_mean_error (block σ j) q)

end
end Sharp
