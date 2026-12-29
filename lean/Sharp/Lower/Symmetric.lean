import Sharp.Lower.Layers

/-! The exact average sensitivity of the symmetric example, for every `n`, `d` and first
boundary `m`. The central choice `m = (n - d) / 2` gives the `d` middle boundaries. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem layer_mul_pos (d m h : ℕ) (hh : ∀ k < d, h ≠ m + k) :
    0 < layer d m h * layer d m (h + 1) := by
  unfold layer
  rw [← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  push_cast
  rcases lt_or_gt_of_ne (hh j (mem_range.1 hj)) with h1 | h1
  · have : (h:ℝ) + 1 ≤ m + j := by exact_mod_cast h1
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have : (m:ℝ) + j + 1 ≤ h := by exact_mod_cast h1
    exact mul_pos (by linarith) (by linarith)

theorem sgn_eq {a b : ℝ} (h : 0 < a * b) : sgn a = sgn b := by
  unfold sgn
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1.le, if_pos h2.le]
  · rw [if_neg h1.not_ge, if_neg h2.not_ge]

/-- The sign changes between the layers `h` and `h + 1` exactly at the `d` chosen boundaries. -/
theorem changes_layer (d m h : ℕ) : changes (sgn (layer d m h)) (sgn (layer d m (h + 1))) =
    ∑ k ∈ range d, if h = m + k then 1 else 0 := by
  by_cases hh : ∃ k < d, h = m + k
  · obtain ⟨k, hk, rfl⟩ := hh
    rw [sum_eq_single_of_mem k (mem_range.2 hk) (fun j _ hj => if_neg (by omega)), if_pos rfl]
    exact if_neg (sgn_ne (layer_mul_neg d m k hk))
  · push Not at hh
    rw [sum_eq_zero fun k hk => if_neg (hh k (mem_range.1 hk))]
    exact if_pos (sgn_eq (layer_mul_pos d m h hh))

theorem changes_comm (a b : ℝ) : changes a b = changes b a := by
  unfold changes; simp only [eq_comm]

/-- Equality in `pointwise`. -/
theorem pointwise_eq (d m : ℕ) (x : Cube n) :
    ∑ i, changes (threshold (witness n d m) x) (threshold (witness n d m) (flip i x)) =
      (∑ k ∈ range d, if wt x = m + k then ((n:ℝ) - wt x) else 0) +
        (∑ k ∈ range d, if wt x = m + k + 1 then (wt x : ℝ) else 0) := by
  have hi : ∀ i, changes (threshold (witness n d m) x) (threshold (witness n d m) (flip i x)) =
      (∑ k ∈ range d, if wt x = m + k then (1:ℝ) else 0) * (if x i = false then 1 else 0) +
        (∑ k ∈ range d, if wt x = m + k + 1 then (1:ℝ) else 0) * (if x i = true then 1 else 0) := by
    intro i
    unfold threshold
    rw [witness_eval, witness_eval]
    cases h : x i
    · rw [wt_flip_false x i h, changes_layer]; simp
    · have hf := wt_flip_true x i h
      rw [changes_comm, ← hf, changes_layer]; simp
  simp_rw [hi]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, card_false, card_true, sum_mul, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

/-- The bound `as_witness` is an equality, for all `n`, `d` and `m`. -/
theorem as_witness_eq (n d m : ℕ) : AS (threshold (witness n d m)) =
    ∑ k ∈ range d, ((n.choose (m + k) : ℝ) / 2 ^ n * (n - (m + k : ℕ)) +
      (n.choose (m + k + 1) : ℝ) / 2 ^ n * (m + k + 1 : ℕ)) := by
  unfold AS cost influence
  rw [← expect_sum_comm]
  simp_rw [pointwise_eq]
  rw [expect_add_distrib, expect_sum_comm, expect_sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [expect_layer n (m + k) fun j => (n:ℝ) - j, expect_layer n (m + k + 1) fun j => (j:ℝ)]

/-- The two directions of a boundary have equal weight. -/
theorem boundary_weight (n j : ℕ) : (n.choose j : ℝ) / 2 ^ n * (n - j) +
    (n.choose (j + 1) : ℝ) / 2 ^ n * (j + 1 : ℕ) = n * (n - 1).choose j / 2 ^ (n - 1) := by
  rcases n with _ | n
  · rcases j with _ | j <;> simp
  have h1 : ((n + 1 : ℕ) : ℝ) * n.choose j = (n + 1).choose (j + 1) * (j + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have h2 : ((n + 1).choose (j + 1) : ℝ) * (j + 1 : ℕ) =
      (n + 1).choose j * ((n + 1 : ℕ) - j) := by
    rcases le_or_gt j (n + 1) with h | h
    · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq (n + 1) j
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, div_mul_eq_mul_div, ← h2, ← h1, pow_succ]
  field_simp; ring

/-- Closed form with an arbitrary first boundary. -/
theorem as_witness_binomial (n d m : ℕ) : AS (threshold (witness n d m)) =
    n * (∑ k ∈ range d, ((n - 1).choose (m + k) : ℝ)) / 2 ^ (n - 1) := by
  rw [as_witness_eq, mul_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun k _ => (boundary_weight n (m + k)).trans (div_eq_mul_inv _ _)

/-- The `d` central boundaries. -/
theorem as_witness_central (n d : ℕ) : AS (threshold (witness n d ((n - d) / 2))) =
    n * (∑ k ∈ range d, ((n - 1).choose ((n - d) / 2 + k) : ℝ)) / 2 ^ (n - 1) :=
  as_witness_binomial n d _

#print axioms as_witness_eq
#print axioms as_witness_binomial
#print axioms as_witness_central
end
end Sharp
