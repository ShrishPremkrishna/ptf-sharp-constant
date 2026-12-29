import Sharp.Statement
import Mathlib.Data.Fintype.Powerset

/-! The symmetric example: its polynomial changes sign between `d` consecutive
pairs of Hamming layers. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Number of coordinates equal to one. -/
def wt (x : Cube n) : ℕ := (univ.filter fun i => x i = true).card

theorem sum_coord (x : Cube n) : ∑ i, coord x i = 2 * wt x - n := by
  have h : ∀ i, coord x i = 2 * (if x i = true then 1 else 0) - 1 := by
    intro i; unfold coord; split_ifs <;> norm_num
  simp_rw [h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp [wt]

/-- The product of `d` affine factors separating layers `m+k` and `m+k+1`. -/
def witness (n d m : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ k ∈ range d, (∑ i, MvPolynomial.X i + MvPolynomial.C (n - 2 * m - 2 * k - 1 : ℝ))

theorem witness_degree (n d m : ℕ) : (witness n d m).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((sum_le_card_nsmul _ _ 1 ?_).trans (by simp))
  intro k _
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ((MvPolynomial.totalDegree_C _).trans_le (by simp)))
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_X i).le

/-- Value of the witness on the layer `h`. -/
def layer (d m h : ℕ) : ℝ := ∏ k ∈ range d, (2 * h - 2 * m - 2 * k - 1 : ℝ)

theorem witness_eval (d m : ℕ) (x : Cube n) :
    MvPolynomial.eval (coord x) (witness n d m) = layer d m (wt x) := by
  unfold witness layer
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [map_add, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, sum_coord]
  ring

theorem layer_mul_neg (d m k : ℕ) (hk : k < d) : layer d m (m + k) * layer d m (m + k + 1) < 0 := by
  unfold layer
  rw [← prod_mul_distrib, ← mul_prod_erase _ _ (mem_range.2 hk)]
  refine mul_neg_of_neg_of_pos (by push_cast; nlinarith) (prod_pos fun j hj => ?_)
  have hne : j ≠ k := (mem_erase.1 hj).1
  push_cast
  rcases lt_or_gt_of_ne hne with h | h
  · have : (j:ℝ) + 1 ≤ k := by exact_mod_cast h
    exact mul_pos (by linarith) (by linarith)
  · have : (k:ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem sgn_ne {a b : ℝ} (h : a * b < 0) : sgn a ≠ sgn b := by
  unfold sgn
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1.le, if_neg h2.not_ge]; norm_num
  · rw [if_neg h1.not_ge, if_pos h2.le]; norm_num

theorem wt_flip_false (x : Cube n) (i : Fin n) (h : x i = false) : wt (flip i x) = wt x + 1 := by
  unfold wt
  rw [← card_insert_of_notMem (s := univ.filter fun i => x i = true) (a := i) (by simp [h])]
  congr 1; ext j
  by_cases hj : j = i
  · subst hj; simp [flip, h]
  · simp only [mem_filter, mem_univ, true_and, mem_insert, hj, false_or]
    rw [flip, Function.update_of_ne hj]

theorem wt_flip_true (x : Cube n) (i : Fin n) (h : x i = true) : wt (flip i x) + 1 = wt x := by
  have h1 := wt_flip_false (flip i x) i (by simp [flip, h])
  have h2 : flip i (flip i x) = x := by
    ext j; by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, hj]
  rw [h2] at h1; exact h1.symm

theorem card_true (x : Cube n) : (∑ i, if x i = true then (1:ℝ) else 0) = wt x := by
  simp [wt, sum_boole]

theorem card_false (x : Cube n) : (∑ i, if x i = false then (1:ℝ) else 0) = n - wt x := by
  have h : ∀ i, (if x i = false then (1:ℝ) else 0) = 1 - if x i = true then 1 else 0 := by
    intro i; cases x i <;> simp
  simp_rw [h, sum_sub_distrib, card_true]; simp

/-- Edges leaving `x` upwards and downwards through a sign change. -/
theorem pointwise (d m : ℕ) (x : Cube n) :
    (∑ k ∈ range d, if wt x = m + k then ((n:ℝ) - wt x) else 0) +
      (∑ k ∈ range d, if wt x = m + k + 1 then (wt x : ℝ) else 0) ≤
    ∑ i, changes (threshold (witness n d m) x) (threshold (witness n d m) (flip i x)) := by
  have hnn : ∀ a b, 0 ≤ changes a b := fun a b => by unfold changes; split_ifs <;> norm_num
  have hch : ∀ a b, sgn a ≠ sgn b → changes (sgn a) (sgn b) = 1 := fun a b h => if_neg h
  have h1 : (∑ k ∈ range d, if wt x = m + k then ((n:ℝ) - wt x) else 0) ≤
      ∑ i, if x i = false then
        changes (threshold (witness n d m) x) (threshold (witness n d m) (flip i x)) else 0 := by
    by_cases h : ∃ k ∈ range d, wt x = m + k
    · obtain ⟨k, hk, hw⟩ := h
      rw [sum_eq_single_of_mem k hk (fun j _ hj => if_neg (by omega)), if_pos hw, ← card_false]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · unfold threshold
        rw [witness_eval, witness_eval, wt_flip_false x i hi, hw,
          hch _ _ (sgn_ne (layer_mul_neg d m k (mem_range.1 hk)))]
      · exact le_rfl
    · push Not at h
      rw [sum_eq_zero fun k hk => if_neg (h k hk)]
      exact sum_nonneg fun i _ => by split_ifs <;> simp [hnn]
  have h2 : (∑ k ∈ range d, if wt x = m + k + 1 then (wt x : ℝ) else 0) ≤
      ∑ i, if x i = true then
        changes (threshold (witness n d m) x) (threshold (witness n d m) (flip i x)) else 0 := by
    by_cases h : ∃ k ∈ range d, wt x = m + k + 1
    · obtain ⟨k, hk, hw⟩ := h
      rw [sum_eq_single_of_mem k hk (fun j _ hj => if_neg (by omega)), if_pos hw, ← card_true]
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · have hf := wt_flip_true x i hi
        unfold threshold
        rw [witness_eval, witness_eval, hw, show wt (flip i x) = m + k by omega,
          hch _ _ (sgn_ne (layer_mul_neg d m k (mem_range.1 hk))).symm]
      · exact le_rfl
    · push Not at h
      rw [sum_eq_zero fun k hk => if_neg (h k hk)]
      exact sum_nonneg fun i _ => by split_ifs <;> simp [hnn]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp

theorem card_wt (n j : ℕ) : (univ.filter fun x : Cube n => wt x = j).card = n.choose j := by
  rw [← card_fin n, ← card_powersetCard, card_fin]
  refine card_bij' (fun x _ => univ.filter fun i => x i = true) (fun s _ i => decide (i ∈ s))
    ?_ ?_ ?_ ?_
  · intro x hx; exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩
  · intro s hs; exact mem_filter.2 ⟨mem_univ _, by simpa [wt] using (mem_powersetCard.1 hs).2⟩
  · intro x _; ext i; simp
  · intro s _; ext i; simp

theorem expect_layer (n j : ℕ) (g : ℕ → ℝ) :
    (𝔼 x : Cube n, if wt x = j then g (wt x) else 0) = n.choose j / 2 ^ n * g j := by
  have h : ∀ x : Cube n, (if wt x = j then g (wt x) else 0) = if wt x = j then g j else 0 := by
    intro x; split_ifs with h <;> simp [h]
  simp_rw [h, Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, card_wt]
  simp [Cube]; ring

theorem as_witness (n d m : ℕ) :
    ∑ k ∈ range d, ((n.choose (m + k) : ℝ) / 2 ^ n * (n - (m + k : ℕ)) +
      (n.choose (m + k + 1) : ℝ) / 2 ^ n * (m + k + 1 : ℕ)) ≤ AS (threshold (witness n d m)) := by
  unfold AS cost influence
  rw [← expect_sum_comm]
  refine le_trans (le_of_eq ?_) (expect_le_expect fun x _ => pointwise d m x)
  rw [expect_add_distrib, expect_sum_comm, expect_sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [expect_layer n (m + k) fun j => (n:ℝ) - j, expect_layer n (m + k + 1) fun j => (j:ℝ)]

#print axioms as_witness
end
end Sharp
