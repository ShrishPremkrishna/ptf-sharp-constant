import Sharp.Exchange
import Sharp.Slicing

/-! §3.6. Integrate out the random mask first, leaving a weight on each
oriented edge. Only symmetry on the edge and membership in [0,1] are needed. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

structure EdgeWeight (n : ℕ) where
  w : Fin n → Cube n → ℝ
  nonneg : ∀ i x, 0 ≤ w i x
  le_one : ∀ i x, w i x ≤ 1
  symm : ∀ i x, w i (flip i x) = w i x

namespace EdgeWeight

def localCost (W : EdgeWeight n) (S : Finset (Fin n)) (f : Cube n → ℝ) : ℝ :=
  ∑ i ∈ S, 𝔼 x, W.w i x * changes (f x) (f (flip i x))

def correlation (W : EdgeWeight n) (S : Finset (Fin n)) (f e : Cube n → ℝ) : ℝ :=
  𝔼 x, f x * e x * ∑ i ∈ S, W.w i x * coord x i

lemma localCost_le (W : EdgeWeight n) (S : Finset (Fin n)) (f : Cube n → ℝ) :
    W.localCost S f ≤ cost S f := by
  refine sum_le_sum fun i _ => expect_le_expect fun x _ => ?_
  apply mul_le_of_le_one_left _ (W.le_one i x)
  unfold changes
  split <;> norm_num

lemma localCost_nonneg (W : EdgeWeight n) (S : Finset (Fin n)) (f : Cube n → ℝ) :
    0 ≤ W.localCost S f := by
  refine sum_nonneg fun i _ => expect_nonneg fun x _ => mul_nonneg (W.nonneg i x) ?_
  unfold changes
  split <;> norm_num

lemma edge (W : EdgeWeight n) (q e : Cube n → ℝ) (he : ∀ x, e x = 1 ∨ e x = -1)
    (i : Fin n) :
    (𝔼 x, W.w i x * changes (signFn q x) (signFn q (flip i x))) ≤
      (𝔼 x, signFn q x * e x * (W.w i x * coord x i)) +
      (𝔼 x, W.w i x * changes (e x) (e (flip i x))) +
      2 * 𝔼 x, mismatch q e i x := by
  let g (x : Cube n) := signFn q x * e x * (W.w i x * coord x i)
  rw [← edge_average i g, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have hm : 0 ≤ mismatch q e i x := by unfold mismatch; split <;> norm_num
  have h := mul_le_mul_of_nonneg_left (edge_pointwise q e he i x) (W.nonneg i x)
  have hm' := mul_le_of_le_one_left hm (W.le_one i x)
  dsimp only [g]
  rw [W.symm]
  linarith only [h, hm']

theorem local_edge_bound (W : EdgeWeight n) (q e : Cube n → ℝ)
    (he : ∀ x, e x = 1 ∨ e x = -1) (S : Finset (Fin n)) :
    W.localCost S (signFn q) ≤ W.correlation S (signFn q) e +
      W.localCost S e + 2 * ∑ i ∈ S, 𝔼 x, mismatch q e i x := by
  simp only [correlation, localCost, mul_sum, expect_sum_comm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => W.edge q e he i

/-- No assumption that the pivot k is a retained coordinate. -/
theorem pivot_bound (W : EdgeWeight n) (q : Cube n → ℝ) (k : Fin n)
    (S C : Finset (Fin n)) :
    W.localCost (S ∩ C) (signFn q) ≤
      W.correlation (S ∩ C) (signFn q) (signFn (slope q k)) +
      W.localCost (S ∩ C) (signFn (slope q k)) +
      2 * ∑ i ∈ C, 𝔼 x, mismatch q (signFn (slope q k)) i x := by
  refine (W.local_edge_bound q (signFn (slope q k)) (fun _ => sgn_cases _) _).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => expect_nonneg fun _ _ => ?_
  unfold mismatch
  split <;> norm_num

/-- Normalized mask probabilities may sum to more than one. The inclusion
weight is one for each coordinate. A gate depends only on the fixed signs. -/
def ofMask (w : Finset (Fin n) → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hinc : ∀ i, ∑ T : Finset (Fin n), (if i ∈ T then w T else 0) = 1)
    (gate : Finset (Fin n) → Cube n → ℝ)
    (hg : ∀ T x, gate T x ∈ Set.Icc (0:ℝ) 1)
    (hfixed : ∀ T z y, gate T (splice T z y) = gate T z) : EdgeWeight n where
  w i x := ∑ T, if i ∈ T then w T * gate T x else 0
  nonneg i x := sum_nonneg fun T _ => by
    split
    · exact mul_nonneg (hw T) (hg T x).1
    · exact le_rfl
  le_one i x := by
    rw [← hinc i]
    refine sum_le_sum fun T _ => ?_
    split
    · exact mul_le_of_le_one_right (hw T) (hg T x).2
    · exact le_rfl
  symm i x := by
    refine sum_congr rfl fun T _ => ?_
    split
    · rename_i hi
      have h : splice T x (flip i x) = flip i x := by
        rw [splice_flip_of_mem hi]
        congr 1
        funext j
        simp [splice]
      rw [← h, hfixed]
    · rfl

theorem ofMask_cost (w : Finset (Fin n) → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hinc : ∀ i, ∑ T : Finset (Fin n), (if i ∈ T then w T else 0) = 1)
    (gate : Finset (Fin n) → Cube n → ℝ)
    (hg : ∀ T x, gate T x ∈ Set.Icc (0:ℝ) 1)
    (hfixed : ∀ T z y, gate T (splice T z y) = gate T z)
    (S : Finset (Fin n)) (f : Cube n → ℝ) :
    (ofMask w hw hinc gate hg hfixed).localCost S f =
      ∑ T, w T * 𝔼 z, gate T z * cost (S ∩ T) (slice T z f) := by
  simp only [localCost, ofMask, sum_mul, expect_sum_comm, cost, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · simp only [if_pos hi, mul_assoc, ← mul_expect]
    congr 1
    simpa only [influence, hfixed, slice, splice_flip_of_mem hi, mul_expect] using
      (expect_splice T (fun x => gate T x * changes (f x) (f (flip i x)))).symm
  · simp [hi]

end EdgeWeight
end
end Sharp
