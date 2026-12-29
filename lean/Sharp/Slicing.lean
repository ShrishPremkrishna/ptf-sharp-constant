import Sharp.Statement

/-! Restrictions are functions on the ambient cube, independent of all fixed bits.
This convention also handles the empty free set. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def splice (T : Finset (Fin n)) (z y : Cube n) : Cube n :=
  fun i => if i ∈ T then y i else z i

def slice (T : Finset (Fin n)) (z : Cube n) (f : Cube n → ℝ) : Cube n → ℝ :=
  fun y => f (splice T z y)

def shuffle (T : Finset (Fin n)) : Equiv.Perm (Cube n × Cube n) :=
  Function.Involutive.toPerm (fun p => (splice T p.1 p.2, splice T p.2 p.1)) (by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [splice, hi])

theorem expect_splice (T : Finset (Fin n)) (f : Cube n → ℝ) :
    (𝔼 z, 𝔼 y, f (splice T z y)) = 𝔼 x, f x := by
  have h := Fintype.expect_equiv (shuffle T)
    (fun p => f (splice T p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

theorem splice_flip_of_mem {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T)
    (z y : Cube n) : splice T z (flip i y) = flip i (splice T z y) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [splice, flip, hi]
  · simp [splice, flip, Function.update_of_ne h]

theorem splice_flip_of_notMem {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T)
    (z y : Cube n) : splice T z (flip i y) = splice T z y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [splice, hi]
  · simp [splice, flip, Function.update_of_ne h]

theorem expect_influence_slice (T : Finset (Fin n)) (f : Cube n → ℝ) (i : Fin n) :
    (𝔼 z, influence (slice T z f) i) = if i ∈ T then influence f i else 0 := by
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    simpa only [influence, slice, splice_flip_of_mem hi] using
      expect_splice T (fun x => changes (f x) (f (flip i x)))
  · simp [influence, slice, splice_flip_of_notMem hi, changes, hi]

theorem expect_cost_slice (S T : Finset (Fin n)) (f : Cube n → ℝ) :
    (𝔼 z, cost S (slice T z f)) = cost (S ∩ T) f := by
  unfold cost
  rw [expect_sum_comm]
  simp only [expect_influence_slice, ← sum_filter, filter_mem_eq_inter]

/-- The mask law only needs equal inclusion weights. These weights may already
include a factor depending on the mask size. -/
theorem weighted_slicing (S : Finset (Fin n)) (f : Cube n → ℝ)
    (w : Finset (Fin n) → ℝ) (η : ℝ)
    (h : ∀ i ∈ S, ∑ T : Finset (Fin n), (if i ∈ T then w T else 0) = η) :
    (∑ T, w T * 𝔼 z, cost S (slice T z f)) = η * cost S f := by
  simp only [cost, expect_sum_comm, expect_influence_slice, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← h i hi, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  by_cases hit : i ∈ T <;> simp [hit]

end
end Sharp
