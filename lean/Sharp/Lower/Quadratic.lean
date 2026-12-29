import Sharp.Lower.Symmetric

/-! The example with two sign changes adjacent to the middle layer. -/
namespace Sharp
open Finset
noncomputable section

theorem quadratic_witness (m : ℕ) (x : Cube (2*(m+1))) :
    MvPolynomial.eval (coord x) (witness (2*(m+1)) 2 m) =
      (∑ i, coord x i) ^ 2 - 1 := by
  rw [witness_eval, sum_coord, layer]
  simp only [prod_range_succ, prod_range_zero]
  push_cast
  ring

theorem quadratic_boundaries (m j : ℕ) :
    changes (sgn (layer 2 m j)) (sgn (layer 2 m (j+1))) =
      if j = m ∨ j = m+1 then 1 else 0 := by
  rw [changes_layer]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero]
  split_ifs <;> first | norm_num; done | omega

theorem quadratic_distance {n : ℕ} (z : ℝ) :
    |(z^2-1)/n - (z / Real.sqrt n)^2| = 1/(n:ℝ) ∧
      sgn ((z / Real.sqrt n)^2) = 1 := by
  constructor
  · rw [div_pow, Real.sq_sqrt (by positivity), ← sub_div, sub_right_comm, sub_self, zero_sub,
      neg_div, abs_neg, abs_of_nonneg (by positivity)]
  · exact if_pos (sq_nonneg _)

#print axioms quadratic_witness
#print axioms quadratic_boundaries
#print axioms quadratic_distance
end
end Sharp
