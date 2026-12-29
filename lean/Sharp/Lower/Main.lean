import Sharp.Lower.Statements
import Sharp.Lower.Central
import Sharp.Lower.Layers

/-! The lower half of the target, at every fixed degree. -/
namespace Sharp
open Filter Topology Finset
noncomputable section

theorem shifted_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (((n / 2 + k : ℕ):ℝ)) / n) atTop (𝓝 (1 / 2)) := by
  have h := half_ratio.add (const_ratio k)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  push_cast; ring

theorem layers_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => (∑ k ∈ range d,
      ((n.choose (n / 2 + k) : ℝ) / 2 ^ n * (n - (n / 2 + k : ℕ)) +
        (n.choose (n / 2 + k + 1) : ℝ) / 2 ^ n * (n / 2 + k + 1 : ℕ))) / √n)
      atTop (𝓝 (d * √(2 / Real.pi))) := by
  have h : ∀ k ∈ range d, Tendsto (fun n : ℕ =>
      (n.choose (n / 2 + k) : ℝ) / 2 ^ n * √n * (1 - ((n / 2 + k : ℕ):ℝ) / n) +
        (n.choose (n / 2 + (k + 1)) : ℝ) / 2 ^ n * √n * (((n / 2 + (k + 1) : ℕ):ℝ) / n))
      atTop (𝓝 √(2 / Real.pi)) := by
    intro k _
    have := ((central_tendsto k).mul ((tendsto_const_nhds (x := (1:ℝ))).sub (shifted_ratio k))).add
      ((central_tendsto (k + 1)).mul (shifted_ratio (k + 1)))
    convert this using 2
    ring
  have h' := tendsto_finsetSum _ h
  rw [sum_const, card_range, nsmul_eq_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : √(n:ℝ) ≠ 0 := by positivity
  have e : ∀ c y : ℝ, c * √n * (y / n) = c * y / √n := by
    intro c y
    field_simp
    rw [Real.sq_sqrt hn'.le]; ring
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [show 1 - ((n / 2 + k : ℕ):ℝ) / n = (n - ((n / 2 + k : ℕ):ℝ)) / n by field_simp, e, e,
    add_div, add_assoc]

theorem lower_bound (d : ℕ) : LowerBound d := by
  intro ε hε
  have h := (layers_tendsto d).eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [h, eventually_gt_atTop 0] with n h hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact ⟨witness n d (n / 2), witness_degree _ _ _,
    ((lt_div_iff₀ hs).1 h).le.trans (as_witness n d (n / 2))⟩

#print axioms lower_bound
end
end Sharp
