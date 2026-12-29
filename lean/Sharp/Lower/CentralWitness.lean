import Sharp.Lower.Symmetric
import Sharp.Lower.Central

/-! Asymptotics for the symmetric example with first boundary ⌊(n−d)/2⌋. -/
namespace Sharp
open Finset Filter Topology Real
noncomputable section

/-- A bounded distance from the middle suffices, with either parity and either sign. -/
theorem central_bounded (j : ℕ → ℕ) (B : ℕ)
    (hj : ∀ᶠ n : ℕ in atTop, j n ≤ n ∧ n / 2 ≤ j n + B ∧ j n ≤ n / 2 + B) :
    Tendsto (fun n : ℕ => (n.choose (j n) : ℝ) / 2 ^ n * √n) atTop (𝓝 √(2/π)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (B+2),
      dist ((n.choose (n/2 + k) : ℝ) / 2 ^ n * √n) √(2/π) < ε :=
    (eventually_all_finset _).mpr fun k _ => Metric.tendsto_nhds.mp (central_tendsto k) ε hε
  filter_upwards [h,hj] with n hn hjn
  rcases le_or_gt (n/2) (j n) with hle|hlt
  · simpa only [Nat.add_sub_of_le hle] using
      hn (j n - n/2) (mem_range.mpr (by omega))
  · have hle : n/2 ≤ n - j n := by omega
    simpa only [Nat.add_sub_of_le hle, Nat.choose_symm hjn.1] using
      hn (n - j n - n/2) (mem_range.mpr (by omega))

theorem central_boundary_tendsto (d k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((n-1).choose ((n-d)/2+k):ℝ) / 2^(n-1) / √n)
      atTop (𝓝 √(2/π)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := central_bounded (fun n => (n+1-d)/2+k) (d+k+1)
    (by filter_upwards [eventually_ge_atTop (2*k+2)] with n hn; omega)
  have hr : Tendsto (fun n : ℕ => √(1 + 1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (const_ratio 1)).sqrt
  have hw := h.mul hr
  rw [mul_one] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show 1 + 1/(n:ℝ) = ((n:ℝ)+1)/n by field_simp, Real.sqrt_div (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem central_witness_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => AS (threshold (witness n d ((n-d)/2))) / √n)
      atTop (𝓝 (d * √(2/π))) := by
  have h := tendsto_finsetSum (range d) fun k _ => central_boundary_tendsto d k
  rw [sum_const, card_range, nsmul_eq_mul] at h
  simpa only [as_witness_central, mul_sum, sum_div] using h

#print axioms central_boundary_tendsto
#print axioms central_witness_tendsto
end
end Sharp
