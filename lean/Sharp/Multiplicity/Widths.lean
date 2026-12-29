import Sharp.Multiplicity.Charge
import Sharp.Multiplicity.Window

/-! A single width works for every label, independently of the ambient
dimension. Taking σ=b³, ν=b⁶ ensures the sum of mismatch costs vanishes. -/
namespace Sharp.Multiplicity
open Finset Filter Topology Real
noncomputable section

lemma widths {b : ℝ} (hb : 0 < b) (hb' : b < 1/2) :
    0 < b^3 ∧ b^3 < 1/2 ∧ 0 < b^6 ∧
    √((width b (b^3):ℝ) * b^6) ≤ 2*b ∧ b^3 * √(width b (b^3):ℝ) ≤ 2*b := by
  have h1 : b ≤ 1 := by linarith
  have h4 : b^4 ≤ 1 := pow_le_one₀ hb.le h1
  have h3 : b^3 < 1/2 := by
    calc
      _ = b^2 * b := by ring
      _ ≤ 1*b := mul_le_mul_of_nonneg_right (pow_le_one₀ hb.le h1) hb.le
      _ < _ := by linarith
  have hw : (width b (b^3):ℝ) * b^4 ≤ 2 := by
    unfold width
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h := mul_le_mul_of_nonneg_right
      (Nat.floor_le (by positivity : 0 ≤ 1/b/b^3)) (by positivity : 0 ≤ b^4)
    rw [show 1/b/b^3 * b^4 = 1 by field_simp] at h
    linarith
  have he : (width b (b^3):ℝ) * b^6 ≤ (2*b)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg b), sq_nonneg b]
  refine ⟨by positivity, h3, by positivity, sqrt_le_iff.mpr ⟨by positivity,he⟩, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← pow_mul, mul_comm]
  exact he

variable {n : ℕ → ℕ} {d : ℕ} {h : Polynomial ℝ} {a : Weights n} {q : Family n}

lemma Inputs.max_seq (ha : Inputs d h a q) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ v i, a v i ≤ τ v := by
  have hne (v : ℕ) : (univ : Finset (Fin (n v))).Nonempty := by
    by_contra hn
    have he := ha.unit v
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
    exact zero_ne_one he
  choose k _ hk using fun v => exists_max_image univ (a v) (hne v)
  refine ⟨fun v => a v (k v), tendsto_order.mpr ⟨?_,?_⟩, fun v i => hk v i (mem_univ _)⟩
  · intro r hr
    exact Eventually.of_forall fun v => hr.trans_le (ha.nonneg v _)
  · intro r hr
    filter_upwards [ha.small (r/2) (half_pos hr)] with v hv
    exact (hv _).trans_lt (half_lt_self hr)

lemma small_width {d : ℕ} (hd : 1 ≤ d) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧
      ((A+1) + 3*coarseConstant d + 8*(B+1)) * b ≤ ε := by
  let K := (A+1) + 3*coarseConstant d + 8*(B+1)
  have hK : 0 < K := by unfold K; linarith [coarseConstant_ge_one hd]
  refine ⟨min (1/4) (ε/K), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  change K * _ ≤ ε
  rw [mul_comm]
  exact (le_div_iff₀ hK).mp (min_le_right _ _)

end
end Sharp.Multiplicity
