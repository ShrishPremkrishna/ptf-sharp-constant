import Sharp.Local
import Sharp.Projection

/-! Simultaneous pivot selection in §3.6, including the case where one or
both of the averages being controlled are zero. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section

lemma simultaneous_choice {ι : Type*} {C : Finset ι} (hC : C.Nonempty)
    (f g : ι → ℝ) (hf : ∀ i ∈ C, 0 ≤ f i) (hg : ∀ i ∈ C, 0 ≤ g i) :
    ∃ i ∈ C, f i ≤ 2 * (𝔼 j ∈ C, f j) ∧ g i ≤ 2 * (𝔼 j ∈ C, g j) := by
  have normed (r : ι → ℝ) : (𝔼 i ∈ C, r i / (𝔼 j ∈ C, r j)) ≤ 1 := by
    rw [← expect_div]
    by_cases hr : (𝔼 j ∈ C, r j) = 0
    · simp [hr]
    · rw [div_self hr]
  have htot : (𝔼 i ∈ C, (f i / (𝔼 j ∈ C, f j) + g i / (𝔼 j ∈ C, g j))) ≤ 2 := by
    rw [expect_add_distrib]
    linarith [normed f, normed g]
  obtain ⟨i, hi, h⟩ := exists_le_of_expect_le hC htot
  have aux (r : ι → ℝ) (hr : ∀ j ∈ C, 0 ≤ r j) (h' : r i / (𝔼 j ∈ C, r j) ≤ 2) :
      r i ≤ 2 * (𝔼 j ∈ C, r j) := by
    rcases (expect_nonneg hr).eq_or_lt with h0 | hp
    · have hz := (expect_eq_zero_iff_of_nonneg hr).mp h0.symm i hi
      rw [hz, ← h0, mul_zero]
    · exact (div_le_iff₀ hp).mp h'
  exact ⟨i,hi, aux f hf ((le_add_of_nonneg_right
    (div_nonneg (hg i hi) (expect_nonneg hg))).trans h),
    aux g hg ((le_add_of_nonneg_left (div_nonneg (hf i hi) (expect_nonneg hf))).trans h)⟩

variable {n : ℕ}

def classMismatch (C : Finset (Fin n)) (q : Cube n → ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ C, 𝔼 x, mismatch q (signFn (slope q k)) i x

def slopeError (q target : Cube n → ℝ) (b : Fin n → ℝ) (k : Fin n) : ℝ :=
  𝔼 x, (slope q k x / b k - target x)^2

theorem pivot_exists (q target : Cube n → ℝ) (b : Fin n → ℝ)
    {C : Finset (Fin n)} (hC : C.Nonempty) :
    ∃ k ∈ C, slopeError q target b k ≤ 2 * (𝔼 i ∈ C, slopeError q target b i) ∧
      classMismatch C q k ≤ 2 * (𝔼 i ∈ C, classMismatch C q i) := by
  refine simultaneous_choice hC _ _ (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) ?_
  intro i _
  refine sum_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
  unfold mismatch
  split <;> norm_num

theorem pivot_local (q target : Cube n → ℝ) (b : Fin n → ℝ)
    {C : Finset (Fin n)} (hC : C.Nonempty) (hb : ∀ k ∈ C, 0 < b k) :
    ∃ k ∈ C, slopeError q target b k ≤ 2 * (𝔼 i ∈ C, slopeError q target b i) ∧
      ∀ (W : EdgeWeight n) (S : Finset (Fin n)),
      let e := signFn (fun x => slope q k x / b k)
      W.localCost (S ∩ C) (signFn q) ≤ W.correlation (S ∩ C) (signFn q) e +
        W.localCost (S ∩ C) e + 4 * (𝔼 i ∈ C, classMismatch C q i) := by
  obtain ⟨k,hk,he,hm⟩ := pivot_exists q target b hC
  refine ⟨k,hk,he,fun W S => ?_⟩
  have hsign : signFn (fun x => slope q k x / b k) = signFn (slope q k) := by
    funext x
    simp [signFn, sgn, le_div_iff₀ (hb k hk)]
  dsimp only
  rw [hsign]
  apply (W.pivot_bound q k S C).trans
  apply add_le_add le_rfl
  change 2 * classMismatch C q k ≤ _
  linarith

end
end Sharp
