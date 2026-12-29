import Sharp.Lower.TreeStatements

/-! §2.3. Probabilities on the cube and the greedy choice of coordinates. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Probability of an event on the cube. -/
def cprob (A : Cube n → Prop) : ℝ := by classical exact 𝔼 x, if A x then 1 else 0

theorem pr_tail (X : Cube n → ℝ) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (h1 : m ≤ 𝔼 x, X x)
    (h2 : 𝔼 x, X x ^ 2 ≤ c * m ^ 2) : 1 / (4 * c) ≤ cprob fun x => m / 2 ≤ X x := by
  classical
  set l := 1 / (4 * c * m)
  have hl : 0 < l := by positivity
  have hpt : ∀ x, X x ≤ m / 2 + l * X x ^ 2 + c * m * (if m / 2 ≤ X x then 1 else 0) := by
    intro x
    split_ifs with h
    · have e : l * X x ^ 2 + c * m - X x = l * (X x - 2 * c * m) ^ 2 := by
        simp only [l]; field_simp; ring
      have : 0 ≤ l * (X x - 2 * c * m) ^ 2 := by positivity
      linarith
    · have : 0 ≤ l * X x ^ 2 := by positivity
      linarith [not_le.1 h]
  have h3 := expect_le_expect (s := (univ : Finset (Cube n))) fun x _ => hpt x
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h3
  have h4 : l * 𝔼 x, X x ^ 2 ≤ m / 4 := by
    refine (mul_le_mul_of_nonneg_left h2 hl.le).trans (le_of_eq ?_)
    simp only [l]; field_simp
  rw [div_le_iff₀ (by positivity)]
  have h5 : m * 1 ≤ m * (cprob (fun x => m / 2 ≤ X x) * (4 * c)) := by
    unfold cprob; linarith
  exact le_of_mul_le_mul_left h5 hm

theorem pr_markov (Y : Cube n → ℝ) (hY : ∀ x, 0 ≤ Y x) {s t : ℝ} (ht : 0 < t)
    (h : 𝔼 x, Y x ≤ s) : cprob (fun x => t < Y x) ≤ s / t := by
  classical
  rw [le_div_iff₀ ht]
  refine le_trans ?_ h
  unfold cprob
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  split_ifs with h1
  · linarith
  · rw [zero_mul]; exact hY x

theorem pr_combine (A B C : Cube n → Prop) (h : ∀ x, A x → ¬ B x → C x) : cprob A - cprob B ≤ cprob C := by
  classical
  unfold cprob
  rw [← expect_sub_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;>
    first | exact absurd (h x ha hb) hc | (simp only [ha, hb, hc, if_true, if_false]; norm_num)

theorem pr_le_one (A : Cube n → Prop) : cprob A ≤ 1 := by
  classical
  unfold cprob
  refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
  split_ifs <;> norm_num

/-- At most `L` coordinates leave either small weights or a small total. -/
theorem greedy (I : Fin n → ℝ) {b : ℝ} (hb : b ≤ 1) (L : ℕ) :
    ∃ S : Finset (Fin n), S.card ≤ L ∧ ((∀ i ∈ Sᶜ, I i ≤ b * ∑ j ∈ Sᶜ, I j) ∨
      ∑ j ∈ Sᶜ, I j ≤ (1 - b) ^ L * ∑ j, I j) := by
  induction L with
  | zero => exact ⟨∅, le_rfl, Or.inr (by simp)⟩
  | succ L ih =>
    obtain ⟨S, hS, h | h⟩ := ih
    · exact ⟨S, hS.trans (Nat.le_succ L), Or.inl h⟩
    · by_cases hall : ∀ i ∈ Sᶜ, I i ≤ b * ∑ j ∈ Sᶜ, I j
      · exact ⟨S, hS.trans (Nat.le_succ L), Or.inl hall⟩
      · push Not at hall
        obtain ⟨i, hi, hbig⟩ := hall
        refine ⟨insert i S, (card_insert_le _ _).trans (Nat.succ_le_succ hS), Or.inr ?_⟩
        rw [compl_insert]
        have e := add_sum_erase Sᶜ I hi
        rw [pow_succ, mul_right_comm]
        have h1 : ∑ j ∈ Sᶜ.erase i, I j ≤ (∑ j ∈ Sᶜ, I j) * (1 - b) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h (by linarith))

end
end Sharp
