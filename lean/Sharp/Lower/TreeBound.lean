import Sharp.Lower.TreeRound
import Sharp.Base

/-! §2.3 as a cost bound, by induction on the number of rounds. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem influence_le_one (f : Cube n → ℝ) (i : Fin n) : influence f i ≤ 1 := by
  unfold influence
  refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
  unfold changes; split <;> norm_num

/-- Fixing the coordinates in `S` costs at most their number. -/
theorem as_split (S : Finset (Fin n)) (f : Cube n → ℝ) :
    AS f ≤ S.card + 𝔼 z, AS (slice Sᶜ z f) := by
  have h1 : 𝔼 z, AS (slice Sᶜ z f) = cost Sᶜ f := by
    unfold AS; rw [expect_cost_slice, univ_inter]
  have h2 : cost S f ≤ S.card := by
    unfold cost
    exact (sum_le_card_nsmul S _ 1 fun i _ => influence_le_one f i).trans (by simp)
  rw [h1]
  unfold AS cost at *
  rw [← sum_add_sum_compl S]
  linarith

theorem tree_bound : TreeBound := by
  classical
  intro d K τ hd hK hτ hτ1
  obtain ⟨L, hround⟩ := tree_round d hd K τ hK hτ hτ1
  have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  set p : ℝ := 1 / (32 * 9 ^ d)
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨L, p, hp, hp1, fun {n} q hq G A hG hgood hall N => ?_⟩
  have hA : 0 ≤ A := (as_nonneg _).trans (hall q hq)
  induction N generalizing q with
  | zero => simpa using (hall q hq).trans (by linarith)
  | succ N ih =>
    obtain ⟨S, hS, hpr⟩ := hround q hq
    have h1 := as_split S (signFn q)
    set B := N * L + (1 - p) ^ N * A
    have hB : 0 ≤ B := by have : 0 ≤ 1 - p := by linarith
                          positivity
    have h2 : ∀ z, AS (slice Sᶜ z (signFn q)) ≤
        G + B * (1 - if Good K τ (slice Sᶜ z q) then 1 else 0) := by
      intro z
      have e : slice Sᶜ z (signFn q) = signFn (slice Sᶜ z q) := rfl
      rw [e]
      split_ifs with hg
      · simpa using hgood _ (hq.slice Sᶜ z) hg
      · have := ih (slice Sᶜ z q) (hq.slice Sᶜ z)
        simp only [B]; linarith
    have h3 := expect_le_expect (s := (univ : Finset (Cube n))) fun z _ => h2 z
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at h3
    have h4 : p ≤ 𝔼 z, if Good K τ (slice Sᶜ z q) then (1 : ℝ) else 0 := by
      refine hpr.trans (le_of_eq ?_)
      unfold cprob
      exact expect_congr rfl fun z _ => by congr
    have h5 : (S.card : ℝ) ≤ L := by exact_mod_cast hS
    have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_left h4 1) hB
    have h7 : B * (1 - p) ≤ N * L + (1 - p) ^ (N + 1) * A := by
      have : 0 ≤ p * (N * L : ℝ) := by positivity
      simp only [B]; rw [pow_succ]; linarith
    push_cast
    linarith

#print axioms tree_bound
end
end Sharp
