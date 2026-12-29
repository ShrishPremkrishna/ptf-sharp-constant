import Sharp.Edge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite part of §4.5. Neither consecutive sample positions nor nonzero
projections at other mesh nodes are required. -/
namespace Sharp.Mesh
open Finset
noncomputable section

def count (g : ℕ → ℝ) (b : ℕ) := ∑ j ∈ range b, changes (g j) (g (j+1))

lemma changes_triangle (a b c : ℝ) :
    changes a c ≤ changes a b + changes b c := by
  unfold changes
  split_ifs <;> first | norm_num; done | grind

lemma count_interval (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    count g a + changes (g a) (g b) ≤ count g b := by
  induction b, hab using Nat.le_induction with
  | base => simp [changes]
  | succ k _ ih =>
    rw [show count g (k+1) = count g k + changes (g k) (g (k+1)) from sum_range_succ _ _]
    linarith [changes_triangle (g a) (g k) (g (k+1))]

lemma count_excess (g : ℕ → ℝ) {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N) :
    changes (g a) (g b) + changes (g b) (g c) - changes (g a) (g c) ≤
      count g N - changes (g 0) (g N) := by
  have h0 : count g 0 = 0 := by simp [count]
  linarith [count_interval g (Nat.zero_le a), count_interval g hab,
    count_interval g hbc, count_interval g hc, changes_triangle (g 0) (g a) (g N),
    changes_triangle (g a) (g c) (g N)]

lemma two_extra (g : ℕ → ℝ) {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N)
    (h₁ : g a ≠ g b) (h₂ : g a = g c) :
    changes (g 0) (g N) + 2 ≤ count g N := by
  have h := count_excess g hab hbc hc
  have h' : g b ≠ g a := Ne.symm h₁
  rw [← h₂, changes, changes, changes, if_neg h₁, if_neg h', if_pos rfl] at h
  linarith

/-- Change probability of a product of two independent copies. -/
def prodRate (r : ℝ) := 2*r*(1-r)

lemma prodRate_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1/2) :
    prodRate x ≤ prodRate y := by
  unfold prodRate
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-y by linarith)]

lemma prodRate_excess {a b c r : ℝ} (hr : 0 ≤ r)
    (ha : r ≤ a) (hb : r ≤ b) (ha' : a ≤ 1/2) (hb' : b ≤ 1/2)
    (hc : c ≤ 1/2) (ht : c ≤ a+b) :
    r^2 ≤ prodRate a + prodRate b - prodRate c := by
  have hab : r^2 ≤ a*b := by rw [sq]; exact mul_le_mul ha hb hr (hr.trans ha)
  by_cases hs : a+b ≤ 1/2
  · have h := prodRate_mono ht hs
    unfold prodRate at *
    nlinarith [sq_nonneg r]
  · have hp : prodRate c ≤ prodRate (1/2) := prodRate_mono hc le_rfl
    have h₁ := mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ a+b-1/2 by linarith)
    have h₂ := mul_nonneg (show 0 ≤ 1/2-b by linarith) (show 0 ≤ a+b-1/2 by linarith)
    have h₃ := mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 1/2-b by linarith)
    unfold prodRate at *
    nlinarith

end
end Sharp.Mesh
