import Sharp.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3.2. Work with arbitrary real functions on the cube. The discrete slope is
the coefficient of the indicated variable in the multilinear representative. -/
namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def signFn (q : Cube n → ℝ) (x : Cube n) : ℝ := sgn (q x)

def slope (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  (q (update x i true) - q (update x i false)) / 2

def mismatch (q e : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if signFn q x ≠ signFn q (flip i x) ∧ e x = e (flip i x) ∧
    sgn (slope q i x) ≠ e x then 1 else 0

theorem sgn_cases (r : ℝ) : sgn r = 1 ∨ sgn r = -1 := by
  unfold sgn
  split <;> simp

@[simp] theorem flip_flip (i : Fin n) (x : Cube n) : flip i (flip i x) = x := by
  simp [flip]

theorem expect_flip (i : Fin n) (g : Cube n → ℝ) :
    (𝔼 x, g (flip i x)) = 𝔼 x, g x :=
  Fintype.expect_equiv (Involutive.toPerm (flip i) (flip_flip i)) _ _ fun _ => rfl

theorem edge_average (i : Fin n) (g : Cube n → ℝ) :
    (𝔼 x, (g x + g (flip i x)) / 2) = 𝔼 x, g x := by
  rw [← expect_div, expect_add_distrib, expect_flip]
  ring

private theorem pair_bound (a b p m : ℝ) (hp : p = 1 ∨ p = -1) (hm : m = 1 ∨ m = -1) :
    changes (sgn a) (sgn b) ≤ (sgn a * p - sgn b * m) / 2 +
    changes p m + 2 * (if sgn a ≠ sgn b ∧ p = m ∧ sgn ((a-b)/2) ≠ p then 1 else 0) := by
  rcases hp with rfl | rfl <;> rcases hm with rfl | rfl <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    norm_num [changes, sgn, ha, hb] <;> split_ifs <;> norm_num <;> linarith

theorem edge_pointwise (q e : Cube n → ℝ) (he : ∀ x, e x = 1 ∨ e x = -1)
    (i : Fin n) (x : Cube n) :
    changes (signFn q x) (signFn q (flip i x)) ≤
      (signFn q x * e x * coord x i + signFn q (flip i x) * e (flip i x) *
        coord (flip i x) i) / 2 + changes (e x) (e (flip i x)) + 2 * mismatch q e i x := by
  cases hx : x i with
  | false =>
    have hu : update x i false = x := update_eq_self_iff.mpr hx.symm
    have h := pair_bound (q (flip i x)) (q x) _ _ (he (flip i x)) (he x)
    simp only [signFn, mismatch, coord, flip, hx, Bool.not_false, update_self, slope, hu,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one, changes] at *
    by_cases h' : e x = e (update x i true)
    · simpa [h', eq_comm, add_comm, sub_eq_add_neg] using h
    · simpa [h', Ne.symm h', eq_comm, add_comm, sub_eq_add_neg] using h
  | true =>
    have hu : update x i true = x := update_eq_self_iff.mpr hx.symm
    have h := pair_bound (q x) (q (flip i x)) _ _ (he x) (he (flip i x))
    simpa [signFn, mismatch, coord, flip, hx, slope, hu, sub_eq_add_neg] using h

theorem edge_bound (q e : Cube n → ℝ) (he : ∀ x, e x = 1 ∨ e x = -1)
    (U : Finset (Fin n)) :
    cost U (signFn q) ≤ (𝔼 x, signFn q x * e x * ∑ i ∈ U, coord x i) +
      cost U e + 2 * ∑ i ∈ U, 𝔼 x, mismatch q e i x := by
  simp only [cost, mul_sum, expect_sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := expect_le_expect (s := (univ : Finset (Cube n))) fun x _ => edge_pointwise q e he i x
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect,
    edge_average i (fun x => signFn q x * e x * coord x i)] at h
  exact h

end
end Sharp
