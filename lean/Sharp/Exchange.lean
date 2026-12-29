import Sharp.Edge

namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def exchange (i k : Fin n) (x : Cube n) : Cube n := update (update x i (x k)) k (x i)

def exchangeCost (q : Cube n → ℝ) (i k : Fin n) (x : Cube n) : ℝ :=
  changes (signFn q x) (signFn q (exchange i k x))

@[simp] theorem mismatch_self (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    mismatch q (signFn (slope q i)) i x = 0 := by
  simp [mismatch, signFn]

/-- Rows are k=+ and k=-, columns are i=+ and i=-. Either row can witness
a mismatch. Only the off-diagonal entries matter for the conclusion. -/
private lemma face {a b c d u v : ℝ}
    (row : (u = a ∧ v = c) ∨ (u = b ∧ v = d))
    (f : sgn u ≠ sgn v)
    (e : sgn ((a-b)/2) = sgn ((c-d)/2))
    (h : sgn ((u-v)/2) ≠ sgn ((a-b)/2)) :
    sgn b ≠ sgn c := by
  intro hc
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
    norm_num [sgn, hu, hv] at f
  · have hs : 0 ≤ (u-v)/2 := by linarith
    have ha : ¬ 0 ≤ (a-b)/2 := by
      intro ha
      exact h (by simp [sgn, hs, ha])
    have hd : ¬ 0 ≤ (c-d)/2 := by
      intro hd
      norm_num [sgn, ha, hd] at e
    have hb : 0 ≤ b := by rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    have hc' : ¬ 0 ≤ c := by rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    norm_num [sgn, hb, hc'] at hc
  · have hs : ¬ 0 ≤ (u-v)/2 := by linarith
    have ha : 0 ≤ (a-b)/2 := by
      by_contra ha
      exact h (by simp [sgn, hs, ha])
    have hd : 0 ≤ (c-d)/2 := by
      by_contra hd
      norm_num [sgn, ha, hd] at e
    have hb : ¬ 0 ≤ b := by rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    have hc' : 0 ≤ c := by rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith
    norm_num [sgn, hb, hc'] at hc

private lemma face_cost (q : Cube n → ℝ) {i k : Fin n} (hik : i ≠ k) (x : Cube n) :
    exchangeCost q i k x + exchangeCost q i k (flip i x) =
      changes (signFn q (update (update x i true) k false))
        (signFn q (update (update x i false) k true)) := by
  cases hi : x i <;> cases hk : x k <;>
    have hu := (update_eq_self_iff (f := x) (a := i)).mpr hi.symm <;>
    have hv := (update_eq_self_iff (f := x) (a := k)).mpr hk.symm <;>
    simp [exchangeCost, changes, exchange, flip, hi, hk, update_of_ne hik.symm,
      update_idem, hu, hv, update_comm hik, eq_comm]

theorem mismatch_exchange_pointwise (q : Cube n → ℝ) {i k : Fin n} (hik : i ≠ k)
    (x : Cube n) :
    mismatch q (signFn (slope q k)) i x ≤
      exchangeCost q i k x + exchangeCost q i k (flip i x) := by
  rw [face_cost q hik]
  unfold mismatch
  split
  · rename_i h
    obtain ⟨hf, he, hm⟩ := h
    unfold changes
    rw [if_neg]
    apply face (u := q (update x i true)) (v := q (update x i false))
      (a := q (update (update x i true) k true))
      (d := q (update (update x i false) k false))
    · cases hk : x k
      · right
        simp [update_comm hik, show update x k false = x from update_eq_self_iff.mpr hk.symm]
      · left
        simp [update_comm hik, show update x k true = x from update_eq_self_iff.mpr hk.symm]
    · cases hi : x i <;> have hu := (update_eq_self_iff (f := x) (a := i)).mpr hi.symm <;>
        simpa [signFn, flip, hi, hu, eq_comm] using hf
    · cases hi : x i <;> have hu := (update_eq_self_iff (f := x) (a := i)).mpr hi.symm <;>
        simpa [signFn, slope, flip, hi, hu, eq_comm] using he
    · cases hi : x i
      · have hu : update x i true = flip i x := by simp [flip, hi]
        change sgn (slope q i x) ≠ signFn (slope q k) (update x i true)
        rw [hu, ← he]
        exact hm
      · have hu : update x i true = x := update_eq_self_iff.mpr hi.symm
        change sgn (slope q i x) ≠ signFn (slope q k) (update x i true)
        rw [hu]
        exact hm
  · unfold changes
    split <;> norm_num

theorem mismatch_exchange (q : Cube n → ℝ) {i k : Fin n} (hik : i ≠ k) :
    (𝔼 x, mismatch q (signFn (slope q k)) i x) ≤ 2 * 𝔼 x, exchangeCost q i k x := by
  have h := expect_le_expect (s := (univ : Finset (Cube n))) fun x _ =>
    mismatch_exchange_pointwise q hik x
  rwa [expect_add_distrib, expect_flip, ← two_mul] at h

end
end Sharp
