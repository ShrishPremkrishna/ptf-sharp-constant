import Sharp.Lower.SliceAverage
import Sharp.Lower.PlanarStatements

/-! §8.1, the pointwise bound for one slice. The slices are split by norm, by ratio in dyadic bins,
by planarity and by regularity. -/
namespace Sharp
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- The parameters of §8.1. `A` and `B` are the constants of the coarse and large-mean bounds. -/
structure Par where
  (A B K a δ τ' β θ ℓ ξ : ℝ)
  J : ℕ

/-- The sum of the costs charged to each kind of slice. -/
def charge (c : Par) {ι : Type} [Fintype ι] (q : MvPolynomial ι ℝ) : ℝ :=
  c.A * ind (gsq q < c.a) +
  ∑ j ∈ range c.J, c.B / (2 ^ j * c.K) ^ 2 *
    ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ (2 * (2 ^ j * c.K)) ^ 2 * gvar q) +
  c.B / (2 ^ c.J * c.K) ^ 2 +
  c.A * ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ c.K ^ 2 * gvar q ∧ ¬ Planar c.δ q) +
  c.A * ind (c.a ≤ gsq q ∧ ∃ i, c.τ' * gsq q < gsq (MvPolynomial.pderiv i q)) +
  2 * (ind (c.a ≤ gsq q) * score c.β c.θ c.ℓ q) +
  4 * c.ξ * ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ c.K ^ 2 * gvar q)

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q :=
  ind_le (ind_nonneg q) fun hp => (ind_of (h hp)).ge

theorem charge_rename (c : Par) (hA : 0 ≤ c.A) {κ ι : Type} [Fintype κ] [Fintype ι] {e : κ → ι}
    (he : Function.Injective e) (q : MvPolynomial κ ℝ) :
    charge c q ≤ charge c (MvPolynomial.rename e q) := by
  unfold charge
  rw [gsq_rename he, gmean_rename he, gvar_rename he, planar_rename he, score_rename he]
  have h : ind (c.a ≤ gsq q ∧ ∃ i, c.τ' * gsq q < gsq (MvPolynomial.pderiv i q)) ≤
      ind (c.a ≤ gsq q ∧ ∃ i, c.τ' * gsq q <
        gsq (MvPolynomial.pderiv i (MvPolynomial.rename e q))) :=
    ind_mono fun ⟨h1, i, h2⟩ => ⟨h1, e i, by rw [energy_rename he]; exact h2⟩
  have h' := mul_le_mul_of_nonneg_left h hA
  linarith

theorem dyadic_bin (K V M : ℝ) (h : K ^ 2 * V ≤ M) (J : ℕ) : (2 ^ J * K) ^ 2 * V ≤ M ∨
    ∃ j < J, (2 ^ j * K) ^ 2 * V ≤ M ∧ M ≤ (2 * (2 ^ j * K)) ^ 2 * V := by
  induction J with
  | zero => left; simpa using h
  | succ J ih =>
    rcases ih with h1 | ⟨j, hj, h1⟩
    · rcases le_total ((2 ^ (J + 1) * K) ^ 2 * V) M with h2 | h2
      · exact Or.inl h2
      · refine Or.inr ⟨J, Nat.lt_succ_self J, h1, ?_⟩
        rw [show 2 * (2 ^ J * K) = 2 ^ (J + 1) * K by ring]; exact h2
    · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self J), h1⟩

theorem cost_le_charge {d t : ℕ} (hd : 1 ≤ d) (c : Par) (hA : c.A = coarseConstant d)
    (hB : c.B = largeConstant d) (hK : 0 < c.K) (hθ : 0 < c.θ) (hξ : 0 ≤ c.ξ)
    (r : MvPolynomial (Fin t) ℝ) (hm : Multi r) (hr : r.totalDegree ≤ d)
    (hp : Planar c.δ r → (∀ i, gsq (MvPolynomial.pderiv i r) ≤ c.τ' * gsq r) →
      AS (threshold r) / (2 * Real.sqrt t) ≤ score c.β c.θ c.ℓ r + 2 * c.ξ) :
    AS (threshold r) / Real.sqrt t ≤ charge c r := by
  have hq := hasDegree_cubeFn (d := d) hr
  have hA0 : 0 ≤ c.A := by rw [hA]; linarith [coarseConstant_ge_one hd]
  have hB0 : 0 ≤ c.B := by rw [hB]; exact largeConstant_nonneg hd
  have hs := Real.sqrt_nonneg (t : ℝ)
  have b1 : AS (threshold r) / Real.sqrt t ≤ c.A :=
    div_le_of_le_mul₀ hs hA0 (by rw [hA]; exact hq.as_le hd)
  have b2 : ∀ k : ℝ, 0 < k → k ^ 2 * gvar r ≤ gmean r ^ 2 →
      AS (threshold r) / Real.sqrt t ≤ c.B / k ^ 2 := fun k hk h =>
    div_le_of_le_mul₀ hs (by positivity) (by
      have := large_mean_bound hd hq hk (by rw [variance_cubeFn hm, mean_cubeFn hm]; exact h)
      rw [hB, div_mul_eq_mul_div]; exact this)
  have n1 : 0 ≤ c.A * ind (gsq r < c.a) := mul_nonneg hA0 (ind_nonneg _)
  have n2 : ∀ j ∈ range c.J, 0 ≤ c.B / (2 ^ j * c.K) ^ 2 *
    ind (c.a ≤ gsq r ∧ gmean r ^ 2 ≤ (2 * (2 ^ j * c.K)) ^ 2 * gvar r) := fun j _ =>
    mul_nonneg (by positivity) (ind_nonneg _)
  have n2' := sum_nonneg n2
  have n3 : 0 ≤ c.B / (2 ^ c.J * c.K) ^ 2 := by positivity
  have n4 : 0 ≤ c.A * ind (c.a ≤ gsq r ∧ gmean r ^ 2 ≤ c.K ^ 2 * gvar r ∧ ¬ Planar c.δ r) :=
    mul_nonneg hA0 (ind_nonneg _)
  have n5 : 0 ≤ c.A * ind (c.a ≤ gsq r ∧ ∃ i, c.τ' * gsq r < gsq (MvPolynomial.pderiv i r)) :=
    mul_nonneg hA0 (ind_nonneg _)
  have n6 : 0 ≤ 2 * (ind (c.a ≤ gsq r) * score c.β c.θ c.ℓ r) :=
    mul_nonneg (by norm_num) (mul_nonneg (ind_nonneg _) (score_nonneg hθ _ _ _))
  have n7 : 0 ≤ 4 * c.ξ * ind (c.a ≤ gsq r ∧ gmean r ^ 2 ≤ c.K ^ 2 * gvar r) :=
    mul_nonneg (by positivity) (ind_nonneg _)
  unfold charge
  by_cases h1 : gsq r < c.a
  · rw [ind_of h1, mul_one] at n1 ⊢; linarith
  have h1' : c.a ≤ gsq r := not_lt.1 h1
  by_cases h2 : c.K ^ 2 * gvar r ≤ gmean r ^ 2
  · rcases dyadic_bin c.K _ _ h2 c.J with h3 | ⟨j, hj, h3, h4⟩
    · linarith [b2 _ (by positivity) h3]
    · have h5 := single_le_sum n2 (mem_range.2 hj)
      rw [ind_of ⟨h1', h4⟩, mul_one] at h5
      linarith [b2 _ (by positivity) h3]
  have h2' : gmean r ^ 2 ≤ c.K ^ 2 * gvar r := (not_le.1 h2).le
  by_cases h3 : Planar c.δ r
  swap
  · rw [ind_of (show c.a ≤ gsq r ∧ gmean r ^ 2 ≤ c.K ^ 2 * gvar r ∧ ¬ Planar c.δ r from
      ⟨h1', h2', h3⟩), mul_one] at n4 ⊢
    linarith
  by_cases h4 : ∃ i, c.τ' * gsq r < gsq (MvPolynomial.pderiv i r)
  · rw [ind_of (show c.a ≤ gsq r ∧ ∃ i, c.τ' * gsq r < gsq (MvPolynomial.pderiv i r) from
      ⟨h1', h4⟩), mul_one] at n5 ⊢
    linarith
  push Not at h4
  have h5 := hp h3 h4
  rw [ind_of h1', one_mul] at n6 ⊢
  rw [ind_of (show c.a ≤ gsq r ∧ gmean r ^ 2 ≤ c.K ^ 2 * gvar r from ⟨h1', h2'⟩), mul_one] at n7 ⊢
  have e : AS (threshold r) / Real.sqrt t = 2 * (AS (threshold r) / (2 * Real.sqrt t)) := by
    rw [mul_comm 2 (Real.sqrt t), ← div_div]; ring
  rw [e]
  linarith

/-- The average over slices of a charge. -/
theorem charge_avg (c : Par) {n : ℕ} (η : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    bavg η P (fun q => charge c q) =
      c.A * bavg η P (fun q => ind (gsq q < c.a)) +
      ∑ j ∈ range c.J, c.B / (2 ^ j * c.K) ^ 2 * bavg η P (fun q =>
        ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ (2 * (2 ^ j * c.K)) ^ 2 * gvar q)) +
      c.B / (2 ^ c.J * c.K) ^ 2 +
      c.A * bavg η P (fun q =>
        ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ c.K ^ 2 * gvar q ∧ ¬ Planar c.δ q)) +
      c.A * bavg η P (fun q =>
        ind (c.a ≤ gsq q ∧ ∃ i, c.τ' * gsq q < gsq (MvPolynomial.pderiv i q))) +
      2 * bavg η P (fun q => ind (c.a ≤ gsq q) * score c.β c.θ c.ℓ q) +
      4 * c.ξ * bavg η P (fun q => ind (c.a ≤ gsq q ∧ gmean q ^ 2 ≤ c.K ^ 2 * gvar q)) := by
  unfold charge
  rw [bavg_add, bavg_add, bavg_add, bavg_add, bavg_add, bavg_add, bavg_const, bavg_sum,
    bavg_const_mul, bavg_const_mul, bavg_const_mul, bavg_const_mul, bavg_const_mul]
  simp only [bavg_const_mul]

end
end Sharp
