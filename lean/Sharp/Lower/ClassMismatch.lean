import Sharp.Lower.PairCost
import Sharp.Pivot

/-! §3.4 for a whole class. The matchings are the reflections of a cyclic numbering of the class,
so every ordered pair of distinct points occurs in exactly one of them. -/
namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem exchange_self (i : Fin n) (x : Cube n) : exchange i i x = x := by simp [exchange]

theorem exchange_comm (i k : Fin n) (x : Cube n) : exchange i k x = exchange k i x := by
  unfold exchange
  by_cases h : i = k
  · subst h; rfl
  · rw [update_comm h]

theorem exchangeCost_self (q : Cube n → ℝ) (i : Fin n) (x : Cube n) : exchangeCost q i i x = 0 := by
  simp [exchangeCost, exchange_self, changes]

theorem exchangeCost_nonneg (q : Cube n → ℝ) (i k : Fin n) (x : Cube n) :
    0 ≤ exchangeCost q i k x := by
  unfold exchangeCost changes; split_ifs <;> norm_num

theorem sum_exchange {φ : Fin n → Fin n} (hφ : Involutive φ) (q : Cube n → ℝ) :
    ∑ i, 𝔼 x, exchangeCost q i (φ i) x = 2 * ∑ i ∈ lows φ, 𝔼 x, exchangeCost q i (φ i) x := by
  rw [sum_pairs hφ _ fun i h => by simp [h, exchangeCost_self], mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hφ i, two_mul]
  congr 1
  exact expect_congr rfl fun x _ => by rw [exchangeCost, exchangeCost, exchange_comm]

open Classical in
/-- The reflection `t ↦ s - t` of the class in a numbering `e`. -/
def classReflect {C : Finset (Fin n)} {G : Type*} [AddCommGroup G] (e : C ≃ G) (s : G) (i : Fin n) :
    Fin n := if hi : i ∈ C then (e.symm (s - e ⟨i, hi⟩) : Fin n) else i

theorem reflect_mem {C : Finset (Fin n)} {G : Type*} [AddCommGroup G] (e : C ≃ G) (s : G) (i : C) :
    classReflect e s i = e.symm (s - e i) := by simp [classReflect]

theorem reflect_involutive {C : Finset (Fin n)} {G : Type*} [AddCommGroup G] (e : C ≃ G) (s : G) :
    Involutive (classReflect e s) := by
  intro i
  by_cases hi : i ∈ C
  · have h := reflect_mem e s ⟨i, hi⟩
    simp only at h
    rw [h, reflect_mem]; simp
  · simp [classReflect, hi]

theorem sum_reflect {C : Finset (Fin n)} {G : Type*} [AddCommGroup G] [Fintype G] (e : C ≃ G)
    (f : Fin n → Fin n → ℝ) (h0 : ∀ i, f i i = 0) :
    ∑ s, ∑ i, f i (classReflect e s i) = ∑ i ∈ C, ∑ k ∈ C, f i k := by
  classical
  have h : ∀ s, ∑ i, f i (classReflect e s i) = ∑ i : C, f i (e.symm (s - e i)) := by
    intro s
    rw [← sum_add_sum_compl C, sum_eq_zero (s := Cᶜ) fun i hi => by
      simp [classReflect, mem_compl.1 hi, h0], add_zero, ← sum_coe_sort C]
    exact sum_congr rfl fun i _ => by rw [reflect_mem]
  simp_rw [h]
  rw [sum_comm, ← sum_coe_sort C]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort C]
  exact Fintype.sum_equiv ((Equiv.subRight (e i)).trans e.symm) _ _ fun s => rfl

theorem class_mismatch_le (q : Cube n → ℝ) (C : Finset (Fin n)) :
    ∑ k ∈ C, classMismatch C q k ≤ 2 * ∑ i ∈ C, ∑ k ∈ C, 𝔼 x, exchangeCost q i k x := by
  unfold classMismatch
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hik : i = k
  · subst hik
    simp [exchangeCost_self]
  · exact mismatch_exchange q hik

/-- §3.4. Average mismatch in a class of nearly equal weights. -/
theorem class_bound (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 0 < σ → σ < 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (n : ℕ) (a : Fin n → ℝ) (q : Cube n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) →
        HasDegree d q → 𝔼 x, (q x - h.eval (clin a x)) ^ 2 ≤ τ →
        ∀ C : Finset (Fin n), C.Nonempty → (∀ i ∈ C, ∀ j ∈ C, |a i - a j| ≤ σ / √n) →
          (𝔼 k ∈ C, classMismatch C q k) ≤ (B * σ + ε) * √(C.card : ℝ) := by
  classical
  obtain ⟨B, hB, hpair⟩ := pair_cost d hd h hh hdeg
  refine ⟨4 * B, by positivity, fun σ hσ hσ2 ε hε => ?_⟩
  obtain ⟨τ, hτ, hp⟩ := hpair σ hσ hσ2 (ε / 4) (by positivity)
  refine ⟨τ, hτ, fun n a q h1 hreg hq hclose C hC hgap => ?_⟩
  have hcpos : 0 < C.card := hC.card_pos
  have : NeZero C.card := ⟨hcpos.ne'⟩
  have e : C ≃ ZMod C.card := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hcpos
  have hone : ∀ s : ZMod C.card, ∑ i, 𝔼 x, exchangeCost q i (classReflect e s i) x ≤
      2 * ((B * σ + ε / 4) * √(C.card : ℝ)) := by
    intro s
    rw [sum_exchange (reflect_involutive e s)]
    refine mul_le_mul_of_nonneg_left (hp n a q h1 hreg hq hclose C _ (reflect_involutive e s)
      (fun i hi => ?_) fun i => ?_) zero_le_two
    · by_contra hn; exact hi (by simp [classReflect, hn])
    · by_cases hi : i ∈ C
      · rw [reflect_mem e s ⟨i, hi⟩]
        exact hgap i hi _ (coe_mem _)
      · simp only [classReflect, hi, dif_neg, not_false_eq_true, sub_self, abs_zero]; positivity
  have hall : ∑ i ∈ C, ∑ k ∈ C, 𝔼 x, exchangeCost q i k x ≤
      C.card * (2 * ((B * σ + ε / 4) * √(C.card : ℝ))) := by
    rw [← sum_reflect e (fun i k => 𝔼 x, exchangeCost q i k x) fun i => by
      simp [exchangeCost_self]]
    refine (sum_le_card_nsmul univ _ _ fun s _ => hone s).trans ?_
    rw [nsmul_eq_mul, card_univ, ZMod.card]
  rw [expect_eq_sum_div_card, div_le_iff₀ hc]
  refine (class_mismatch_le q C).trans ?_
  linarith

#print axioms class_bound
end
end Sharp
