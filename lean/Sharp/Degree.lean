import Sharp.Fourier
import Mathlib.Algebra.MvPolynomial.Monad

namespace Sharp
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
variable {m n d : ℕ}

/-- Existence of a real polynomial representative, with its ordinary total degree. -/
def HasDegree (d : ℕ) (q : Cube n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x, q x = eval (coord x) p

theorem totalDegree_bind_linear {α β : Type*} (p : MvPolynomial α ℝ)
    (g : α → MvPolynomial β ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun v hv => ?_
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hv))
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (v i) (hg i)

theorem HasDegree.substitute {q : Cube n → ℝ} (hq : HasDegree d q)
    (φ : Cube m → Cube n) (g : Fin n → MvPolynomial (Fin m) ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hφ : ∀ x i, coord (φ x) i = eval (coord x) (g i)) :
    HasDegree d (fun x => q (φ x)) := by
  obtain ⟨p, hp, he⟩ := hq
  refine ⟨bind₁ g p, (totalDegree_bind_linear p g hg).trans hp, fun x => ?_⟩
  dsimp only
  rw [he]
  change eval (coord (φ x)) p = aeval (coord x) (bind₁ g p)
  rw [aeval_bind₁]
  exact congrArg (fun u => eval u p) (funext (hφ x))

theorem HasDegree.slice {q : Cube n → ℝ} (hq : HasDegree d q)
    (T : Finset (Fin n)) (z : Cube n) : HasDegree d (Sharp.slice T z q) := by
  apply hq.substitute (splice T z) (fun i => if i ∈ T then X i else C (coord z i))
  · intro i
    split <;> simp
  · intro x i
    by_cases hi : i ∈ T <;> simp [coord, splice, hi]

theorem HasDegree.coeff_zero {q : Cube n → ℝ} (hq : HasDegree d q)
    {J : Finset (Fin n)} (hJ : d < J.card) : Sharp.coeff q J = 0 := by
  obtain ⟨p, hp, he⟩ := hq
  simp only [Sharp.coeff, he, eval_eq, sum_mul, expect_sum_comm]
  refine sum_eq_zero fun v hv => ?_
  have hs : v.support.card ≤ d := by
    calc
      _ = ∑ _i ∈ v.support, 1 := card_eq_sum_ones _
      _ ≤ ∑ i ∈ v.support, v i := sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ d := (le_totalDegree hv).trans hp
  have hn : ¬ J ⊆ v.support := fun h => hJ.not_ge ((card_le_card h).trans hs)
  obtain ⟨i, hi, hv'⟩ := not_subset.mp hn
  refine coeff_eq_zero (fun x => p.coeff v * ∏ j ∈ v.support, coord x j ^ v j) ?_ hi
  intro x
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [coord_flip_ne x (show j ≠ i from fun h => hv' (h ▸ hj))]

end
end Sharp
