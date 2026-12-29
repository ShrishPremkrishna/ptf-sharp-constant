import Sharp.Edge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Count each unoriented edge once by marking its negative endpoint. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- A cut edge is indexed by its direction and the endpoint with sign −1
in that direction. -/
def cutEdges (f : Cube n → ℝ) : Finset (Fin n × Cube n) :=
  univ.filter fun p => p.2 p.1 = false ∧ f p.2 ≠ f (flip p.1 p.2)

private def marked (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if x i = false ∧ f x ≠ f (flip i x) then 1 else 0

private lemma two_endpoints (f : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    changes (f x) (f (flip i x)) = marked f i x + marked f i (flip i x) := by
  have hp : flip i x i = !(x i) := by simp [flip]
  by_cases h : f x = f (flip i x)
  · simp [marked, changes, h]
  · cases hx : x i <;> simp [marked, changes, hp, hx, h, Ne.symm h]

theorem as_eq_cut_edges (f : Cube n → ℝ) :
    AS f = ((cutEdges f).card:ℝ) / 2^(n-1) := by
  have hc : ((cutEdges f).card:ℝ) = ∑ i, ∑ x, marked f i x := by
    rw [cutEdges, ← sum_boole, Fintype.sum_prod_type]
    rfl
  rw [hc, AS, cost, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold influence
  simp only [two_endpoints, expect_add_distrib, expect_flip i (marked f i)]
  rw [Fintype.expect_eq_sum_div_card]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he : (Fintype.card (Cube n):ℝ) = 2^(n-1) * 2 := by
    simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  field_simp
  ring

#print axioms as_eq_cut_edges
end
end Sharp
