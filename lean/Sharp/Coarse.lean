import Sharp.Statement
import Submission

/-! Input A. The proof used here is Nikita Lebedev's `GradingGap.polynomial_five`
in ptf-sensitivity, with the upstream contributions acknowledged in its NOTICE.
The package is pinned in lakefile.toml. -/
namespace Sharp
open Finset
noncomputable section
variable {n d : ℕ}

theorem as_eq (f : Cube n → ℝ) :
    AS f = OAI.LeanBlast.GotsmanLinial.averageSensitivity f := by
  classical
  unfold AS cost OAI.LeanBlast.GotsmanLinial.averageSensitivity
  refine sum_congr rfl fun i _ => ?_
  unfold influence OAI.LeanBlast.GotsmanLinial.sensitiveVertices
  rw [Fintype.expect_eq_sum_div_card]
  change _ = ((univ.filter fun x => f x ≠ f (flip i x)).card : ℝ) / 2 ^ n
  simp only [changes, show ∀ a b : ℝ, (if a = b then (0:ℝ) else 1) = if a ≠ b then 1 else 0 from by intros; split_ifs <;> simp_all, ← sum_filter]
  simp [Cube]

def coarseConstant (d : ℕ) : ℝ := 5 / Real.sqrt (2 * Real.pi) * d

theorem coarse (hd : 1 ≤ d) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    AS (threshold p) ≤ coarseConstant d * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    simp [AS, cost]
  rw [as_eq]
  exact GradingGap.polynomial_five hn hd p hp

#print axioms coarse
end
end Sharp
