import Sharp.Lower.Main

/-! Reduce the final statement to positive-degree upper bounds. -/
namespace Sharp
open Filter MvPolynomial
noncomputable section

def UpperBound (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      AS (threshold p) ≤ (d * Real.sqrt (2 / Real.pi) + ε) * Real.sqrt n

theorem sharp_of_upper {d : ℕ} (hu : UpperBound d) : SharpBound d :=
  fun ε hε => (hu ε hε).and (lower_bound d ε hε)

theorem upper_zero : UpperBound 0 := by
  intro ε hε
  exact Eventually.of_forall fun n p hp => by
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
    simpa [AS, cost, threshold, influence, changes] using
      mul_nonneg hε.le (Real.sqrt_nonneg (n:ℝ))

theorem sharp_zero : SharpBound 0 := sharp_of_upper upper_zero

#print axioms sharp_zero

end
end Sharp
