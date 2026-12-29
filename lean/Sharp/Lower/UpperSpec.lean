import Sharp.Transfer.Spec

/-! Statement of §8.1. The conclusion of §8.2 is `UpperBound` in Sharp/Finish.lean. -/
namespace Sharp
noncomputable section

/-- §8.1. The constant `C` depends on `d` only. The dimension counts all variables, including
those which do not occur, so §8.2 needs no reindexing at the leaves. -/
def RegularUpper (d : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → e < 1 / 4 →
  ∃ (τ : ℝ) (n₀ : ℕ), 0 < τ ∧ τ < 1 ∧ ∀ n : ℕ, n₀ ≤ n → ∀ P : MvPolynomial (Fin n) ℝ,
    RegularInput d τ P →
      AS (threshold P) ≤ (d * Real.sqrt (2 / Real.pi) + C * e) * Real.sqrt n

end
end Sharp
