import Sharp.Arc.Score
import Sharp.Lower.Direction

namespace Sharp.Mesh
open MeasureTheory
noncomputable section

/-- §4.6. The lower endpoint is chosen before the dimension and polynomial. -/
def ScaleSelection : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ δ e : ℝ, 0 < δ → δ < 1 → 0 < e → e < 1 →
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), P.totalDegree ≤ d →
    ∃ η : ℝ, η₀ ≤ η ∧ η ≤ e ∧
      (gauss (Fin n)).real {z | ¬ Planar δ (gslice η z P)} ≤ e * Real.sqrt η

end
end Sharp.Mesh
