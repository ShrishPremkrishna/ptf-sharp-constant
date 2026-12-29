import Sharp.Arc.Score
import Sharp.Mesh.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Exact statements for §4.1 (bounded ratios) and §4.3 (two gradients).
Statements only. `bounded_ratio` and `two_gradients` prove them. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section

/-- The gradient of a polynomial at a point. -/
def grad {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (x : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => MvPolynomial.eval x (MvPolynomial.pderiv i P)

/-- §4.1. The event is `R(P_z) ≤ k` with ties, written without division.
Constants are excluded, since for `P = 0` it always holds. -/
def BoundedRatio : Prop := ∀ D : ℕ, ∃ K : ℝ, 0 < K ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (η k : ℝ),
    P.totalDegree ≤ D → gvar P ≠ 0 → 0 < η → η < 1 → 1 ≤ k →
    (gauss ι).real {z | gmean (gslice η z P) ^ 2 ≤ k ^ 2 * gvar (gslice η z P)} ≤ K * k * √η

/-- §4.3. The right side is `F(arccos(1-η))`, for the arc `x_u = X cos u + Y sin u`. -/
def TwoGradients : Prop := ∀ D : ℕ, ∃ K : ℝ, 0 < K ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (δ η : ℝ),
    P.totalDegree ≤ D → 0 < δ → δ < 1 → 0 < η → η < 1 →
    (gauss ι).real {z | ¬ Planar δ (gslice η z P)} ≤
      K / δ ^ 2 * ((gauss ι).prod (gauss ι)).real {p | Mesh.badPair δ (grad P p.1)
        (grad P (rot (Real.arccos (1 - η)) p).1)}

end
end Sharp
