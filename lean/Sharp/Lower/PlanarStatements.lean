import Sharp.Arc.Score
import Sharp.Fourier
import Sharp.Lower.Multilinear

/-! Exact statements for §6.2. Statements only. `OneDim` is §3.7 in a form without
sequences, `LargeMean` is §2.2 with exponent two. `planar_uniform` derives
`PlanarUniform` from these two. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- §3.7 for a fixed limit polynomial. Regularity `|a i| ≤ τ` of a unit vector already
forces a large dimension. -/
def OneDim (d : ℕ) : Prop := ∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d → ∀ ε : ℝ, 0 < ε →
  ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (a : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ),
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) → q.totalDegree ≤ d →
    𝔼 x, (MvPolynomial.eval (coord x) q - h.eval (clin a x)) ^ 2 ≤ τ →
    AS (threshold q) ≤ (2 * nSum h + ε) * √n

/-- §2.2. The square of the mean times the cost is at most a multiple of the variance. -/
def LargeMean (d : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ),
  q.totalDegree ≤ d → mean (fun x => MvPolynomial.eval (coord x) q) ^ 2 * AS (threshold q) ≤
    C * variance (fun x => MvPolynomial.eval (coord x) q) * √n

/-- §6.2. No lower bound on the dimension is needed, since regularity implies one unless
the variance is small. The condition on `β` is the conclusion of §5.3 with error `ξ`. -/
def PlanarUniform (d : ℕ) : Prop := ∀ ξ β : ℝ, 0 < ξ → 0 < β → β ≤ 1 →
  (∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d →
    nSum h - ξ ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1) →
  ∃ θ ℓ δ τ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < ℓ ∧ 0 < δ ∧ δ < 1 ∧ 0 < τ ∧ τ < 1 ∧
    ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ), Multi q → q.totalDegree ≤ d → Planar δ q →
      (∀ i, gsq (MvPolynomial.pderiv i q) ≤ τ * gsq q) →
      AS (threshold q) / (2 * √n) ≤ score β θ ℓ q + 2 * ξ

end
end Sharp
