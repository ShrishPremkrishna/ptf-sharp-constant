import Sharp.Influence
import Sharp.Subset
import Sharp.Lower.PlanarStatements

/-! Exact statements for §2.3 as a cost bound, and the sequence form of §3.7 which
implies `OneDim`. Statements only. -/
namespace Sharp
open Finset Filter Topology
open scoped BigOperators
noncomputable section

/-- A leaf is good if its ratio is at least `K` or all influences are at most `τ` times the
variance. Constants are good, by the first alternative. -/
def Good {n : ℕ} (K τ : ℝ) (q : Cube n → ℝ) : Prop :=
  K ^ 2 * variance q ≤ mean q ^ 2 ∨ ∀ i, energy q i ≤ τ * variance q

/-- §2.3 as a cost bound on the ambient cube, in the form used in §8.2. No tree appears.
`L` coordinates are fixed in each of `N` rounds and a round succeeds with probability `p`. -/
def TreeBound : Prop := ∀ (d : ℕ) (K τ : ℝ), 1 ≤ d → 1 ≤ K → 0 < τ → τ < 1 →
  ∃ (L : ℕ) (p : ℝ), 0 < p ∧ p ≤ 1 ∧ ∀ {n : ℕ} (q : Cube n → ℝ), HasDegree d q → ∀ G A : ℝ,
    0 ≤ G → (∀ r : Cube n → ℝ, HasDegree d r → Good K τ r → AS (signFn r) ≤ G) →
    (∀ r : Cube n → ℝ, HasDegree d r → AS (signFn r) ≤ A) →
    ∀ N : ℕ, AS (signFn q) ≤ N * L + G + (1 - p) ^ N * A

/-- §3.7 along sequences, for a fixed limit polynomial and nonnegative coefficients. -/
def OneDimSeq (d : ℕ) : Prop := ∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d →
  ∀ (t : ℕ → ℕ) (a : ∀ v, Fin (t v) → ℝ) (q : ∀ v, MvPolynomial (Fin (t v)) ℝ),
    Tendsto t atTop atTop → (∀ v i, 0 ≤ a v i) → (∀ v, ∑ i, a v i ^ 2 = 1) →
    (∀ τ : ℝ, 0 < τ → ∀ᶠ v in atTop, ∀ i, a v i ≤ τ) → (∀ v, (q v).totalDegree ≤ d) →
    Tendsto (fun v => 𝔼 x, (MvPolynomial.eval (coord x) (q v) - h.eval (clin (a v) x)) ^ 2)
      atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop, AS (threshold (q v)) ≤ (2 * nSum h + ε) * √(t v)

end
end Sharp
