import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi

/-! The target uses all real polynomials. No multilinearity assumption. -/
namespace Sharp
open Filter Finset
open scoped BigOperators
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def coord (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else -1
def flip (i : Fin n) (x : Cube n) : Cube n := Function.update x i (!(x i))
def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

def threshold (p : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  sgn (MvPolynomial.eval (coord x) p)

def changes (a b : ℝ) : ℝ := if a = b then 0 else 1

def influence (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  𝔼 x, changes (f x) (f (flip i x))

def cost (S : Finset (Fin n)) (f : Cube n → ℝ) : ℝ := ∑ i ∈ S, influence f i

def AS (f : Cube n → ℝ) : ℝ := cost univ f

/-- An eventual uniform upper bound and a matching family of witnesses. -/
def SharpBound (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      AS (threshold p) ≤ (d * Real.sqrt (2 / Real.pi) + ε) * Real.sqrt n) ∧
    (∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      (d * Real.sqrt (2 / Real.pi) - ε) * Real.sqrt n ≤ AS (threshold p))

end
end Sharp
