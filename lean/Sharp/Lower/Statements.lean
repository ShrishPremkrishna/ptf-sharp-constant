import Sharp.Statement
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact statements of the packages L (lower bound), G (products of standard
Gaussians) and B (limit theorem for regular linear forms). Statements only.
Each `def X : Prop` here is proved elsewhere in this folder as `theorem x : X`.
Limits are stated uniformly: for each error there is a bound on the largest
coefficient which works for every dimension and every coefficient vector. -/
namespace Sharp
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-! ## L -/

/-- The lower half of `SharpBound d`. -/
def LowerBound (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      (d * Real.sqrt (2 / Real.pi) - ε) * Real.sqrt n ≤ AS (threshold p)

/-! ## G. The index type is any finite type, usually `Fin n`. -/

/-- Independent standard normal coordinates. -/
def gauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The linear form with coefficients `a`. -/
def lin {ι : Type*} [Fintype ι] (a x : ι → ℝ) : ℝ := ∑ i, a i * x i

/-- The standard normal density. -/
def phi (r : ℝ) : ℝ := gaussianPDFReal 0 1 r

/-- Moments of one standard normal: `E g^(2l)`. -/
def evenMoment (l : ℕ) : ℝ := (2 * l).factorial / (2 ^ l * l.factorial)

def GaussMoments : Prop :=
  ∀ l : ℕ, ∫ x, x ^ (2 * l) ∂gaussianReal 0 1 = evenMoment l ∧
    ∫ x, x ^ (2 * l + 1) ∂gaussianReal 0 1 = 0

section G
variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Law of a linear form. -/
def GaussLin : Prop :=
  ∀ a : ι → ℝ, (gauss ι).map (lin a) = gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))

/-- Invariance under orthogonal matrices, hence under permutations and signs. -/
def GaussOrthogonal : Prop :=
  ∀ U ∈ Matrix.orthogonalGroup ι ℝ, MeasurePreserving U.mulVec (gauss ι) (gauss ι)

/-- Simultaneous rotation of two independent copies. -/
def GaussRotate : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => (c • z.1 + s • z.2, -s • z.1 + c • z.2))
      ((gauss ι).prod (gauss ι)) ((gauss ι).prod (gauss ι))

/-- A mixture of two independent copies, as in a Gaussian slice. -/
def GaussMix : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => c • z.1 + s • z.2)
      ((gauss ι).prod (gauss ι)) (gauss ι)

/-- Splitting off the coordinate in a unit direction. -/
def GaussSplit : Prop :=
  ∀ a : ι → ℝ, ∑ i, a i ^ 2 = 1 →
    MeasurePreserving (fun z : ℝ × (ι → ℝ) => z.1 • a + (z.2 - lin a z.2 • a))
      ((gaussianReal 0 1).prod (gauss ι)) (gauss ι)

/-- Every polynomial has all finite absolute moments. -/
def GaussPolyMemLp : Prop :=
  ∀ (p : MvPolynomial ι ℝ) (q : ENNReal), q ≠ ⊤ →
    MemLp (fun x => MvPolynomial.eval x p) q (gauss ι)

/-- The zero set of a nonzero polynomial is null. -/
def GaussPolyNull : Prop :=
  ∀ p : MvPolynomial ι ℝ, p ≠ 0 → gauss ι {x | MvPolynomial.eval x p = 0} = 0

/-- Integration by parts for polynomials. -/
def GaussParts : Prop :=
  ∀ (p : MvPolynomial ι ℝ) (i : ι),
    ∫ x, x i * MvPolynomial.eval x p ∂gauss ι =
      ∫ x, MvPolynomial.eval x (MvPolynomial.pderiv i p) ∂gauss ι

end G

/-! ## B, Lemma 3.1 -/

/-- The linear form on the sign cube. -/
def clin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ := lin a (coord x)

/-- Moment bounds, for all coefficient vectors in the unit ball. -/
def CubeMoments : Prop :=
  ∀ (l n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 →
    𝔼 x, clin a x ^ (2 * l) ≤ evenMoment l ∧ 𝔼 x, clin a x ^ (2 * l + 1) = 0

/-- Convergence of moments. -/
def MomentLimit : Prop :=
  ∀ (l : ℕ) (ε : ℝ), 0 < ε → ∃ τ > 0, ∀ (n : ℕ) (a : Fin n → ℝ),
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) → |𝔼 x, clin a x ^ (2 * l) - evenMoment l| ≤ ε

/-- The limit theorem on all intervals, open, closed, half-infinite or empty. -/
def IntervalLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ > 0, ∀ (n : ℕ) (a : Fin n → ℝ),
    1 / 4 ≤ ∑ i, a i ^ 2 → ∑ i, a i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) →
      ∀ s : Set ℝ, s.OrdConnected →
        |𝔼 x, s.indicator 1 (clin a x) -
          (gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2))).real s| ≤ ε

/-- The correlation limit, uniform in the threshold and in the subset `U`.
The sign convention at a zero coefficient does not matter. -/
def CorrelationLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ > 0, ∀ (n : ℕ) (a : Fin n → ℝ),
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) → ∀ (r : ℝ) (U : Finset (Fin n)),
      |𝔼 x, sgn (clin a x - r) * ((∑ i ∈ U, sgn (a i) * coord x i) / Real.sqrt n) -
        2 * phi r * ((∑ i ∈ U, |a i|) / Real.sqrt n)| ≤ ε

end
end Sharp
