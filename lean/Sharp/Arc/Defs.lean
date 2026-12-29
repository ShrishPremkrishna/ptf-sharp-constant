import Sharp.Statement
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Definitions used by the arc, rotation and displacement lemmas (§§1.3–1.5, 5.3). -/
namespace Sharp
open Polynomial MeasureTheory
noncomputable section

/-- `f` is a real trigonometric polynomial of degree at most `m`. After multiplication
by `exp (i m u)` it is an ordinary polynomial of degree at most `2m` in `exp (i u)`. -/
def IsTrig (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2 * m ∧
    ∀ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * u) ^ m = p.eval (Complex.exp (Complex.I * u))

/-- A vector curve all of whose continuous linear functionals are trigonometric
polynomials of degree at most `m`. Linear maps preserve this by definition. -/
def IsTrigV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (f : ℝ → E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, IsTrig m fun u => L (f u)

/-- Rotation of a pair of vectors. Its first component is `x cos s + y sin s`. -/
def rot {ι : Type*} (s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => p.1 i * Real.cos s + p.2 i * Real.sin s,
   fun i => p.2 i * Real.cos s - p.1 i * Real.sin s)

/-- The standard normal density. -/
def gphi (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- The distinct real zeros at which a nonzero real polynomial changes sign,
that is, its zeros of odd multiplicity. -/
def changeZeros (H : ℝ[X]) : Finset ℝ := H.roots.toFinset.filter fun r => Odd (H.rootMultiplicity r)

/-- `Z(H)` of §5.3: density summed over distinct sign-changing real zeros. -/
def zSum (H : ℝ[X]) : ℝ := ∑ r ∈ changeZeros H, gphi r

/-- `N(h)` of §3: density summed over real zeros counted with multiplicity. -/
def nSum (h : ℝ[X]) : ℝ := (h.roots.map gphi).sum

/-- The real polynomial `x ↦ Re h(√(1+β²) x + i β y)`. -/
def displaced (h : ℝ[X]) (β y : ℝ) : ℝ[X] :=
  let q : ℂ[X] := (h.map (algebraMap ℝ ℂ)).comp
    (C ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) * X + C (Complex.I * (β * y : ℝ)))
  ∑ k ∈ Finset.range (q.natDegree + 1), monomial k (q.coeff k).re

end
end Sharp
