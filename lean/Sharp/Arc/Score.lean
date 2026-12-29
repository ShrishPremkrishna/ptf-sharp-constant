import Sharp.Arc.Defs
import Sharp.Lower.Direction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Definitions for §5: the complex substitution, crossing rates and smooth scores. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type}

/-- `Q_q(w,w') = Re q(√(1+β²) w + i β w')`. -/
def cval (β : ℝ) (q : MvPolynomial ι ℝ) (w w' : ι → ℝ) : ℝ :=
  (MvPolynomial.aeval (fun i => ((Real.sqrt (1 + β ^ 2) * w i : ℝ) : ℂ) +
    Complex.I * ((β * w' i : ℝ) : ℂ)) q).re

/-- The smooth cutoff `J`. It is 0 on `(-∞,0]` and 1 on `[1,∞)`. -/
def cut (x : ℝ) : ℝ := Real.smoothTransition x

/-- The smooth minorant of strict opposite signs at width `ℓ`. -/
def psi (ℓ u v : ℝ) : ℝ := cut (u / ℓ) * cut (-v / ℓ) + cut (-u / ℓ) * cut (v / ℓ)

/-- `c_* = √(2/π)`. -/
def cstar : ℝ := Real.sqrt (2 / Real.pi)

variable [Fintype ι]

/-- Gaussian norm. -/
def gnorm (q : MvPolynomial ι ℝ) : ℝ := Real.sqrt (∫ x, MvPolynomial.eval x q ^ 2 ∂gauss ι)

/-- The law of `(w', (X, Y))`. -/
def gauss3 (ι : Type) [Fintype ι] : Measure ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) :=
  (gauss ι).prod ((gauss ι).prod (gauss ι))

/-- The unsmoothed crossing rate `R*_θ(q)`. -/
def rate (β θ : ℝ) (q : MvPolynomial ι ℝ) : ℝ :=
  (gauss3 ι).real {p | cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0} / (θ * cstar)

/-- The smooth score `Φ_{θ,ℓ}(q)`. It is zero at `q = 0` since division by zero is zero. -/
def score (β θ ℓ : ℝ) (q : MvPolynomial ι ℝ) : ℝ :=
  (∫ p, psi ℓ (cval β q p.2.1 p.1 / gnorm q) (cval β q (rot θ p.2).1 p.1 / gnorm q)
    ∂gauss3 ι) / (θ * cstar)

omit [Fintype ι] in
/-- The Gaussian slice `P_z(w) = P(√(1-η) z + √η w)`, as a polynomial in `w`. -/
def gslice (η : ℝ) (z : ι → ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (Real.sqrt (1 - η) * z i) +
    MvPolynomial.C (Real.sqrt η) * MvPolynomial.X i) P

end
end Sharp
