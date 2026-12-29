import Sharp.Lower.Statements

/-! Exact statements for §1.6 (Hermite identities) and the Gaussian part of §1.2.
Statements only, proved elsewhere in this folder. The index type is finite, the
space is `gauss ι`, and all polynomials are `MvPolynomial ι ℝ`. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- Monic Hermite polynomials for the standard normal law. -/
def He : ℕ → Polynomial ℝ
  | 0 => 1
  | l + 1 => Polynomial.X * He l - Polynomial.derivative (He l)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `He_ν(x) = ∏ᵢ He_{νᵢ}(xᵢ)`. -/
def HeM (ν : ι → ℕ) : MvPolynomial ι ℝ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i) (He (ν i))

/-- Multi-indices of total degree `l`. -/
def idx (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => range (l + 1)).filter fun ν => ∑ i, ν i = l

/-- Hermite coefficient. -/
def hcoef (Q : MvPolynomial ι ℝ) (ν : ι → ℕ) : ℝ :=
  (∫ x, MvPolynomial.eval x Q * MvPolynomial.eval x (HeM ν) ∂gauss ι) / ∏ i, ((ν i).factorial : ℝ)

/-- The part `Q_l` of `Q` at Hermite level `l`. -/
def level (l : ℕ) (Q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ ν ∈ idx ι l, hcoef Q ν • HeM ν

/-- Squared Gaussian norm. -/
def gsq (Q : MvPolynomial ι ℝ) : ℝ := ∫ x, MvPolynomial.eval x Q ^ 2 ∂gauss ι
end

section
variable (ι : Type) [Fintype ι] [DecidableEq ι]

def HermiteOrtho : Prop := ∀ ν μ : ι → ℕ,
  ∫ x, MvPolynomial.eval x (HeM ν) * MvPolynomial.eval x (HeM μ) ∂gauss ι =
    if ν = μ then ∏ i, ((ν i).factorial : ℝ) else 0

/-- Expansion into levels, as an identity of polynomials. -/
def HermiteExpand : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  Q = ∑ l ∈ range (D + 1), level l Q

def LevelDegree : Prop := ∀ (l : ℕ) (Q : MvPolynomial ι ℝ), (level l Q).totalDegree ≤ l

/-- Level zero is the mean. -/
def LevelZero : Prop := ∀ Q : MvPolynomial ι ℝ,
  level 0 Q = MvPolynomial.C (∫ x, MvPolynomial.eval x Q ∂gauss ι)

def LevelOrtho : Prop := ∀ (l m : ℕ) (P Q : MvPolynomial ι ℝ), l ≠ m →
  ∫ x, MvPolynomial.eval x (level l P) * MvPolynomial.eval x (level m Q) ∂gauss ι = 0

def HermiteNorm : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  gsq Q = ∑ l ∈ range (D + 1), gsq (level l Q)

/-- Gradient energy. -/
def HermiteGradient : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  ∑ i, gsq (MvPolynomial.pderiv i Q) = ∑ l ∈ range (D + 1), (l : ℝ) * gsq (level l Q)

/-- Noise, for real coefficients of either sign. -/
def HermiteNoise : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ x : ι → ℝ,
    ∫ y, MvPolynomial.eval (c • x + s • y) Q ∂gauss ι =
      ∑ l ∈ range (D + 1), c ^ l * MvPolynomial.eval x (level l Q)

/-- Complex noise. In §5.1 take `c = α` and `s = iβ`, where `α² = 1 + β²`. -/
def HermiteComplexMean : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  ∀ c s : ℂ, c ^ 2 + s ^ 2 = 1 → ∀ x : ι → ℝ,
    ∫ y, MvPolynomial.aeval (fun i => c * (x i : ℂ) + s * (y i : ℂ)) Q ∂gauss ι =
      ∑ l ∈ range (D + 1), c ^ l * (MvPolynomial.eval x (level l Q) : ℂ)

/-- Norm after a complex substitution. In §5.1 the factor is `1 + 2β²`. -/
def HermiteComplexNorm : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  ∀ c s : ℂ, c ^ 2 + s ^ 2 = 1 →
    ∫ z, ‖MvPolynomial.aeval (fun i => c * (z.1 i : ℂ) + s * (z.2 i : ℂ)) Q‖ ^ 2
        ∂(gauss ι).prod (gauss ι) =
      ∑ l ∈ range (D + 1), (‖c‖ ^ 2 + ‖s‖ ^ 2) ^ l * gsq (level l Q)

/-- Fourth moment of a Gaussian polynomial. -/
def GaussFourth : Prop := ∀ (D : ℕ) (Q : MvPolynomial ι ℝ), Q.totalDegree ≤ D →
  ∫ x, MvPolynomial.eval x Q ^ 4 ∂gauss ι ≤ 9 ^ D * gsq Q ^ 2
end

/-- Second moment lower tail, on any probability space, without division. -/
def LowerTail : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (U : Ω → ℝ), (∀ x, 0 ≤ U x) → MemLp U 2 μ →
    (∫ x, U x ∂μ) ^ 2 ≤ 4 * (∫ x, U x ^ 2 ∂μ) * μ.real {x | (∫ y, U y ∂μ) / 2 ≤ U x}

end
end Sharp
