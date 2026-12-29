import Sharp.Arc.Tests
import Sharp.Lower.Lindeberg

/-! Exact statements for the tests in §7.3. Nothing here is asserted. The proof of `def X` is the theorem
named in its comment. No multilinearity is needed. -/
namespace Sharp.TestsSpec
open MeasureTheory ProbabilityTheory Sharp
noncomputable section

/-- Along every line, `F` is a test with cubic remainder `L ‖H‖³`, uniformly in the dimension. -/
def LineTest (d : ℕ) (F : ∀ {ι : Type} [Fintype ι], MvPolynomial ι ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} [Fintype ι] (P H : MvPolynomial ι ℝ),
    P.totalDegree ≤ d → H.totalDegree ≤ d → Test (fun t => F (P + t • H)) (L * gnorm H ^ 3)

/-- `testNorm_events`. -/
def NormEvents : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (a : ℝ), 0 < a →
  0 ≤ testNorm a P ∧ testNorm a P ≤ 1 ∧ (gsq P ≤ a → testNorm a P = 1) ∧
    (2 * a ≤ gsq P → testNorm a P = 0)

/-- `testRatio_events`. The ratio `R(P) ≤ k` is written `M² ≤ k² V`. -/
def RatioEvents : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (a k : ℝ), 0 < a → 0 < k →
  0 ≤ testRatio a k P ∧ testRatio a k P ≤ 1 ∧
    (a ≤ gsq P → gmean P ^ 2 ≤ k ^ 2 * gvar P → testRatio a k P = 1) ∧
    (testRatio a k P ≠ 0 → gmean P ^ 2 < (2 * k) ^ 2 * gvar P)

/-- `testPlanar_events`. -/
def PlanarEvents : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (a K δ : ℝ), 0 < a →
  0 < K → 0 < δ → 0 ≤ testPlanar a K δ P ∧ testPlanar a K δ P ≤ 1 ∧
    (a ≤ gsq P → gmean P ^ 2 ≤ K ^ 2 * gvar P → ¬ Planar δ P → testPlanar a K δ P = 1) ∧
    (testPlanar a K δ P ≠ 0 → ¬ Planar (δ / 2) P)

/-- `testScore_events`. The upper bound by the rate is what `rate_slice` averages. -/
def ScoreEvents : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (a β θ ℓ : ℝ), 0 < a →
  0 < θ → 0 < ℓ → 0 ≤ testScore a β θ ℓ P ∧ testScore a β θ ℓ P ≤ rate β θ P ∧
    (a ≤ gsq P → score β θ ℓ P ≤ testScore a β θ ℓ P)

/-- `testNorm_line`, `testRatio_line`, `testPlanar_line`, `testScore_line`. -/
def NormLine : Prop := ∀ (d : ℕ) (a : ℝ), 0 < a → LineTest d fun P => testNorm a P
def RatioLine : Prop := ∀ (d : ℕ) (a k : ℝ), 0 < a → 0 < k → LineTest d fun P => testRatio a k P
def PlanarLine : Prop := ∀ (d : ℕ) (a K δ : ℝ), 0 < a → 0 < K → 0 < δ →
  LineTest d fun P => testPlanar a K δ P
def ScoreLine : Prop := ∀ (d : ℕ) (a β θ ℓ : ℝ), 0 < a → 0 < θ → 0 < ℓ →
  LineTest d fun P => testScore a β θ ℓ P

/-- `test_reflect`. Invariance under coordinate reflections. -/
def TestReflect : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (s : ι → ℝ),
  (∀ i, s i = 1 ∨ s i = -1) → ∀ a k K δ β θ ℓ : ℝ,
    testNorm a (reflect s P) = testNorm a P ∧ testRatio a k (reflect s P) = testRatio a k P ∧
    testPlanar a K δ (reflect s P) = testPlanar a K δ P ∧
    testScore a β θ ℓ (reflect s P) = testScore a β θ ℓ P

end
end Sharp.TestsSpec
