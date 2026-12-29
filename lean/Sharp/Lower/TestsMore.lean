import Sharp.Arc.TestsSpec

/-! Boundedness and measurability statements for the tests in §7.3. -/
namespace Sharp.TestsSpec
open MeasureTheory ProbabilityTheory Sharp
noncomputable section

/-- `test_bound`. -/
def TestBound : Prop := ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (a k K δ β θ ℓ : ℝ),
  |testNorm a P| ≤ 1 ∧ |testRatio a k P| ≤ 1 ∧ |testPlanar a K δ P| ≤ 1 ∧
    (0 < θ → 0 < ℓ → |testScore a β θ ℓ P| ≤ 1 / (θ * cstar))

/-- `F` is measurable along finite combinations with measurable coefficients. -/
def MeasTest (F : ∀ {ι : Type} [Fintype ι], MvPolynomial ι ℝ → ℝ) : Prop :=
  ∀ {ι J Ω : Type} [Fintype ι] [MeasurableSpace Ω] (S : Finset J) (c : J → Ω → ℝ)
    (Q : J → MvPolynomial ι ℝ), (∀ j, Measurable (c j)) →
    Measurable (fun x => F (∑ j ∈ S, c j x • Q j))

/-- `test_measurable`. -/
def TestMeasurable : Prop := ∀ a k K δ β θ ℓ : ℝ,
  MeasTest (fun P => testNorm a P) ∧ MeasTest (fun P => testRatio a k P) ∧
    MeasTest (fun P => testPlanar a K δ P) ∧ MeasTest (fun P => testScore a β θ ℓ P)

end
end Sharp.TestsSpec
