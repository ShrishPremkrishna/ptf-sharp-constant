import Sharp.Arc.Score

/-! Definitions for the tests in §7.3. All four tests divide by `‖P‖² + a`, not by `‖P‖²`, so they are
smooth on the whole coefficient space and need no separate cutoff near zero. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type} [Fintype ι]

/-- `tr Γ(P)`. -/
def genergy (P : MvPolynomial ι ℝ) : ℝ := (gram P).trace

/-- `tr Γ(P)²`. -/
def gramSq (P : MvPolynomial ι ℝ) : ℝ := (gram P * gram P).trace

/-- `F₀`: one for `‖P‖² ≤ a`, zero for `‖P‖² ≥ 2a`. -/
def testNorm (a : ℝ) (P : MvPolynomial ι ℝ) : ℝ := 1 - cut (3 * ((gsq P - a) / (gsq P + a)))

/-- `F_k`: detects a mean-to-sd ratio at most `k`. -/
def testRatio (a k : ℝ) (P : MvPolynomial ι ℝ) : ℝ :=
  cut (2 * (1 + k ^ 2) / (3 * k ^ 2) * (((1 + 4 * k ^ 2) * gvar P - gsq P) / (gsq P + a)))

/-- `F_np`: detects a slice that is not planar and has ratio at most `K`. -/
def testPlanar (a K δ : ℝ) (P : MvPolynomial ι ℝ) : ℝ :=
  cut (8 * (1 + K ^ 2) ^ 2 / δ *
    (((1 - δ / 2) * genergy P ^ 2 - gramSq P) / (gsq P + a) ^ 2))

/-- `F_Φ`: the smooth score with norm `√(‖P‖² + a)` and width `ℓ/√2`. -/
def testScore (a β θ ℓ : ℝ) (P : MvPolynomial ι ℝ) : ℝ :=
  (∫ p, psi (ℓ / Real.sqrt 2) (cval β P p.2.1 p.1 / Real.sqrt (gsq P + a))
    (cval β P (rot θ p.2).1 p.1 / Real.sqrt (gsq P + a)) ∂gauss3 ι) / (θ * cstar)

omit [Fintype ι] in
/-- Reflection of the variables by signs `s`. -/
def reflect (s : ι → ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (s i) * MvPolynomial.X i) P

end
end Sharp
