import Sharp.Mask
import Sharp.Arc.TestsSpec
import Sharp.Lower.Multilinear

/-! Common interface of §7.3. These are definitions of propositions. -/
namespace Sharp
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- Ambient polynomial with the fixed coordinates replaced by constants. -/
def bslice {n : ℕ} (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.aeval (fun i => if i ∈ T then MvPolynomial.X i
    else MvPolynomial.C (coord z i)) P

def bavg {n : ℕ} (η : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ → ℝ) :=
  ∑ T, mask η T * 𝔼 z, F (bslice T z P)

/-- Each assertion is uniform in n and η. -/
structure RegularInput {n : ℕ} (d : ℕ) (τ : ℝ) (P : MvPolynomial (Fin n) ℝ) : Prop where
  degree : P.totalDegree ≤ d
  multi : Multi P
  var : gvar P = 1
  inf : ∀ i, gsq (MvPolynomial.pderiv i P) ≤ τ

abbrev SliceTest := ∀ {ι : Type} [Fintype ι], MvPolynomial ι ℝ → ℝ

structure AdmissibleTest (d : ℕ) (F : SliceTest) : Prop where
  line : TestsSpec.LineTest d (@F)
  bdd : ∃ B : ℝ, ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ), |F P| ≤ B
  symm : ∀ {ι : Type} [Fintype ι] (P : MvPolynomial ι ℝ) (s : ι → ℝ),
    (∀ i, s i = 1 ∨ s i = -1) → F (reflect s P) = F P
  meas : ∀ {ι J Ω : Type} [Fintype ι] [MeasurableSpace Ω] (S : Finset J)
    (c : J → Ω → ℝ) (Q : J → MvPolynomial ι ℝ), (∀ j, Measurable (c j)) →
    Measurable (fun x => F (∑ j ∈ S, c j x • Q j))

def SmoothTransfer : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ F : SliceTest, AdmissibleTest d (@F) →
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
      RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
      |bavg η P F - ∫ z, F (gslice η z P) ∂gauss (Fin n)| ≤ K * Real.sqrt τ

def SliceInfluences : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∃ K : ℝ, 0 < K ∧
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
      RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
      bavg η P (fun q => ∑ i, gsq (MvPolynomial.pderiv i q) ^ 2) ≤ K * τ

end
end Sharp
