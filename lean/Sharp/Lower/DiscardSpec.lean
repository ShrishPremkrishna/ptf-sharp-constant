import Sharp.Transfer.Spec

/-! Exact statements for §7.3. Nothing here is asserted. In each, the constant `C` depends on the
degree only and `K` on the degree and the displayed parameters. Neither depends on `n`, `η`, `τ`
or `P`. The event `R(q) ≤ k` is written `M(q)² ≤ k² V(q)`.
Inputs are `SmoothTransfer` and `SliceInfluences` in Transfer/Spec.lean and `BoundedRatio` in SliceStatements.lean. -/
namespace Sharp
open Finset MeasureTheory
noncomputable section

open Classical in
/-- Indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

/-- `small_norm`: `Pr(‖q‖² < a) ≤ C a^(1/(4d)) + K √τ`. -/
def SmallNorm : Prop := ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ K : ℝ, 0 < K ∧
  ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
    RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
    bavg η P (fun q => ind (gsq q < a)) ≤ C * a ^ (1 / (4 * d : ℝ)) + K * Real.sqrt τ

/-- `small_ratio`: `Pr(‖q‖² ≥ a, R(q) ≤ k) ≤ C k √η + K √τ`. -/
def SmallRatio : Prop := ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ a k : ℝ, 0 < a → 1 ≤ k →
  ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
    RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
    bavg η P (fun q => ind (a ≤ gsq q ∧ gmean q ^ 2 ≤ k ^ 2 * gvar q)) ≤
      C * k * Real.sqrt η + K * Real.sqrt τ

/-- `not_planar`: slices of ratio at most `k` that are not `δ`-planar. -/
def NotPlanar : Prop := ∀ d : ℕ, 1 ≤ d → ∀ a k δ : ℝ, 0 < a → 0 < k → 0 < δ →
  ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
    RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
    bavg η P (fun q => ind (a ≤ gsq q ∧ gmean q ^ 2 ≤ k ^ 2 * gvar q ∧ ¬ Planar δ q)) ≤
      (gauss (Fin n)).real {z | ¬ Planar (δ / 2) (gslice η z P)} + K * Real.sqrt τ

/-- `large_influence`: slices with an influence above `τ' ‖q‖²`. -/
def LargeInfluence : Prop := ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
  ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (a τ' τ η : ℝ), 0 < a → 0 < τ' →
    RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
    bavg η P (fun q => ind (a ≤ gsq q ∧ ∃ i, τ' * gsq q < gsq (MvPolynomial.pderiv i q))) ≤
      C * τ / (τ' * a) ^ 2

/-- `score_bound`: the average score of the slices with `‖q‖² ≥ a`. -/
def ScoreBound : Prop := ∀ d : ℕ, 1 ≤ d → ∀ a β θ ℓ : ℝ, 0 < a → 0 < θ → θ ≤ 1 → 0 < ℓ →
  ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (τ η : ℝ),
    RegularInput d τ P → 0 < τ → τ ≤ 1 → 0 < η → η < 1 →
    bavg η P (fun q => ind (a ≤ gsq q) * score β θ ℓ q) ≤
      Real.sqrt (1 + β ^ 2) * d * gphi 0 * Real.sqrt η + K * Real.sqrt τ

end
end Sharp
