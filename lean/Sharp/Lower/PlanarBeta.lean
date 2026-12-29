import Sharp.Lower.Planar
import Sharp.Arc.Displace

/-! §6.2 with the choice of `β` from §5.3. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Every small `β` has displacement error at most `ξ`. -/
theorem exists_beta (d : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧
    ∀ β : ℝ, 0 < β → β ≤ β₀ → ∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d →
      nSum h - ξ ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1 := by
  obtain ⟨K, hK, hdisp⟩ := displacement d
  refine ⟨min 1 ((ξ / K) ^ 2), lt_min one_pos (by positivity), min_le_left _ _,
    fun β h0 h1 h hh hd => ?_⟩
  have h2 := (hdisp h hh hd β h0 (h1.trans (min_le_left _ _))).2
  have h3 : √β ≤ ξ / K := Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (min_le_right _ _)⟩
  have h4 : K * √β ≤ ξ := by rw [mul_comm]; exact (le_div_iff₀ hK).1 h3
  linarith

/-- The uniform planar estimate as used in §8.1, at every small `β`. -/
theorem planar_small_beta (d : ℕ) (hd : 1 ≤ d) (hone : OneDim d) (hmean : LargeMean d)
    (ξ : ℝ) (hξ : 0 < ξ) : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∃ θ ℓ δ τ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < ℓ ∧ 0 < δ ∧ δ < 1 ∧ 0 < τ ∧ τ < 1 ∧
        ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ), Multi q → q.totalDegree ≤ d → Planar δ q →
          (∀ i, gsq (MvPolynomial.pderiv i q) ≤ τ * gsq q) →
          AS (threshold q) / (2 * √n) ≤ score β θ ℓ q + 2 * ξ := by
  obtain ⟨β₀, h0, h1, h⟩ := exists_beta d ξ hξ
  exact ⟨β₀, h0, h1, fun β hb hb1 =>
    planar_uniform d hd hone hmean ξ β hξ hb (hb1.trans h1) (h β hb hb1)⟩

#print axioms planar_small_beta
end
end Sharp
