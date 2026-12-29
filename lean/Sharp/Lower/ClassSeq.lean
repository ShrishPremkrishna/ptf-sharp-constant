import Sharp.Lower.ClassMismatch
import Sharp.Multiplicity.Window

/-! The two class estimates for the sequences of §3.6. The conclusions unfold to
`LowBound a q` and `MatchBound a q` of `Sharp/Multiplicity/Cover.lean`. -/
namespace Sharp.Multiplicity
open Finset Filter Topology
open scoped BigOperators
noncomputable section
variable {n : ℕ → ℕ} {d : ℕ} {h : Polynomial ℝ} {a : Weights n} {q : Family n}

theorem Inputs.close (H : Inputs d h a q) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ v in atTop, 𝔼 x, (q v x - h.eval (clin (a v) x)) ^ 2 ≤ τ :=
  (H.approx.eventually (gt_mem_nhds hτ)).mono fun _ h => h.le

theorem low_bound (H : Inputs d h a q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℝ, 0 < b → b < 1/2 → ∀ᶠ v in atTop,
      cost (univ.filter fun i => a v i < b / √(n v : ℝ)) (signFn (q v)) ≤ (A+1)*b * √(n v) := by
  obtain ⟨C, hC, hlow⟩ := low_class d H.hd h H.nonzero H.degree
  refine ⟨C, hC.le, fun b hb hb2 => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := hlow b hb hb2 b hb
  filter_upwards [H.small τ hτ, H.close hτ] with v h1 h2
  have k := ht (n v) (a v) (q v) (H.unit v) (H.nonneg v) h1 (H.cap v) h2
  rw [show (C + 1) * b = C * b + b by ring]
  exact k

theorem match_bound (H : Inputs d h a q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 0 < σ → σ < 1/2 →
      ∀ᶠ v in atTop, ∀ C : Finset (Fin (n v)), C.Nonempty →
        (∀ i ∈ C, ∀ j ∈ C, |a v i - a v j| ≤ σ / √(n v)) →
        (𝔼 i ∈ C, classMismatch C (q v) i) ≤ (B+1)*σ * √(C.card:ℝ) := by
  obtain ⟨B, hB, hmatch⟩ := class_bound d H.hd h H.nonzero H.degree
  refine ⟨B, hB.le, fun σ hσ hσ2 => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := hmatch σ hσ hσ2 σ hσ
  filter_upwards [H.small τ hτ, H.close hτ] with v h1 h2 C hC hgap
  have k := ht (n v) (a v) (q v) (H.unit v)
    (fun i => by rw [abs_of_nonneg (H.nonneg v i)]; exact h1 i) (H.cap v) h2 C hC hgap
  rw [show (B + 1) * σ = B * σ + σ by ring]
  exact k

#print axioms low_bound
#print axioms match_bound
end
end Sharp.Multiplicity
