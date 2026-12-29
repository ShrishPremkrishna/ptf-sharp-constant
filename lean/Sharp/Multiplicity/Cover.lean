import Sharp.Multiplicity.Step
import Sharp.Multiplicity.Widths

/-! Reduction of the class partition in §3.6 to the two uniform estimates for
the low coordinates and the mismatch count. -/
namespace Sharp.Multiplicity
open Finset Real Filter Topology
open scoped BigOperators
noncomputable section

variable {n : ℕ → ℕ} {d : ℕ} {h : Polynomial ℝ} {a : Weights n} {q : Family n}

def LowBound (a : Weights n) (q : Family n) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ b : ℝ, 0 < b → b < 1/2 →
    ∀ᶠ v in atTop, cost (low (a v) b) (signFn (q v)) ≤ (A+1)*b * √(n v)

def MatchBound (a : Weights n) (q : Family n) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 0 < σ → σ < 1/2 →
    ∀ᶠ v in atTop, ∀ C : Finset (Fin (n v)), C.Nonempty →
      (∀ i ∈ C, ∀ j ∈ C, |a v i - a v j| ≤ σ / √(n v)) →
      (𝔼 i ∈ C, classMismatch C (q v) i) ≤ (B+1)*σ * √(C.card:ℝ)

theorem make_cover (W : Windows n) (ha : Inputs d h a q)
    (hl : LowBound a q) (hm : MatchBound a q) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (Cover W a q ε) := by
  obtain ⟨A,hA,hlo⟩ := hl
  obtain ⟨B,hB,hma⟩ := hm
  obtain ⟨b,hb,hb',hsmall⟩ := small_width ha.hd A B hA hB hε
  obtain ⟨hs, hs', hν, hdrop, hcount⟩ := widths hb hb'
  obtain ⟨τ,ht,hmax⟩ := ha.max_seq
  let C (k : Fin (width b (b^3))) (v : ℕ) := kept (a v) b (b^3) (b^6) k
  refine ⟨⟨width b (b^3), C, b^6 * b^2, by positivity,
    fun k v i hi => kept_lower hb hν hi, τ, ht,
    fun k v i hi => ⟨kept_positive hb hi, hmax v i⟩,
    fun S v => weight_le (a v) (ha.nonneg v) b (b^3) (b^6) (S v), ?_⟩⟩
  intro S
  rw [eventually_curry_iff]
  refine Eventually.of_forall fun κ => ?_
  filter_upwards [hlo b hb hb', hma (b^3) hs hs'] with v hlow hmatch
  have heach (k) :
      (𝔼 i ∈ C k v, classMismatch (C k v) (q v) i) ≤ (B+1)*b^3 * √((C k v).card:ℝ) := by
    rcases (C k v).eq_empty_or_nonempty with he|he
    · simp [he]
    exact hmatch _ he (fun i hi j hj => kept_close hb hs hi hj)
  have hm' := mismatch_sum (C := fun k => C k v) (kept_mass (a v) b (b^3) (b^6))
    (show 0 ≤ (B+1)*b^3 by positivity) heach
  have hbound := weighted_cover (a v) hb hs (b^6) (W v κ) (signFn (q v)) (S v)
  have hhigh := high_le ha.hd (a v) (ha.unit v) hb (ha.cap v)
  have hdiscard := discarded_le ha.hd (a v) b (b^3) hν (ha.cap v)
  have hA' := zero_le_one.trans (coarseConstant_ge_one ha.hd)
  have hd' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdrop hA')
    (sqrt_nonneg (n v))
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcount (show 0 ≤ B+1 by positivity)) (sqrt_nonneg (n v))
  have hε' := mul_le_mul_of_nonneg_right hsmall (sqrt_nonneg (n v))
  dsimp only [charge, part, C] at hm' ⊢
  linarith only [hbound, hlow, hhigh, hdiscard, hm', hd', hc', hε']

end
end Sharp.Multiplicity
