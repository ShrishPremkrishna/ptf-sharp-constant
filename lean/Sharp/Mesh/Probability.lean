import Sharp.Mesh.Count
import Mathlib.MeasureTheory.Integral.Prod

/-! Two independent projections. The estimates use only pairwise probabilities.
The normalized line distance is the smaller of disagreement and agreement. -/
namespace Sharp.Mesh
open MeasureTheory Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def rate (μ : Measure Ω) (f g : Ω → ℝ) : ℝ := ∫ x, changes (f x) (g x) ∂μ
def lineRate (μ : Measure Ω) (f g : Ω → ℝ) := min (rate μ f g) (1 - rate μ f g)

lemma rate_symm (μ : Measure Ω) (f g : Ω → ℝ) : rate μ f g = rate μ g f := by
  simp [rate, changes, eq_comm]

lemma lineRate_symm (μ : Measure Ω) (f g : Ω → ℝ) :
    lineRate μ f g = lineRate μ g f := by rw [lineRate, lineRate, rate_symm μ f g]

lemma lineRate_half (μ : Measure Ω) (f g : Ω → ℝ) : lineRate μ f g ≤ 1/2 := by
  unfold lineRate
  apply min_le_iff.mpr
  rcases le_total (rate μ f g) (1/2) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma changes_integrable {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => changes (f x) (g x)) μ := by
  have h : (fun x => changes (f x) (g x)) =
      {x | f x ≠ g x}.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases he : f x = g x <;> simp [indicator, changes, he]
  rw [h]
  exact (integrable_const _).indicator (measurableSet_eq_fun hf hg).compl

lemma rate_triangle {f g k : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hk : Measurable k) :
    rate μ f k ≤ rate μ f g + rate μ g k := by
  unfold rate
  rw [← integral_add (changes_integrable hf hg) (changes_integrable hg hk)]
  exact integral_mono (changes_integrable hf hk)
    ((changes_integrable hf hg).add (changes_integrable hg hk)) (fun _ => changes_triangle _ _ _)

def signed (f : Ω → ℝ) := ∀ x, f x = 1 ∨ f x = -1

lemma rate_sum {f g k : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (sf : signed f) (sg : signed g) (sk : signed k) :
    rate μ f g + rate μ g k + rate μ f k ≤ 2 := by
  have h := changes_integrable (μ := μ) hf hg
  have h' := changes_integrable (μ := μ) hg hk
  have h'' := changes_integrable (μ := μ) hf hk
  unfold rate
  rw [← integral_add h h', ← integral_add (h.fun_add h') h'']
  apply le_trans (b := ∫ _ : Ω, (2:ℝ) ∂μ) _ (by simp)
  apply integral_mono ((h.fun_add h').add h'') (integrable_const _)
  intro x
  rcases sf x with h₁ | h₁ <;> rcases sg x with h₂ | h₂ <;>
    rcases sk x with h₃ | h₃ <;> norm_num [changes, h₁, h₂, h₃]

lemma lineRate_triangle {f g k : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hk : Measurable k) (sf : signed f) (sg : signed g) (sk : signed k) :
    lineRate μ f k ≤ lineRate μ f g + lineRate μ g k := by
  have h₁ := rate_triangle (μ := μ) hf hg hk
  have h₂ := rate_triangle (μ := μ) hf hk hg
  have h₃ := rate_triangle (μ := μ) hg hf hk
  rw [rate_symm μ k g] at h₂
  rw [rate_symm μ g f] at h₃
  have h₄ := rate_sum (μ := μ) hf hg hk sf sg sk
  unfold lineRate
  rw [min_def (rate μ f g), min_def (rate μ g k)]
  split_ifs <;> rw [min_le_iff] <;> first | left; linarith | right; linarith

def productSign (f : Ω → ℝ) (x : Ω × Ω) := f x.1 * f x.2

lemma prodRate_eq (μ : Measure Ω) (f g : Ω → ℝ) :
    prodRate (lineRate μ f g) = prodRate (rate μ f g) := by
  unfold lineRate prodRate
  rw [min_def]
  split <;> ring

lemma product_rate {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (sf : signed f) (sg : signed g) :
    rate (μ.prod μ) (productSign f) (productSign g) = prodRate (lineRate μ f g) := by
  let A x := changes (f x) (g x)
  let B x := 1 - A x
  have hi : Integrable A μ := changes_integrable hf hg
  have hj : Integrable B μ := (integrable_const _).sub hi
  have he (x : Ω × Ω) : changes (productSign f x) (productSign g x) =
      A x.1 * B x.2 + B x.1 * A x.2 := by
    rcases sf x.1 with h₁|h₁ <;> rcases sf x.2 with h₂|h₂ <;>
      rcases sg x.1 with h₃|h₃ <;> rcases sg x.2 with h₄|h₄ <;>
      norm_num [changes, productSign, A, B, h₁, h₂, h₃, h₄]
  have hB : (∫ x, B x ∂μ) = 1 - ∫ x, A x ∂μ := by
    unfold B
    rw [integral_sub (integrable_const _) hi]
    simp
  rw [prodRate_eq]
  unfold rate
  simp only [he]
  rw [integral_add (hi.mul_prod hj) (hj.mul_prod hi), integral_prod_mul, integral_prod_mul, hB]
  unfold prodRate A
  ring

end
end Sharp.Mesh
