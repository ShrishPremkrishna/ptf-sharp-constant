import Sharp.Mesh.Probability

namespace Sharp.Mesh
open MeasureTheory Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def twice (f g h : Ω → ℝ) := {x | f x ≠ g x ∧ f x = h x}

lemma measurable_twice {f g h : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet (twice f g h) :=
  (measurableSet_eq_fun hf hg).compl.inter (measurableSet_eq_fun hf hh)

lemma twice_rate {f g h : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (sf : signed f) (sg : signed g) (sh : signed h) :
    2 * μ.real (twice f g h) = rate μ f g + rate μ g h - rate μ f h := by
  have he (x : Ω) : 2 * (twice f g h).indicator (1 : Ω → ℝ) x =
      changes (f x) (g x) + changes (g x) (h x) - changes (f x) (h x) := by
    rcases sf x with h₁ | h₁ <;> rcases sg x with h₂ | h₂ <;>
      rcases sh x with h₃ | h₃ <;>
      norm_num [twice, indicator, changes, h₁, h₂, h₃]
  have hi := changes_integrable (μ := μ) hf hg
  have hj := changes_integrable (μ := μ) hg hh
  unfold rate
  rw [← integral_indicator_one (measurable_twice hf hg hh), ← integral_const_mul,
    ← integral_add hi hj, ← integral_sub (hi.fun_add hj) (changes_integrable hf hh)]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

lemma product_measurable {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (productSign f) :=
  (hf.comp measurable_fst).mul (hf.comp measurable_snd)

omit [MeasurableSpace Ω] in
lemma product_signed {f : Ω → ℝ} (sf : signed f) : signed (productSign f) := by
  intro x
  rcases sf x.1 with h₁|h₁ <;> rcases sf x.2 with h₂|h₂ <;>
    norm_num [productSign, h₁, h₂]

lemma product_twice {f g h : Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (sf : signed f) (sg : signed g) (sh : signed h)
    (ha : r ≤ lineRate μ f g) (hb : r ≤ lineRate μ g h) :
    r^2/2 ≤ (μ.prod μ).real (twice (productSign f) (productSign g) (productSign h)) := by
  have he := twice_rate (μ := μ.prod μ) (product_measurable hf) (product_measurable hg)
    (product_measurable hh) (product_signed sf) (product_signed sg) (product_signed sh)
  rw [product_rate hf hg sf sg, product_rate hg hh sg sh, product_rate hf hh sf sh] at he
  have hp := prodRate_excess hr ha hb (lineRate_half μ f g) (lineRate_half μ g h)
    (lineRate_half μ f h) (lineRate_triangle hf hg hh sf sg sh)
  linarith

/-- A uniform lower bound from two well-separated pairs, without any
assumption on the intermediate nodes. -/
theorem mesh_probability (f : ℕ → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (sf : ∀ i, signed (f i)) {r : ℝ} (hr : 0 ≤ r)
    {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N)
    (ha : r ≤ lineRate μ (f a) (f b)) (hb : r ≤ lineRate μ (f b) (f c)) :
    r^2/2 ≤ (μ.prod μ).real {x | changes (productSign (f 0) x) (productSign (f N) x) + 2 ≤
      count (fun j => productSign (f j) x) N} := by
  apply (product_twice hr (hf a) (hf b) (hf c) (sf a) (sf b) (sf c) ha hb).trans
  refine measureReal_mono ?_
  intro x hx
  exact two_extra (fun j => productSign (f j) x) hab hbc hc hx.1 hx.2

end
end Sharp.Mesh
