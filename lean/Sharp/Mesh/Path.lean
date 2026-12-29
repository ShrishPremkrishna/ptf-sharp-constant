import Sharp.Mesh.Probability

/-! Expected path length and the excess over endpoint disagreement. -/
namespace Sharp.Mesh
open MeasureTheory Finset
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def path (μ : Measure Ω) (f : ℕ → Ω → ℝ) (N : ℕ) :=
  ∑ i ∈ range N, rate μ (f i) (f (i+1))

def excess (μ : Measure Ω) (f : ℕ → Ω → ℝ) (N : ℕ) :=
  path μ f N - rate μ (f 0) (f N)

lemma rate_nonneg (μ : Measure Ω) (f g : Ω → ℝ) : 0 ≤ rate μ f g := by
  apply integral_nonneg
  intro x
  change (0:ℝ) ≤ changes (f x) (g x)
  unfold changes
  split <;> norm_num

lemma path_nonneg (μ : Measure Ω) (f : ℕ → Ω → ℝ) (N : ℕ) : 0 ≤ path μ f N :=
  sum_nonneg fun _ _ => rate_nonneg _ _ _

lemma path_interval {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    {a b : ℕ} (hab : a ≤ b) : path μ f a + rate μ (f a) (f b) ≤ path μ f b := by
  induction b, hab using Nat.le_induction with
  | base => simp [rate, changes]
  | succ k _ ih =>
    rw [show path μ f (k+1) = path μ f k + rate μ (f k) (f (k+1)) from sum_range_succ _ _]
    linarith [rate_triangle (μ := μ) (hf a) (hf k) (hf (k+1))]

lemma rate_le_path {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    {a b N : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    rate μ (f a) (f b) ≤ path μ f N := by
  linarith [path_interval (μ := μ) hf hab, path_interval (μ := μ) hf hb,
    path_nonneg μ f a, rate_nonneg μ (f b) (f N)]

lemma excess_nonneg {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (N : ℕ) :
    0 ≤ excess μ f N := sub_nonneg.mpr (rate_le_path hf (Nat.zero_le N) le_rfl)

lemma path_excess {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i))
    {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N) :
    rate μ (f a) (f b) + rate μ (f b) (f c) - rate μ (f a) (f c) ≤ excess μ f N := by
  unfold excess
  linarith [rate_le_path (μ := μ) hf (Nat.zero_le a) le_rfl,
    path_interval (μ := μ) hf hab, path_interval (μ := μ) hf hbc, path_interval (μ := μ) hf hc,
    rate_triangle (μ := μ) (hf 0) (hf a) (hf N), rate_triangle (μ := μ) (hf a) (hf c) (hf N)]

theorem double_excess {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (sf : ∀ i, signed (f i))
    {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N)
    {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ lineRate μ (f a) (f b)) (hb : r ≤ lineRate μ (f b) (f c)) :
    r^2 ≤ excess (μ.prod μ) (fun i => productSign (f i)) N := by
  have hp := path_excess (μ := μ.prod μ) (f := fun i => productSign (f i))
    (fun i => ((hf i).comp measurable_fst).mul ((hf i).comp measurable_snd)) hab hbc hc
  rw [product_rate (hf a) (hf b) (sf a) (sf b), product_rate (hf b) (hf c) (sf b) (sf c),
    product_rate (hf a) (hf c) (sf a) (sf c)] at hp
  exact (prodRate_excess hr ha hb (lineRate_half μ _ _) (lineRate_half μ _ _)
    (lineRate_half μ _ _) (lineRate_triangle (hf a) (hf b) (hf c) (sf a) (sf b) (sf c))).trans hp

end
end Sharp.Mesh
