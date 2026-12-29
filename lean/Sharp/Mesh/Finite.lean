import Sharp.Mesh.Grid
import Sharp.Mesh.Path
import Sharp.Mesh.Separation

/-! §§4.4–4.5. A pointwise inequality between the number of half-arc witnesses,
the mean projected path length and the excess of the mean product-sign path.
It remains valid if a curve has zeros away from its midpoint. -/
namespace Sharp.Mesh
open MeasureTheory Finset
noncomputable section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "ν" => gauss (Fin n)

def singlePath (l : ℕ) (t : ℝ) (f : ℝ → V) :=
  path ν (fun j => cut (f (node l t j))) (steps l)

def pairExcess (m : ℕ) (t : ℝ) (f : ℝ → V) :=
  excess ((ν).prod ν) (fun j => productSign (cut (f (node m t j)))) (steps m)

lemma pairExcess_nonneg (m : ℕ) (t : ℝ) (f : ℝ → V) : 0 ≤ pairExcess m t f := by
  apply excess_nonneg
  intro j
  exact ((measurable_cut _).comp measurable_fst).mul ((measurable_cut _).comp measurable_snd)

lemma cut_bad {x y : V} {δ : ℝ} (hd : 0 < δ) (h : badPair δ x y) :
    smallRect (Real.sqrt (δ/2)) ≤ rate ν (cut x) (cut y) := by
  obtain ⟨hx,hy,hs⟩ := h
  have hfar : far (Real.sqrt (δ/2)) x y := by
    refine ⟨norm_pos_iff.mpr hy, ?_⟩
    have hx' := norm_pos_iff.mpr hx
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx')
    rw [transverse_sq, mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hs
  exact (separation_lower (by positivity) hx hfar).trans (min_le_left _ _)

lemma path_of_bad {l : ℕ} {t δ : ℝ} {f : ℝ → V} (hd : 0 < δ)
    (hne : (badIndices l f t δ).Nonempty) :
    smallRect (Real.sqrt (δ/2)) ≤ singlePath l t f := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨hi',hb⟩ := mem_badIndices.mp hi
  apply (cut_bad hd hb).trans
  exact rate_le_path (μ := ν) (f := fun j => cut (f (node l t j)))
    (fun _ => measurable_cut _) (Nat.le_add_right _ _)
    (show i+half l ≤ 2 * half l by omega)

lemma excess_of_many {m l : ℕ} {f : ℝ → V} {t δ : ℝ} (hf : IsTrigV m f)
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < δ) (hm : f (t/2) ≠ 0)
    (hn : 2*m+1 ≤ (badIndices l f t δ).card) :
    smallRect (gridGain m l δ) ^ 2 ≤ pairExcess m t f := by
  obtain ⟨i,j,hi,hj,hN,h₁,h₂⟩ := grid_detect hf ht ht1 hd hm hn
  have hr := gridGain_pos m l hd
  refine double_excess (f := fun k => cut (f (node m t k))) (fun _ => measurable_cut _)
    (fun _ => signed_cut _) hi.le hj.le hN (smallRect_pos hr).le ?_ ?_
  · rw [node_mid, lineRate_symm]
    exact separation_lower hr hm h₁
  · rw [node_mid]
    exact separation_lower hr hm h₂

theorem finite_count {m : ℕ} (l : ℕ) {f : ℝ → V} {t δ : ℝ} (hf : IsTrigV m f)
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < δ) (hm : f (t/2) ≠ 0) :
    ((badIndices l f t δ).card : ℝ) ≤
      (2*m / smallRect (Real.sqrt (δ/2))) * singlePath l t f +
      ((half l:ℝ) / smallRect (gridGain m l δ)^2) * pairExcess m t f := by
  have hp := smallRect_pos (show 0 < Real.sqrt (δ/2) by positivity)
  have hq := sq_pos_of_pos (smallRect_pos (gridGain_pos m l hd))
  have hs : 0 ≤ singlePath l t f := path_nonneg _ _ _
  have he := pairExcess_nonneg m t f
  by_cases hn : 2*m+1 ≤ (badIndices l f t δ).card
  · apply le_add_of_nonneg_of_le (by positivity)
    have hb : (badIndices l f t δ).card ≤ half l := by
      classical
      unfold badIndices
      exact (card_filter_le _ _).trans (card_range _).le
    apply (show ((badIndices l f t δ).card:ℝ) ≤ half l by exact_mod_cast hb).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (excess_of_many hf ht ht1 hd hm hn) (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rcases (badIndices l f t δ).eq_empty_or_nonempty with hz | hn'
    · rw [hz, card_empty, Nat.cast_zero]
      positivity
    have hb : (badIndices l f t δ).card ≤ 2*m := by omega
    apply (show ((badIndices l f t δ).card:ℝ) ≤ 2*m by exact_mod_cast hb).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (path_of_bad hd hn') (by positivity)

end
end Sharp.Mesh
