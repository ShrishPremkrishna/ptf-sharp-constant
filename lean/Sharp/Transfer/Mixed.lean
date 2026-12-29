import Sharp.Fourth
import Sharp.Lower.GaussFourth
import Sharp.Lower.GradPair

/-! Mixed fourth moments from the two scalar fourth-moment inequalities.
The factor 9^(2d) suffices in the comparison step of §7.3. -/
namespace Sharp.Transfer
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [Fintype ι]

lemma integral_expect (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    (∫ w, 𝔼 i, f i w ∂μ) = 𝔼 i, ∫ w, f i w ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum _ (fun i _ => hf i)]

lemma integrable_expect (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun w => 𝔼 i, f i w) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun i _ => hf i).div_const _

lemma fourth_cs (q r : ι → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hq : (𝔼 i, q i ^ 4) ≤ A * (𝔼 i, q i ^ 2)^2)
    (hr : (𝔼 i, r i ^ 4) ≤ A * (𝔼 i, r i ^ 2)^2) :
    (𝔼 i, q i ^ 2 * r i ^ 2) ≤ A * ((𝔼 i, q i ^ 2) * 𝔼 i, r i ^ 2) := by
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun i => q i ^ 2) (fun i => r i ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by rfl] at hc
  have hq0 : 0 ≤ 𝔼 i, q i ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hr0 : 0 ≤ 𝔼 i, r i ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply hc.trans
  exact (mul_le_mul hq hr (expect_nonneg fun _ _ => by positivity)
    (by positivity)).trans (le_of_eq (by ring))

lemma averaged_second_sq [SFinite μ] (f : ι → Ω → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hi : ∀ i, Integrable (fun w => f i w ^ 2) μ)
    (hf : ∀ w, (𝔼 i, f i w ^ 4) ≤ A * (𝔼 i, f i w ^ 2)^2) :
    (𝔼 i, (∫ w, f i w ^ 2 ∂μ)^2) ≤ A * (𝔼 i, ∫ w, f i w ^ 2 ∂μ)^2 := by
  let g (i : ι) (w : Ω) := f i w ^ 2
  let avg (w : Ω) := 𝔼 i, g i w
  have hg : Integrable avg μ := integrable_expect g hi
  let pair (i : ι) (w : Ω × Ω) := g i w.1 * g i w.2
  have hp (i) : Integrable (pair i) (μ.prod μ) := (hi i).mul_prod (hi i)
  have h := integral_mono (integrable_expect pair hp) ((hg.mul_prod hg).const_mul A)
    (fun w => fourth_cs (fun i => f i w.1) (fun i => f i w.2) ha (hf _) (hf _))
  rw [integral_expect _ hp, integral_const_mul, integral_prod_mul] at h
  have e (i) : (∫ w, pair i w ∂μ.prod μ) = (∫ w, f i w ^ 2 ∂μ)^2 :=
    (integral_prod_mul (g i) (g i)).trans (pow_two _).symm
  have e' : (∫ w, avg w ∂μ) = 𝔼 i, ∫ w, f i w ^ 2 ∂μ := integral_expect g hi
  change (𝔼 i, ∫ w, pair i w ∂μ.prod μ) ≤ A * ((∫ w, avg w ∂μ) * ∫ w, avg w ∂μ) at h
  simp only [e, e'] at h
  rwa [← pow_two] at h

lemma mixed_fourth [SFinite μ] (f : ι → Ω → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : ∀ i, Integrable (fun w => f i w ^ 2) μ)
    (hj : ∀ i, Integrable (fun w => f i w ^ 4) μ)
    (hf : ∀ w, (𝔼 i, f i w ^ 4) ≤ A * (𝔼 i, f i w ^ 2)^2)
    (hw : ∀ i, (∫ w, f i w ^ 4 ∂μ) ≤ B * (∫ w, f i w ^ 2 ∂μ)^2) :
    (∫ w, 𝔼 i, f i w ^ 4 ∂μ) ≤ B * A * (∫ w, 𝔼 i, f i w ^ 2 ∂μ)^2 := by
  rw [integral_expect _ hj, integral_expect _ hi, mul_assoc]
  apply (expect_le_expect (s := univ) (fun i _ => hw i)).trans
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (averaged_second_sq f ha hi hf) hb

end
end Sharp.Transfer
