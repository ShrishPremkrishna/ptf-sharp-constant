import Sharp.Lower.TestsLines
import Sharp.Lower.TestsMore
import Sharp.Arc.ScoreBasic
import Mathlib.MeasureTheory.Integral.Prod

/-! Tests in §7.3, the four tests are measurable in the coefficients. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι J Ω : Type} [Fintype ι] [MeasurableSpace Ω]

theorem ip_sum_smul (S : Finset J) (u v : J → ℝ) (Q R : J → MvPolynomial ι ℝ) :
    ip (∑ j ∈ S, u j • Q j) (∑ k ∈ S, v k • R k) =
      ∑ j ∈ S, ∑ k ∈ S, u j * (v k * ip (Q j) (R k)) := by
  classical
  rw [ip_sum_left]
  refine sum_congr rfl fun j _ => ?_
  rw [ip_smul, ip_sum_right, mul_sum]
  exact sum_congr rfl fun k _ => by rw [ip_comm, ip_smul, ip_comm]

omit [Fintype ι] in
theorem cval_sum_smul (β : ℝ) (S : Finset J) (u : J → ℝ) (Q : J → MvPolynomial ι ℝ)
    (w w' : ι → ℝ) : cval β (∑ j ∈ S, u j • Q j) w w' = ∑ j ∈ S, u j * cval β (Q j) w w' := by
  unfold cval
  rw [map_sum, Complex.re_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, Complex.real_smul, Complex.re_ofReal_mul]

variable (S : Finset J) {c : J → Ω → ℝ} (Q : J → MvPolynomial ι ℝ) (hc : ∀ j, Measurable (c j))
include hc

theorem measurable_ip_sum (R : J → MvPolynomial ι ℝ) :
    Measurable fun x => ip (∑ j ∈ S, c j x • Q j) (∑ j ∈ S, c j x • R j) := by
  simp only [ip_sum_smul]
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
    (hc j).mul ((hc k).mul_const _)

theorem measurable_gsq_sum : Measurable fun x => gsq (∑ j ∈ S, c j x • Q j) := by
  classical
  simp only [gsq_eq]; exact measurable_ip_sum S Q hc Q

theorem measurable_gmean_sum : Measurable fun x => gmean (∑ j ∈ S, c j x • Q j) := by
  classical
  simp only [gmean_eq_ip, ip_sum_left, ip_smul]
  exact Finset.measurable_sum _ fun j _ => (hc j).mul_const _

theorem measurable_gram_sum (i j : ι) : Measurable fun x => gram (∑ k ∈ S, c k x • Q k) i j := by
  have e : ∀ x, gram (∑ k ∈ S, c k x • Q k) i j =
      ip (∑ k ∈ S, c k x • MvPolynomial.pderiv i (Q k))
        (∑ k ∈ S, c k x • MvPolynomial.pderiv j (Q k)) := fun x => by
    unfold gram; simp only [map_sum, Derivation.map_smul]
  simp only [e]
  exact measurable_ip_sum S _ hc _

theorem measurable_genergy_sum : Measurable fun x => genergy (∑ k ∈ S, c k x • Q k) := by
  unfold genergy Matrix.trace
  simp only [Matrix.diag_apply]
  exact Finset.measurable_sum _ fun i _ => measurable_gram_sum S Q hc i i

theorem measurable_gramSq_sum : Measurable fun x => gramSq (∑ k ∈ S, c k x • Q k) := by
  simp only [gramSq_eq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_gram_sum S Q hc i j).pow_const 2

theorem measurable_testScore_sum (a β θ ℓ : ℝ) :
    Measurable fun x => testScore a β θ ℓ (∑ j ∈ S, c j x • Q j) := by
  have hN : Measurable fun x => Real.sqrt (gsq (∑ j ∈ S, c j x • Q j) + a) :=
    ((measurable_gsq_sum S Q hc).add_const a).sqrt
  have h1 : Measurable fun p : Ω × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) =>
      cval β (∑ j ∈ S, c j p.1 • Q j) p.2.2.1 p.2.1 := by
    simp only [cval_sum_smul]
    exact Finset.measurable_sum _ fun j _ => ((hc j).comp measurable_fst).mul
      ((continuous_fst.comp (continuous_pair β θ (Q j))).measurable.comp measurable_snd)
  have h2 : Measurable fun p : Ω × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) =>
      cval β (∑ j ∈ S, c j p.1 • Q j) (rot θ p.2.2).1 p.2.1 := by
    simp only [cval_sum_smul]
    exact Finset.measurable_sum _ fun j _ => ((hc j).comp measurable_fst).mul
      ((continuous_snd.comp (continuous_pair β θ (Q j))).measurable.comp measurable_snd)
  have h3 := (continuous_psi (ℓ / Real.sqrt 2)).measurable.comp
    ((h1.div (hN.comp measurable_fst)).prodMk (h2.div (hN.comp measurable_fst)))
  have : SFinite (gauss3 ι) := by unfold gauss3; infer_instance
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := gauss3 ι)).measurable.div_const _

omit hc in
theorem test_measurable : TestsSpec.TestMeasurable := by
  intro a k K δ β θ ℓ
  have hcut : Measurable cut := continuous_cut.measurable
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro ι J Ω _ _ S c Q hc
  · have h := measurable_gsq_sum S Q hc
    unfold testNorm
    exact (hcut.comp (((h.sub_const a).div (h.add_const a)).const_mul 3)).const_sub 1
  · have h := measurable_gsq_sum S Q hc
    have hm := measurable_gmean_sum S Q hc
    unfold testRatio gvar
    exact hcut.comp (((((h.sub (hm.pow_const 2)).const_mul (1 + 4 * k ^ 2)).sub h).div
      (h.add_const a)).const_mul _)
  · have h := measurable_gsq_sum S Q hc
    have hT := measurable_genergy_sum S Q hc
    have hS := measurable_gramSq_sum S Q hc
    unfold testPlanar
    exact hcut.comp (((((hT.pow_const 2).const_mul (1 - δ / 2)).sub hS).div
      ((h.add_const a).pow_const 2)).const_mul _)
  · exact measurable_testScore_sum S Q hc a β θ ℓ

end
end Sharp
