import Sharp.Transfer.Affine
import Sharp.Transfer.Spec

/-! Coefficients of a random affine substitution are measurable, so an
admissible test of it is measurable. -/
namespace Sharp.Transfer
open Finset MvPolynomial MeasureTheory
noncomputable section
variable {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma coeff_affine_measurable (A B : Ω → Fin n → ℝ) (hA : ∀ i, Measurable fun w => A w i)
    (hB : ∀ i, Measurable fun w => B w i) (P : MvPolynomial (Fin n) ℝ) :
    ∀ k, Measurable fun w => MvPolynomial.coeff k (affine (A w) (B w) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => intro k; simp [affine]
  | add p q hp hq =>
    intro k
    simp only [affine, map_add, coeff_add] at hp hq ⊢
    exact (hp k).add (hq k)
  | mul_X p i hp =>
    intro k
    have h (w) : affine (A w) (B w) (p * X i) =
        A w i • affine (A w) (B w) p + B w i • (affine (A w) (B w) p * X i) := by
      simp only [affine, map_mul, bind₁_X_right, mul_add, smul_eq_C_mul]
      ring
    simp only [h, coeff_add, coeff_smul, smul_eq_mul, coeff_mul_X']
    refine ((hA i).mul (hp k)).add ((hB i).mul ?_)
    split_ifs
    · exact hp _
    · exact measurable_const

/-- Indicator exponents. -/
def expo (J : Finset (Fin n)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

lemma expo_injective : Function.Injective (expo (n := n)) := by
  intro J K h
  ext i
  have := DFunLike.congr_fun h i
  simp only [expo, Finsupp.equivFunOnFinite_symm_apply_apply] at this
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ K <;> simp_all

lemma multi_expand {P : MvPolynomial (Fin n) ℝ} (hp : Multi P) :
    P = ∑ J : Finset (Fin n), MvPolynomial.coeff (expo J) P • monomial (expo J) (1:ℝ) := by
  classical
  have hs : P.support ⊆ univ.image (expo (n := n)) := by
    intro k hk
    refine mem_image.mpr ⟨univ.filter (fun i => k i = 1), mem_univ _, ?_⟩
    ext i
    have := hp k hk i
    simp only [expo, Finsupp.equivFunOnFinite_symm_apply_apply, mem_filter, mem_univ, true_and]
    split_ifs with h <;> omega
  conv_lhs => rw [P.as_sum]
  rw [sum_subset hs fun k _ hk => by rw [notMem_support_iff.mp hk, monomial_zero],
    sum_image fun _ _ _ _ h => expo_injective h]
  refine sum_congr rfl fun J _ => ?_
  rw [smul_monomial, smul_eq_mul, mul_one]

lemma test_measurable {F : SliceTest} (hF : AdmissibleTest d (@F))
    (A B : Ω → Fin n → ℝ) (hA : ∀ i, Measurable fun w => A w i)
    (hB : ∀ i, Measurable fun w => B w i) {P : MvPolynomial (Fin n) ℝ} (hp : Multi P) :
    Measurable fun w => F (affine (A w) (B w) P) := by
  have h := hF.meas (univ : Finset (Finset (Fin n)))
    (fun J w => MvPolynomial.coeff (expo J) (affine (A w) (B w) P)) (fun J => monomial (expo J) (1:ℝ))
    (fun J => coeff_affine_measurable A B hA hB P (expo J))
  simp only [← multi_expand (affine_multi _ _ hp)] at h
  exact h

end
end Sharp.Transfer
