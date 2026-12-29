import Sharp.Degree
import Sharp.Lower.Multilinear

/-! Multilinearity and substitution in a hybrid input. -/
namespace Sharp.Transfer
open MvPolynomial Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {P : MvPolynomial ι ℝ}

lemma derivative_support (i : ι) {k : ι →₀ ℕ} (hk : k ∈ (pderiv i P).support) :
    k + Finsupp.single i 1 ∈ P.support := by
  rw [MvPolynomial.mem_support_iff] at hk ⊢
  rw [coeff_pderiv] at hk
  exact left_ne_zero_of_mul hk

lemma derivative_multi (hp : Multi P) (i : ι) : Multi (pderiv i P) := by
  intro k hk j
  have h := hp _ (derivative_support i hk) j
  rw [Finsupp.add_apply] at h
  omega

lemma second_zero (hp : Multi P) (i : ι) : pderiv i (pderiv i P) = 0 := by
  ext k
  rw [MvPolynomial.coeff_zero]
  by_contra h
  have hk := MvPolynomial.mem_support_iff.mpr h
  have he := hp _ (derivative_support i (derivative_support i hk)) i
  simp at he

lemma support_down {i : ι} {k : ι →₀ ℕ} (hk : k ∈ P.support) (hi : k i ≠ 0) :
    k - Finsupp.single i 1 ∈ (pderiv i P).support := by
  rw [MvPolynomial.mem_support_iff] at hk ⊢
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi]
  exact mul_ne_zero hk (by positivity)

lemma multi_of_second (h : ∀ i, pderiv i (pderiv i P) = 0) : Multi P := by
  intro k hk i
  by_contra! hi
  have hj : (k - Finsupp.single i 1 : ι →₀ ℕ) i ≠ 0 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hm := support_down (support_down hk (show k i ≠ 0 by omega)) hj
  simp [h i] at hm

lemma independent_eval {i : ι} (h : pderiv i P = 0) (x y : ι → ℝ)
    (he : ∀ j, j ≠ i → x j = y j) :
    eval x P = eval y P := by
  rw [eval_eq, eval_eq]
  refine sum_congr rfl fun k hk => ?_
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by
    intro hij
    subst j
    have hw := support_down hk (Finsupp.mem_support_iff.mp hj)
    simp [h] at hw
  rw [he j hji]

/-- Exact affine dependence on one input, with no division. -/
lemma difference_eval (hp : Multi P) (i : ι) (x y : ι → ℝ)
    (he : ∀ j, j ≠ i → x j = y j) :
    eval x P - eval y P = (x i - y i) * eval x (pderiv i P) := by
  have hs : pderiv i (P - X i * pderiv i P) = 0 := by
    rw [map_sub, pderiv_mul, second_zero hp]
    simp
  have hf := independent_eval hs x y he
  have hg := independent_eval (second_zero hp i) x y he
  rw [map_sub, map_sub, map_mul, map_mul, eval_X, eval_X, ← hg] at hf
  linarith

def affine (a b : ι → ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  bind₁ (fun i => C (a i) + b i • X i) P

lemma degree_affine (a b : ι → ℝ) (P : MvPolynomial ι ℝ) :
    (affine a b P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_bind_linear
  intro i
  apply (totalDegree_add _ _).trans
  exact max_le (by simp) ((totalDegree_smul_le _ _).trans (totalDegree_X _).le)

lemma eval_affine (a b x : ι → ℝ) (P : MvPolynomial ι ℝ) :
    eval x (affine a b P) = eval (fun i => a i + b i * x i) P := by
  unfold affine
  change aeval x (bind₁ _ P) = _
  rw [aeval_bind₁]
  simp [aeval_eq_eval, smul_eval]

lemma derivative_affine (a b : ι → ℝ) (P : MvPolynomial ι ℝ) (i : ι) :
    pderiv i (affine a b P) = b i • affine a b (pderiv i P) := by
  unfold affine
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => simp only [map_add, ih, jh, smul_add]
  | mul_X p j ih =>
    have hx : pderiv i (C (a j) + b j • (X j : MvPolynomial ι ℝ)) = b i • pderiv i (X j) := by
      by_cases h : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne h]
    have hc : bind₁ (fun k => C (a k) + b k • (X k : MvPolynomial ι ℝ)) (pderiv i (X j)) =
        pderiv i (X j) := by
      by_cases h : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne h]
    rw [map_mul, pderiv_mul, ih, bind₁_X_right, hx, pderiv_mul, map_add, map_mul, map_mul,
      bind₁_X_right, hc, smul_add, smul_mul_assoc, mul_smul_comm]

lemma affine_multi (a b : ι → ℝ) (hp : Multi P) : Multi (affine a b P) := by
  apply multi_of_second
  intro i
  rw [derivative_affine, Derivation.map_smul, derivative_affine, second_zero hp]
  simp [affine]

end
end Sharp.Transfer
