import Sharp.ClassSum
import Sharp.DegreeOps
import Sharp.Multiplicity.Difference

/-! A finite estimate uniform in the window and in the retained subset.
No division by the cardinality of a missing class. -/
namespace Sharp.Multiplicity
open Finset Polynomial
open scoped BigOperators
noncomputable section
variable {n d : ℕ} {C : Finset (Fin n)}

lemma mean_slope_error {q : Cube n → ℝ} (hq : HasDegree d q)
    (b : Fin n → ℝ) {L : ℝ} (hL : 0 < L)
    (hc : ∀ i ∈ C, L ≤ (C.card:ℝ) * b i ^ 2) :
    (𝔼 i ∈ C, 𝔼 x, (slope q i x / b i) ^ 2) ≤
      d * (𝔼 x, q x ^ 2) / L := by
  rw [le_div_iff₀ hL, expect_mul]
  calc
    _ ≤ 𝔼 i ∈ C, (C.card:ℝ) * energy q i := by
      refine expect_le_expect fun i hi => ?_
      apply (mul_le_mul_of_nonneg_left (hc i hi) (expect_nonneg fun _ _ => sq_nonneg _)).trans
      rw [mul_left_comm, expect_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply expect_le_expect
      intro x _
      rw [div_pow]
      have hn : b i ≠ 0 := by
        intro he
        have hbad := hc i hi
        rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hbad
        exact hL.not_ge hbad
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hn)).le
    _ = ∑ i ∈ C, energy q i := by rw [← mul_expect, card_mul_expect]
    _ ≤ ∑ i, energy q i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => energy_nonneg _ _)
    _ ≤ _ := hq.sum_energy_le.trans (mul_le_mul_of_nonneg_left
        (by rw [variance_eq]; exact sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _))

lemma class_slope_error (h : ℝ[X]) (hh : h.natDegree ≤ d) (q : Cube n → ℝ)
    (hq : HasDegree d q) (b : Fin n → ℝ) (hb : ∑ i, b i ^ 2 ≤ 1)
    (hne : C.Nonempty) {L τ : ℝ} (hL : 0 < L)
    (hc : ∀ i ∈ C, L ≤ (C.card:ℝ) * b i ^ 2)
    (ht : ∀ i ∈ C, 0 < b i ∧ b i ≤ τ) :
    (𝔼 i ∈ C, slopeError q (fun x => h.derivative.eval (clin b x)) b i) ≤
      2 * (d * (𝔼 x, (q x - h.eval (clin b x)) ^ 2) / L) + 2 * |differenceConstant h| * τ^2 := by
  let g (x : Cube n) := h.eval (clin b x)
  let g' (x : Cube n) := h.derivative.eval (clin b x)
  have hg : HasDegree d g := (HasDegree.linear b).polynomial h hh
  have h0 := mean_slope_error (hq.sub hg) b hL hc
  have h1 : (𝔼 i ∈ C, slopeError g g' b i) ≤ |differenceConstant h| * τ^2 := by
    apply expect_le hne
    intro i hi
    have hp := ht i hi
    exact (difference_second h b hb i hp.1.ne').trans
      (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hp.1.le hp.2 _) (sq_nonneg _) (abs_nonneg _))
  apply (expect_le_expect (s := C) fun i _ => slopeError_combine q g g' b i).trans
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, mul_assoc (2:ℝ) (|differenceConstant h|)]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
    (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- Choose a single auxiliary polynomial before the mask is sampled. For an
empty label choose the limiting derivative on the whole cube. -/
theorem select_class (h : ℝ[X]) (hh : h.natDegree ≤ d) (q : Cube n → ℝ)
    (hq : HasDegree d q) (b : Fin n → ℝ) (hb : ∑ i, b i ^ 2 ≤ 1)
    {L τ : ℝ} (hL : 0 < L)
    (hc : ∀ i ∈ C, L ≤ (C.card:ℝ) * b i ^ 2)
    (ht : ∀ i ∈ C, 0 < b i ∧ b i ≤ τ) :
    ∃ p : Cube n → ℝ, HasDegree d p ∧
      (𝔼 x, (p x - h.derivative.eval (clin b x)) ^ 2) ≤
        4 * (d * (𝔼 x, (q x - h.eval (clin b x)) ^ 2) / L) +
        4 * |differenceConstant h| * τ^2 ∧
      ∀ (W : EdgeWeight n) (S : Finset (Fin n)),
        W.localCost (S ∩ C) (signFn q) ≤ W.correlation (S ∩ C) (signFn q) (signFn p) +
          W.localCost (S ∩ C) (signFn p) + 4 * (𝔼 i ∈ C, classMismatch C q i) := by
  let g' (x : Cube n) := h.derivative.eval (clin b x)
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst C
    have hd := (Polynomial.natDegree_derivative_le h).trans (Nat.sub_le _ _)
    refine ⟨g', (HasDegree.linear b).polynomial _ (hd.trans hh), ?_, ?_⟩
    · have hp : 0 ≤ 𝔼 x, (q x - h.eval (clin b x))^2 := expect_nonneg fun _ _ => sq_nonneg _
      simp only [g', sub_self, zero_pow (by decide : 2 ≠ 0), expect_const_zero]
      positivity
    · intro W S
      simp [EdgeWeight.localCost, EdgeWeight.correlation]
  obtain ⟨k,hk,he,hm⟩ := pivot_local q g' b hC (fun i hi => (ht i hi).1)
  refine ⟨fun x => slope q k x / b k, (hq.slope k).div _, ?_, hm⟩
  have ha := class_slope_error h hh q hq b hb hC hL hc ht
  apply he.trans
  unfold g'
  linarith only [ha]

end
end Sharp.Multiplicity
