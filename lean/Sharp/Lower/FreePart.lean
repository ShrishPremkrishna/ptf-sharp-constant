import Sharp.Lower.Rename
import Sharp.Lower.UpperSpec
import Sharp.Dominance
import Sharp.Influence

/-! The restriction of a multilinear polynomial as a polynomial in its free variables only, and
the multilinear representative of a cube function. -/
namespace Sharp
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

/-! ### Multilinear polynomials -/

theorem multi_iff {ι : Type} (P : MvPolynomial ι ℝ) : Multi P ↔ ∀ i, P.degreeOf i ≤ 1 := by
  simp only [Multi, MvPolynomial.degreeOf_le_iff]
  exact ⟨fun h i m hm => h m hm i, fun h m hm i => h i m hm⟩

theorem multi_one {ι : Type} : Multi (1 : MvPolynomial ι ℝ) := by
  rw [multi_iff]; intro i; simp [MvPolynomial.degreeOf_one]

/-- The cube function of a polynomial. -/
def cubeFn (P : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ := MvPolynomial.eval (coord x) P

theorem mean_cubeFn {P : MvPolynomial (Fin n) ℝ} (h : Multi P) : mean (cubeFn P) = gmean P := by
  rw [gmean_eq_ip, ← cip_multi h multi_one]
  unfold mean cip cubeFn; simp

theorem variance_cubeFn {P : MvPolynomial (Fin n) ℝ} (h : Multi P) :
    variance (cubeFn P) = gvar P := by
  rw [variance_eq, mean_cubeFn h, gvar, gsq_eq, ← cip_multi h h]
  unfold cip cubeFn; simp only [pow_two]

theorem hasDegree_cubeFn {P : MvPolynomial (Fin n) ℝ} (h : P.totalDegree ≤ d) :
    HasDegree d (cubeFn P) := ⟨P, h, fun _ => rfl⟩

theorem threshold_eq (P : MvPolynomial (Fin n) ℝ) : threshold P = signFn (cubeFn P) := rfl

/-! ### The free part -/

/-- The slice as a polynomial in the free variables. -/
def rslice (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin T.card) ℝ :=
  MvPolynomial.aeval (fun i => if hi : i ∈ T then MvPolynomial.X (T.equivFin ⟨i, hi⟩)
    else MvPolynomial.C (coord z i)) P

/-- The inclusion of the free variables. -/
def freeInc (T : Finset (Fin n)) (j : Fin T.card) : Fin n := (T.equivFin.symm j).val

theorem freeInc_injective (T : Finset (Fin n)) : Function.Injective (freeInc T) :=
  Subtype.val_injective.comp T.equivFin.symm.injective

theorem rename_rslice (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.rename (freeInc T) (rslice T z P) = bslice T z P := by
  unfold rslice bslice
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i ∈ T
  · simp [hi, freeInc]
  · simp [hi]

theorem cubeFn_rslice (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    cubeFn (rslice T z P) = restrict T z (cubeFn P) := by
  funext y
  unfold cubeFn restrict rslice
  rw [eval_subst]
  congr 2
  funext i
  by_cases hi : i ∈ T
  · simp [hi, coord, fill]
  · simp [hi, coord, fill]

theorem totalDegree_rslice (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    (rslice T z P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le P _ fun i => ?_
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp

theorem multi_rslice (T : Finset (Fin n)) (z : Cube n) {P : MvPolynomial (Fin n) ℝ}
    (h : Multi P) : Multi (rslice T z P) := by
  classical
  rw [multi_iff]
  intro j
  unfold rslice
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [show algebraMap ℝ (MvPolynomial (Fin T.card) ℝ) = MvPolynomial.C from rfl,
    MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have hb : ∀ i, MvPolynomial.degreeOf j ((if hi : i ∈ T then MvPolynomial.X (T.equivFin ⟨i, hi⟩)
      else MvPolynomial.C (coord z i) : MvPolynomial (Fin T.card) ℝ) ^ m i) ≤
      if i = freeInc T j then 1 else 0 := by
    intro i
    refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    by_cases hi : i ∈ T
    · rw [dif_pos hi, MvPolynomial.degreeOf_X]
      by_cases hj : j = T.equivFin ⟨i, hi⟩
      · have : i = freeInc T j := by rw [hj]; simp [freeInc]
        rw [if_pos hj, if_pos this, mul_one]; exact h m hm i
      · rw [if_neg hj, mul_zero]; exact Nat.zero_le _
    · rw [dif_neg hi, MvPolynomial.degreeOf_C, mul_zero]; exact Nat.zero_le _
  refine (sum_le_sum fun i _ => hb i).trans ?_
  rw [sum_ite_eq' univ (freeInc T j)]; simp

/-- Fixed variables of a slice cost nothing. -/
theorem as_slice (T : Finset (Fin n)) (z : Cube n) (f : Cube n → ℝ) :
    AS (slice T z f) = AS (restrict T z f) := by
  rw [as_restrict]
  unfold AS cost
  refine (sum_subset (subset_univ T) fun i _ hi => ?_).symm
  simp [influence, slice, splice_flip_of_notMem hi, changes]

theorem as_slice_threshold (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    AS (slice T z (threshold P)) = AS (threshold (rslice T z P)) := by
  rw [as_slice, threshold_eq, threshold_eq, cubeFn_rslice]; rfl

/-! ### The multilinear representative -/

/-- `∑_J q_J x^J`. -/
def mrep (q : Cube n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ J : Finset (Fin n), coeff q J • ∏ i ∈ J, MvPolynomial.X i

theorem cubeFn_mrep (q : Cube n → ℝ) : cubeFn (mrep q) = q := by
  funext x
  conv_rhs => rw [← expansion q x]
  unfold cubeFn mrep walsh
  simp [map_sum, MvPolynomial.smul_eval, map_prod]

theorem multi_mrep (q : Cube n → ℝ) : Multi (mrep q) := by
  classical
  rw [multi_iff]
  intro j
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun J _ => ?_)
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  simp only [MvPolynomial.degreeOf_X]
  rw [sum_ite_eq]
  split_ifs <;> simp

theorem totalDegree_mrep {q : Cube n → ℝ} (h : HasDegree d q) : (mrep q).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun J _ => ?_
  by_cases hJ : d < J.card
  · rw [h.coeff_zero hJ, zero_smul]; simp
  · refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    simpa using not_lt.1 hJ

theorem pderiv_prod_X (J : Finset (Fin n)) (i : Fin n) :
    MvPolynomial.pderiv i (∏ j ∈ J, MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
      if i ∈ J then ∏ j ∈ J.erase i, MvPolynomial.X j else 0 := by
  classical
  have h0 : ∀ S : Finset (Fin n), i ∉ S →
      MvPolynomial.pderiv i (∏ j ∈ S, MvPolynomial.X j : MvPolynomial (Fin n) ℝ) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hi
      rw [mem_insert, not_or] at hi
      rw [prod_insert ha, Derivation.leibniz, ih hi.2, MvPolynomial.pderiv_X_of_ne (Ne.symm hi.1)]
      simp
  split_ifs with hi
  · rw [← mul_prod_erase J _ hi, Derivation.leibniz, h0 _ (notMem_erase i J),
      MvPolynomial.pderiv_X_self]
    simp
  · exact h0 J hi

theorem slope_walsh (J : Finset (Fin n)) (i : Fin n) (x : Cube n) :
    (walsh J (Function.update x i true) - walsh J (Function.update x i false)) / 2 =
      if i ∈ J then ∏ j ∈ J.erase i, coord x j else 0 := by
  have hc : ∀ (S : Finset (Fin n)) (b : Bool), i ∉ S →
      ∏ j ∈ S, coord (Function.update x i b) j = ∏ j ∈ S, coord x j := fun S b hS =>
    prod_congr rfl fun j hj => by
      have : j ≠ i := fun h => hS (h ▸ hj)
      simp [coord, this]
  unfold walsh
  split_ifs with hi
  · rw [← mul_prod_erase J _ hi, ← mul_prod_erase J _ hi, hc _ _ (notMem_erase i J),
      hc _ _ (notMem_erase i J)]
    simp [coord]
  · rw [hc _ _ hi, hc _ _ hi]; simp

theorem slope_mrep (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    slope q i x = cubeFn (MvPolynomial.pderiv i (mrep q)) x := by
  unfold slope cubeFn mrep
  rw [← expansion q (Function.update x i true), ← expansion q (Function.update x i false),
    ← sum_sub_distrib, sum_div, map_sum, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sub, mul_div_assoc, slope_walsh, Derivation.map_smul, pderiv_prod_X,
    MvPolynomial.smul_eval]
  split_ifs <;> simp

theorem multi_pderiv {ι : Type} {P : MvPolynomial ι ℝ} (h : Multi P) (i : ι) :
    Multi (MvPolynomial.pderiv i P) := by
  classical
  intro m hm j
  have h1 : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  rw [MvPolynomial.coeff_pderiv] at h1
  have h2 := h _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul h1)) j
  rw [Finsupp.add_apply] at h2
  omega

theorem energy_mrep (q : Cube n → ℝ) (i : Fin n) :
    gsq (MvPolynomial.pderiv i (mrep q)) = energy q i := by
  have h := multi_pderiv (multi_mrep q) i
  rw [gsq_eq, ← cip_multi h h]
  unfold cip energy
  simp only [slope_mrep, cubeFn, pow_two]

end
end Sharp
