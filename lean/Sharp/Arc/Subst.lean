import Sharp.Arc.Score
import Sharp.Arc.Displace
import Sharp.Arc.Rotation
import Sharp.Arc.Gauss
import Sharp.Lower.GaussLinear

/-! Algebra of the substitutions in §5: real parts of complex affine substitutions are real
polynomials of the same degree, and all evaluations are continuous. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι κ : Type}

/-- Coefficientwise real part. -/
def rePart (Q : MvPolynomial κ ℂ) : MvPolynomial κ ℝ :=
  ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re

theorem eval_rePart (Q : MvPolynomial κ ℂ) (y : κ → ℝ) :
    MvPolynomial.eval y (rePart Q) = (MvPolynomial.eval (fun k => (y k : ℂ)) Q).re := by
  rw [rePart, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  have : (∏ i ∈ m.support, ((y i : ℂ)) ^ m i) = ((∏ i ∈ m.support, y i ^ m i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.re_mul_ofReal]

theorem totalDegree_rePart (Q : MvPolynomial κ ℂ) : (rePart Q).totalDegree ≤ Q.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

theorem totalDegree_aeval_le (P : MvPolynomial ι ℝ) {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : ι → MvPolynomial κ A) (hL : ∀ i, (L i).totalDegree ≤ 1) :
    (MvPolynomial.aeval L P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (algebraMap ℝ (MvPolynomial κ A) (P.coeff m)).totalDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ A (MvPolynomial κ A), MvPolynomial.algebraMap_eq]
    exact MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (MvPolynomial.le_totalDegree hm)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hL i)).trans (mul_one _).le)

theorem eval_aeval_complex (P : MvPolynomial ι ℝ) (L : ι → MvPolynomial κ ℂ) (y : κ → ℂ) :
    MvPolynomial.eval y (MvPolynomial.aeval L P) =
      MvPolynomial.aeval (fun i => MvPolynomial.eval y (L i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℝ ℂ
      (MvPolynomial κ ℂ), MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

/-- Real parts of complex affine substitutions are real polynomials. -/
theorem exists_rePoly (P : MvPolynomial ι ℝ) (L : ι → MvPolynomial κ ℂ)
    (hL : ∀ i, (L i).totalDegree ≤ 1) : ∃ R : MvPolynomial κ ℝ,
      R.totalDegree ≤ P.totalDegree ∧ ∀ y : κ → ℝ, MvPolynomial.eval y R =
        (MvPolynomial.aeval (fun i => MvPolynomial.eval (fun k => (y k : ℂ)) (L i)) P).re :=
  ⟨rePart (MvPolynomial.aeval L P), (totalDegree_rePart _).trans (totalDegree_aeval_le P L hL),
    fun y => by rw [eval_rePart, eval_aeval_complex]⟩

theorem totalDegree_affine (a b : ℂ) (k : κ) :
    (MvPolynomial.C a * MvPolynomial.X k + MvPolynomial.C b : MvPolynomial κ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- `y ↦ Re P(c y + b)` is a polynomial. -/
theorem exists_affineRe (P : MvPolynomial ι ℝ) (c : ℝ) (b : ι → ℂ) : ∃ R : MvPolynomial ι ℝ,
    R.totalDegree ≤ P.totalDegree ∧ ∀ y : ι → ℝ, MvPolynomial.eval y R =
      (MvPolynomial.aeval (fun i => ((c * y i : ℝ) : ℂ) + b i) P).re := by
  obtain ⟨R, hR, h⟩ := exists_rePoly P
    (fun i => MvPolynomial.C (c : ℂ) * MvPolynomial.X i + MvPolynomial.C (b i))
    (fun i => totalDegree_affine _ _ i)
  refine ⟨R, hR, fun y => ?_⟩
  rw [h]
  simp

/-- For fixed `w'`, `cval` is a polynomial in `w`. -/
theorem exists_cval_poly (β : ℝ) (q : MvPolynomial ι ℝ) (w' : ι → ℝ) : ∃ R : MvPolynomial ι ℝ,
    R.totalDegree ≤ q.totalDegree ∧ ∀ w, MvPolynomial.eval w R = cval β q w w' :=
  exists_affineRe q _ _

theorem continuous_aeval_comp {X : Type*} [TopologicalSpace X] (P : MvPolynomial ι ℝ)
    (f : X → ι → ℂ) (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => MvPolynomial.aeval (f x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hf i)

theorem continuous_cval_comp {X : Type*} [TopologicalSpace X] (β : ℝ) (q : MvPolynomial ι ℝ)
    (f g : X → ι → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => cval β q (f x) (g x) := by
  refine Complex.continuous_re.comp (continuous_aeval_comp q _ fun i => ?_)
  have h1 : Continuous fun x => f x i := (continuous_apply i).comp hf
  have h2 : Continuous fun x => g x i := (continuous_apply i).comp hg
  fun_prop

theorem eval_gslice (η : ℝ) (z w : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval w (gslice η z P) =
      MvPolynomial.eval (Real.sqrt (1 - η) • z + Real.sqrt η • w) P := by
  have h := MvPolynomial.comp_aeval_apply (R := ℝ) (fun i => MvPolynomial.C (Real.sqrt (1 - η) * z i) +
    MvPolynomial.C (Real.sqrt η) * MvPolynomial.X i) (MvPolynomial.aeval w) P
  rw [gslice, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  refine h.trans ?_
  change _ = MvPolynomial.aeval _ P
  congr 2
  funext i
  simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem totalDegree_gslice (η : ℝ) (z : ι → ℝ) (P : MvPolynomial ι ℝ) :
    (gslice η z P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le P _ fun i => ?_
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_C _).le.trans zero_le_one) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- The substitution applied to a slice. -/
theorem cval_gslice (β η : ℝ) (z w w' : ι → ℝ) (P : MvPolynomial ι ℝ) :
    cval β (gslice η z P) w w' = (MvPolynomial.aeval (fun i =>
      ((Real.sqrt (1 - η) * z i + Real.sqrt η * (Real.sqrt (1 + β ^ 2) * w i) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt η * (β * w' i) : ℝ) : ℂ)) P).re := by
  unfold cval gslice
  rw [MvPolynomial.comp_aeval_apply]
  congr 3
  funext i
  simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

variable [Fintype ι]

theorem totalDegree_ridge (a : ι → ℝ) (h : Polynomial ℝ) :
    (ridge a h).totalDegree ≤ h.natDegree := by
  rw [ridge, Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
  refine le_trans (Nat.mul_le_mul_left k (?_ : _ ≤ 1)) (by
    rw [mul_one]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  classical
  exact linP_degree a

theorem cval_ridge (β : ℝ) (a : ι → ℝ) (h : Polynomial ℝ) (w w' : ι → ℝ) :
    cval β (ridge a h) w w' = (displaced h β (lin a w')).eval (lin a w) := by
  rw [eval_displaced, cval, ridge, ← Polynomial.aeval_algHom_apply, Polynomial.eval_map_algebraMap]
  congr 3
  simp only [linP, map_sum, map_smul, MvPolynomial.aeval_X, Complex.real_smul,
    lin, Finset.mul_sum, Complex.ofReal_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem lin_rot (a : ι → ℝ) (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    lin a (rot θ p).1 = lin a p.1 * Real.cos θ + lin a p.2 * Real.sin θ := by
  simp only [lin, rot, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_lin (a : ι → ℝ) : Continuous (lin a) := by unfold lin; fun_prop

theorem measurePreserving_rot_gauss (s : ℝ) :
    MeasurePreserving (rot s) ((gauss ι).prod (gauss ι)) ((gauss ι).prod (gauss ι)) :=
  rot_gaussian s

end
end Sharp
