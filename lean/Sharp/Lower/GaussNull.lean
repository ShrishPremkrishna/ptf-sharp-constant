import Sharp.Lower.GaussLinear
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The zero set of a nonzero polynomial is null for the Gaussian law. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem measurable_poly (p : MvPolynomial ι ℝ) :
    Measurable fun x : ι → ℝ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (measurable_pi_apply i)

theorem measurable_cons (n : ℕ) :
    Measurable fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem null_fiber (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) (y : Fin n → ℝ)
    (hy : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℝ n p).leadingCoeff ≠ 0) :
    ∀ᵐ t ∂gaussianReal 0 1, MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℝ) p ≠ 0 := by
  set P := Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv ℝ n p) with hPdef
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (fun q => Polynomial.coeff q (MvPolynomial.finSuccEquiv ℝ n p).natDegree) h
    rw [hPdef, Polynomial.coeff_map] at this
    exact hy (by simpa using this)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hf : gaussianReal 0 1 (P.roots.toFinset : Set ℝ) = 0 :=
    P.roots.toFinset.finite_toSet.measure_zero _
  refine measure_mono_null (fun t ht => ?_) hf
  have ht' : MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℝ) p = 0 := not_not.1 ht
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht'
  exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 ht'))

theorem null_prod (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (hc : ∀ᵐ y ∂gauss (Fin n),
      MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℝ n p).leadingCoeff ≠ 0) :
    ∀ᵐ z ∂(gaussianReal 0 1).prod (gauss (Fin n)),
      MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p ≠ 0 := by
  have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) |
      MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p ≠ 0} :=
    (measurableSet_eq_fun ((measurable_poly p).comp (measurable_cons n)) measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  rw [Measure.ae_ae_comm (p := fun t y =>
    MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℝ) p ≠ 0) hm]
  filter_upwards [hc] with y hy
  exact null_fiber n p y hy

theorem polyNull_fin (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂gauss (Fin n), MvPolynomial.eval x p ≠ 0 := by
  induction n with
  | zero =>
    refine Filter.Eventually.of_forall fun x h => hp ?_
    rw [MvPolynomial.eq_C_of_isEmpty p] at h ⊢
    rw [MvPolynomial.eval_C] at h
    rw [h, map_zero]
  | succ n ih =>
    have hq : MvPolynomial.finSuccEquiv ℝ n p ≠ 0 := by simpa using hp
    have hs := null_prod n p (ih _ (Polynomial.leadingCoeff_ne_zero.2 hq))
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
        (gauss (Fin (n + 1))) ((gaussianReal 0 1).prod (gauss (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    filter_upwards [hmp.quasiMeasurePreserving.ae hs] with x hx
    have e : (Fin.cons (x 0) (fun j : Fin n => x j.succ) : Fin (n + 1) → ℝ) = x :=
      Fin.cons_self_tail x
    rw [← e]; exact hx

theorem gauss_polyNull : GaussPolyNull ι := by
  intro p hp
  let e := Fintype.equivFin ι
  have hq : MvPolynomial.rename e p ≠ 0 := fun h =>
    hp (MvPolynomial.rename_injective e e.injective (by rw [h, map_zero]))
  have h := (gauss_comp e.symm.injective).quasiMeasurePreserving.ae (polyNull_fin _ _ hq)
  rw [ae_iff] at h
  convert h using 2
  ext x
  simp [MvPolynomial.eval_rename, Function.comp_def]

#print axioms gauss_polyNull
end
end Sharp
