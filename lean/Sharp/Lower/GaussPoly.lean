import Sharp.Lower.GaussLinear
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-! Moments, null sets and integration by parts for Gaussian polynomials. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type} [Fintype ι]

/-! ### One variable -/

theorem integrable_pow_gauss (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
    (by simp [integrableExpSet_fun_id_gaussianReal]) k

theorem phi_eq (x : ℝ) : phi x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by push_cast; ring)
  rw [show phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from funext phi_eq]
  exact (h.exp.const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)

theorem integral_gauss_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal 0 1 = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]; rfl

theorem integrable_gauss_iff (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 1) ↔ Integrable fun x => phi x * f x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp [gaussianPDF])]
  simp only [toReal_gaussianPDF, smul_eq_mul]; rfl

theorem moment_step (k : ℕ) : ∫ x, x ^ (k + 1 + 1) ∂gaussianReal 0 1 =
    (k + 1) * ∫ x, x ^ k ∂gaussianReal 0 1 := by
  rw [integral_gauss_eq, integral_gauss_eq, ← integral_const_mul]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x ^ (k + 1))
    (u' := fun x => ((k + 1 : ℕ):ℝ) * x ^ k) (v := phi) (v' := fun x => -(x * phi x))
    (fun x _ => by simpa using hasDerivAt_pow (k + 1) x) (fun x _ => hasDerivAt_phi x)
    (by
      convert ((integrable_gauss_iff _).1 (integrable_pow_gauss (k + 1 + 1))).neg using 1
      ext x; simp only [Pi.mul_apply, Pi.neg_apply]; ring)
    (by
      convert ((integrable_gauss_iff _).1 (integrable_pow_gauss k)).const_mul ((k + 1 : ℕ):ℝ) using 1
      ext x; simp only [Pi.mul_apply]; ring)
    (by
      convert (integrable_gauss_iff _).1 (integrable_pow_gauss (k + 1)) using 1
      ext x; simp only [Pi.mul_apply]; ring)
  have e1 : ∀ x : ℝ, phi x * x ^ (k + 1 + 1) = -(x ^ (k + 1) * -(x * phi x)) := fun x => by ring
  simp_rw [e1]
  rw [integral_neg, h, neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  push_cast; ring

theorem evenMoment_succ (l : ℕ) : evenMoment (l + 1) = (2 * l + 1) * evenMoment l := by
  unfold evenMoment
  rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  have := Nat.factorial_pos l
  push_cast
  field_simp; ring

theorem gauss_moments : GaussMoments := by
  intro l
  induction l with
  | zero => simp [evenMoment, integral_id_gaussianReal]
  | succ l ih =>
    constructor
    · rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, moment_step, ih.1, evenMoment_succ]
      push_cast; ring
    · rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, moment_step, ih.2, mul_zero]

/-! ### Integrability -/

theorem memLp_coord (i : ι) (m : ℕ) : MemLp (fun x : ι → ℝ => x i) m (gauss ι) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) (m : NNReal)
  have hp : MeasurePreserving (Function.eval i) (gauss ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  exact h.comp_measurePreserving hp

theorem holder_nat (m : ℕ) :
    ENNReal.HolderTriple ((2 * m : ℕ) : ENNReal) ((2 * m : ℕ) : ENNReal) (m : ENNReal) := by
  constructor
  push_cast
  rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem gauss_polyMemLp : GaussPolyMemLp ι := by
  have hn : ∀ p : MvPolynomial ι ℝ, ∀ m : ℕ, m ≠ 0 →
      MemLp (fun x => MvPolynomial.eval x p) m (gauss ι) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => intro m _; simpa using memLp_const a
    | add p q hp hq =>
      intro m hm
      simp only [map_add]
      exact (hp m hm).add (hq m hm)
    | mul_X p i hp =>
      intro m hm
      have _ := holder_nat m
      simpa using (memLp_coord i (2 * m)).mul' (hp (2 * m) (by omega))
  intro p q hq
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hq
  exact (hn p m (by rintro rfl; simp at hm)).mono_exponent hm.le

theorem integrable_poly (p : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x p) (gauss ι) :=
  memLp_one_iff_integrable.1 (gauss_polyMemLp p 1 (by simp))

/-! ### Integration by parts -/

theorem integral_monomial (k : ι →₀ ℕ) (a : ℝ) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.monomial k a) ∂gauss ι =
      a * ∏ i, ∫ x, x ^ k i ∂gaussianReal 0 1 := by
  simp_rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [integral_const_mul]; congr 1
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ k i)

theorem gauss_parts [DecidableEq ι] : GaussParts ι := by
  intro p i
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add]
    have h : ∀ p : MvPolynomial ι ℝ,
        Integrable (fun x : ι → ℝ => x i * MvPolynomial.eval x p) (gauss ι) := fun p => by
      have := integrable_poly (MvPolynomial.X i * p)
      simp only [map_mul, MvPolynomial.eval_X] at this
      exact this
    rw [integral_add (h p) (h q), integral_add (integrable_poly _) (integrable_poly _), hp, hq]
  | monomial k a =>
    have h : ∀ x : ι → ℝ, x i * MvPolynomial.eval x (MvPolynomial.monomial k a) =
        MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.single i 1 + k) a) := by
      intro x
      have h := MvPolynomial.monomial_mul (R := ℝ) (s := Finsupp.single i 1) (s' := k)
        (a := 1) (b := a)
      rw [one_mul] at h
      rw [← h, map_mul, show MvPolynomial.monomial (Finsupp.single i 1) (1:ℝ) =
        MvPolynomial.X i from rfl, MvPolynomial.eval_X]
    simp_rw [h]
    rw [MvPolynomial.pderiv_monomial, integral_monomial, integral_monomial,
      ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
    have hr : ∏ j ∈ univ.erase i, ∫ x, x ^ (Finsupp.single i 1 + k : ι →₀ ℕ) j ∂gaussianReal 0 1 =
        ∏ j ∈ univ.erase i, ∫ x, x ^ (k - Finsupp.single i 1 : ι →₀ ℕ) j ∂gaussianReal 0 1 := by
      refine prod_congr rfl fun j hj => ?_
      have : i ≠ j := (mem_erase.1 hj).1.symm
      simp [this]
    rw [hr]
    have h1 : ∫ x, x ^ (Finsupp.single i 1 + k : ι →₀ ℕ) i ∂gaussianReal 0 1 =
        k i * ∫ x, x ^ (k - Finsupp.single i 1 : ι →₀ ℕ) i ∂gaussianReal 0 1 := by
      rcases hk : k i with _ | m
      · simp [hk, integral_id_gaussianReal]
      · have := moment_step m
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply, hk]
        rw [show 1 + (m + 1) = m + 1 + 1 by ring, this]; simp
    rw [h1]; ring

#print axioms gauss_moments
#print axioms gauss_polyMemLp
#print axioms gauss_parts
end
end Sharp
