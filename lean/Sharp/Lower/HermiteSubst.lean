import Sharp.Lower.HermiteNoise

/-! The noise operator and the complex substitution in several variables. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coordC (i : ι) (m : ℕ) : MemLp (fun y : ι → ℝ => (y i : ℂ)) m (gauss ι) :=
  (memLp_coord i m).ofReal

theorem mean_integrable (c s : ℂ) (x : ι → ℝ) (Q : MvPolynomial ι ℝ) :
    Integrable (fun y : ι → ℝ =>
      MvPolynomial.aeval (fun i => c * (x i : ℂ) + s * (y i : ℂ)) Q) (gauss ι) := by
  have := memLp_aeval (gauss ι) (fun y i => c * (x i : ℂ) + s * (y i : ℂ))
    (fun i m => (memLp_const (c * (x i : ℂ))).add ((coordC i m).const_mul s)) Q 1 one_ne_zero
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

theorem hermite_complex_mean : HermiteComplexMean ι := by
  intro D Q hQ c s h x
  let S : MvPolynomial ι ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun Q => ∫ y : ι → ℝ,
        MvPolynomial.aeval (fun i => c * (x i : ℂ) + s * (y i : ℂ)) Q ∂gauss ι
      map_add' := fun P Q => by
        simp only [map_add]
        exact integral_add (mean_integrable c s x P) (mean_integrable c s x Q)
      map_smul' := fun a P => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul _ _ }
  let E : MvPolynomial ι ℝ →ₗ[ℝ] ℂ := (MvPolynomial.aeval fun i => (x i : ℂ)).toLinearMap
  have hE : ∀ P, E P = ((MvPolynomial.eval x P : ℝ) : ℂ) := fun P => by
    have := MvPolynomial.aeval_algebraMap_apply ℂ x P
    rw [MvPolynomial.aeval_eq_eval] at this
    exact this
  let T : MvPolynomial ι ℝ →ₗ[ℝ] ℂ :=
    ∑ l ∈ range (D + 1), (LinearMap.mulLeft ℝ (c ^ l)).comp (E.comp (levelL l))
  have hT : ∀ P, T P = ∑ l ∈ range (D + 1), c ^ l * ((MvPolynomial.eval x (level l P) : ℝ) : ℂ) :=
    fun P => by
      simp only [T, LinearMap.sum_apply]
      refine sum_congr rfl fun l _ => ?_
      rw [← hE, ← levelL_apply]; rfl
  rw [← hT]
  refine hermite_ind D S T (fun ν hν => ?_) Q hQ
  rw [hT]
  simp_rw [level_HeM]
  rw [sum_eq_single_of_mem (∑ i, ν i) (mem_range.2 (by omega)) fun l _ hl => by
    rw [if_neg hl.symm]; simp, if_pos rfl, eval_HeM]
  show ∫ y : ι → ℝ, MvPolynomial.aeval (fun i => c * (x i : ℂ) + s * (y i : ℂ)) (HeM ν)
    ∂gauss ι = _
  simp_rw [aeval_HeM]
  have hp : ∫ y : ι → ℝ, ∏ i, Polynomial.aeval (c * (x i : ℂ) + s * (y i : ℂ)) (He (ν i)) ∂gauss ι =
      ∏ i, ∫ t : ℝ, Polynomial.aeval (c * (x i : ℂ) + s * (t : ℂ)) (He (ν i)) ∂gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod fun i (t : ℝ) =>
      Polynomial.aeval (c * (x i : ℂ) + s * (t : ℂ)) (He (ν i))
  rw [hp]
  simp_rw [mean_one c s h]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, Complex.ofReal_prod]

theorem hermite_noise : HermiteNoise ι := by
  intro D Q hQ c s h x
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have H := hermite_complex_mean D Q hQ c s h' x
  have e : ∀ y : ι → ℝ, MvPolynomial.aeval (fun i => (c : ℂ) * (x i : ℂ) + (s : ℂ) * (y i : ℂ)) Q =
      ((MvPolynomial.eval (c • x + s • y) Q : ℝ) : ℂ) := fun y => by
    have := MvPolynomial.aeval_algebraMap_apply ℂ (c • x + s • y) Q
    rw [MvPolynomial.aeval_eq_eval] at this
    rw [← Complex.coe_algebraMap]
    refine Eq.trans ?_ this
    congr 2; ext i; simp
  simp_rw [e] at H
  have I : ∫ y : ι → ℝ, ((MvPolynomial.eval (c • x + s • y) Q : ℝ) : ℂ) ∂gauss ι =
      ((∫ y : ι → ℝ, MvPolynomial.eval (c • x + s • y) Q ∂gauss ι : ℝ) : ℂ) := integral_ofReal
  rw [I] at H
  exact_mod_cast H

/-! ### The norm -/

/-- Product integrals over pairs of Gaussian vectors. -/
theorem integral_pairs (f : ι → ℝ × ℝ → ℂ) :
    ∫ z, ∏ i, f i (z.1 i, z.2 i) ∂(gauss ι).prod (gauss ι) =
      ∏ i, ∫ w, f i w ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have h := hmp.integral_comp' (g := fun z : (ι → ℝ) × (ι → ℝ) => ∏ i, f i (z.1 i, z.2 i))
  refine Eq.trans h.symm ?_
  exact integral_fintype_prod_eq_prod f

/-- Substituted value. -/
def sub (c s : ℂ) (Q : MvPolynomial ι ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  MvPolynomial.aeval (fun i => c * (z.1 i : ℂ) + s * (z.2 i : ℂ)) Q

theorem sub_memLp (c s : ℂ) (Q : MvPolynomial ι ℝ) :
    MemLp (sub c s Q) 2 ((gauss ι).prod (gauss ι)) := by
  refine memLp_aeval _ (fun (z : (ι → ℝ) × (ι → ℝ)) i => c * (z.1 i : ℂ) + s * (z.2 i : ℂ))
    (fun i m => ?_) Q 2 two_ne_zero
  exact (((coordC i m).comp_measurePreserving measurePreserving_fst).const_mul c).add
    (((coordC i m).comp_measurePreserving measurePreserving_snd).const_mul s)

theorem sub_integrable (c s : ℂ) (P Q : MvPolynomial ι ℝ) :
    Integrable (fun z => sub c s P z * conj (sub c s Q z)) ((gauss ι).prod (gauss ι)) := by
  have hc : MemLp (fun z => conj (sub c s Q z)) 2 ((gauss ι).prod (gauss ι)) :=
    (sub_memLp c s Q).star
  exact (sub_memLp c s P).integrable_mul hc

/-- Hermitian form after substitution, bilinear over the reals. -/
def subB (c s : ℂ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ
    (fun P Q => ∫ z, sub c s P z * conj (sub c s Q z) ∂(gauss ι).prod (gauss ι))
    (fun P Q R => by
      rw [← integral_add (sub_integrable c s P R) (sub_integrable c s Q R)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sub, map_add]; ring)
    (fun a P R => by
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sub, map_smul, smul_mul_assoc])
    (fun P Q R => by
      rw [← integral_add (sub_integrable c s P Q) (sub_integrable c s P R)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sub, map_add]; ring)
    (fun a P R => by
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [sub, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring)

theorem subB_HeM (c s : ℂ) (h : c ^ 2 + s ^ 2 = 1) (ν μ : ι → ℕ) :
    subB c s (HeM ν) (HeM μ) =
      ((((‖c‖ ^ 2 + ‖s‖ ^ 2) ^ (∑ i, μ i)) * ip (HeM ν) (HeM μ) : ℝ) : ℂ) := by
  show ∫ z, sub c s (HeM ν) z * conj (sub c s (HeM μ) z) ∂(gauss ι).prod (gauss ι) = _
  unfold sub
  simp_rw [aeval_HeM, map_prod, ← prod_mul_distrib]
  rw [integral_pairs fun i (w : ℝ × ℝ) =>
    Polynomial.aeval (c * (w.1 : ℂ) + s * (w.2 : ℂ)) (He (ν i)) *
      conj (Polynomial.aeval (c * (w.1 : ℂ) + s * (w.2 : ℂ)) (He (μ i)))]
  simp_rw [norm_one c s h]
  rw [show ip (HeM ν) (HeM μ) = _ from hermite_ortho ν μ]
  by_cases hν : ν = μ
  · subst hν
    simp only [if_true]
    rw [prod_mul_distrib, ← prod_pow_eq_pow_sum]
    push_cast; ring
  · rw [if_neg hν]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
    rw [prod_eq_zero (mem_univ i) (if_neg hi)]; simp

theorem ip_level_right (l : ℕ) (P Q : MvPolynomial ι ℝ) :
    ip P (level l Q) = ip (level l P) (level l Q) := by
  have hl := hermite_expand (max l P.totalDegree) P (le_max_right _ _)
  conv_lhs => rw [hl]
  rw [ip_sum_left, sum_eq_single_of_mem l (mem_range.2 (by omega)) fun m _ hm => ip_level P Q hm]

/-- The multiplier `∑ r^l` on levels up to `D`. -/
def multL (r : ℝ) (D : ℕ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ l ∈ range (D + 1), r ^ l • levelL l

theorem multL_apply (r : ℝ) (D : ℕ) (Q : MvPolynomial ι ℝ) :
    multL r D Q = ∑ l ∈ range (D + 1), r ^ l • level l Q := by
  unfold multL
  rw [LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, levelL_apply]

theorem multL_HeM (r : ℝ) (D : ℕ) (ν : ι → ℕ) (hν : ∑ i, ν i ≤ D) :
    multL r D (HeM ν) = r ^ (∑ i, ν i) • HeM ν := by
  rw [multL_apply]
  simp_rw [level_HeM, smul_ite, smul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]

theorem subB_eq (c s : ℂ) (h : c ^ 2 + s ^ 2 = 1) (D : ℕ) (P Q : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    subB c s P Q = ((ip P (multL (‖c‖ ^ 2 + ‖s‖ ^ 2) D Q) : ℝ) : ℂ) := by
  let R : ℝ →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap
  have h1 : ∀ ν : ι → ℕ, ∑ i, ν i ≤ D → subB c s (HeM ν) Q =
      ((ip (HeM ν) (multL (‖c‖ ^ 2 + ‖s‖ ^ 2) D Q) : ℝ) : ℂ) := fun ν _ =>
    hermite_ind D (subB c s (HeM ν))
      (R.comp ((ipL (HeM ν)).comp (multL (‖c‖ ^ 2 + ‖s‖ ^ 2) D))) (fun μ hμ => by
        rw [subB_HeM c s h]
        show _ = ((ip (HeM ν) (multL _ D (HeM μ)) : ℝ) : ℂ)
        rw [multL_HeM _ _ _ hμ, ip_comm _ (_ • _), ip_smul, ip_comm (HeM μ)]) Q hQ
  exact hermite_ind D ((subB c s).flip Q)
    (R.comp (ipL.flip (multL (‖c‖ ^ 2 + ‖s‖ ^ 2) D Q))) (fun ν hν => h1 ν hν) P hP

theorem hermite_complex_norm : HermiteComplexNorm ι := by
  intro D Q hQ c s h
  have H := subB_eq c s h D Q Q hQ hQ
  have e : subB c s Q Q =
      ((∫ z, ‖sub c s Q z‖ ^ 2 ∂(gauss ι).prod (gauss ι) : ℝ) : ℂ) := by
    have I : ∫ z, ((‖sub c s Q z‖ ^ 2 : ℝ) : ℂ) ∂(gauss ι).prod (gauss ι) =
        ((∫ z, ‖sub c s Q z‖ ^ 2 ∂(gauss ι).prod (gauss ι) : ℝ) : ℂ) := integral_ofReal
    rw [← I]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show sub c s Q z * conj (sub c s Q z) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e] at H
  have H' := Complex.ofReal_injective H
  refine Eq.trans H' ?_
  rw [multL_apply, ip_sum_right]
  refine sum_congr rfl fun l _ => ?_
  rw [ip_comm, ip_smul, ip_comm, ip_level_right, gsq_eq]

#print axioms hermite_noise
#print axioms hermite_complex_norm
end
end Sharp
