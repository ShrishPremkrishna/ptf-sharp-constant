import Sharp.Lower.HermiteLevels

/-! Real and complex noise, and the norm after a complex substitution. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Integrability of substituted polynomials -/

theorem memLp_aeval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ι → ℂ) (hZ : ∀ i (m : ℕ), MemLp (fun ω => Z ω i) m μ) (Q : MvPolynomial ι ℝ) :
    ∀ m : ℕ, m ≠ 0 → MemLp (fun ω => MvPolynomial.aeval (Z ω) Q) m μ := by
  induction Q using MvPolynomial.induction_on with
  | C a => intro m _; simp only [MvPolynomial.algHom_C]; exact memLp_const _
  | add p q hp hq => intro m hm; simp only [map_add]; exact (hp m hm).add (hq m hm)
  | mul_X p i hp =>
    intro m hm
    have _ := holder_nat m
    simp only [map_mul, MvPolynomial.aeval_X]
    exact (hZ i (2 * m)).mul' (hp (2 * m) (by omega))

theorem memLp_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {m : ENNReal}
    (hf : MemLp f m μ) : MemLp (fun ω => (f ω : ℂ)) m μ := hf.ofReal

/-! ### One variable -/

/-- Real normalized Hermite value. -/
def rv (l : ℕ) (x : ℝ) : ℝ := (l.factorial : ℝ)⁻¹ * (He l).eval x

theorem hv_ofReal (l : ℕ) (x : ℝ) : hv l (x : ℂ) = (rv l x : ℂ) := by
  unfold hv rv
  have h : Polynomial.aeval (x : ℂ) (He l) = (((He l).eval x : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ x (He l)
  rw [h, Complex.real_smul]; push_cast; ring

theorem aeval_He (l : ℕ) (z : ℂ) : Polynomial.aeval z (He l) = (l.factorial : ℂ) * hv l z := by
  unfold hv
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  rw [Complex.real_smul]; push_cast; field_simp

theorem rv_ortho (l m : ℕ) : ∫ x, rv l x * rv m x ∂gaussianReal 0 1 =
    if l = m then (l.factorial : ℝ)⁻¹ else 0 := by
  have e : ∀ x, rv l x * rv m x = ((l.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹) *
      ((He l).eval x * (He m).eval x) := fun x => by unfold rv; ring
  simp_rw [e]
  rw [integral_const_mul, He_ortho]
  split_ifs with h
  · subst h; have : (l.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · exact mul_zero _

theorem rv_mean (l : ℕ) : ∫ x, rv l x ∂gaussianReal 0 1 = if l = 0 then 1 else 0 := by
  have h := rv_ortho l 0
  have e : ∀ x, rv l x * rv 0 x = rv l x := fun x => by simp [rv, He]
  simp_rw [e] at h
  rw [h]; split_ifs with h0
  · subst h0; simp
  · rfl

theorem rv_integrable (l : ℕ) : Integrable (rv l) (gaussianReal 0 1) :=
  (integrable_uni (He l)).const_mul _

theorem rv_mul_integrable (l m : ℕ) :
    Integrable (fun x => rv l x * rv m x) (gaussianReal 0 1) := by
  have h := (integrable_uni (He l * He m)).const_mul ((l.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Polynomial.eval_mul, rv]; ring

theorem mean_one (c s : ℂ) (h : c ^ 2 + s ^ 2 = 1) (l : ℕ) (x : ℝ) :
    ∫ y : ℝ, Polynomial.aeval (c * (x : ℂ) + s * (y : ℂ)) (He l) ∂gaussianReal 0 1 =
      c ^ l * (((He l).eval x : ℝ) : ℂ) := by
  have e : ∀ y : ℝ, Polynomial.aeval (c * (x : ℂ) + s * (y : ℂ)) (He l) =
      ∑ p ∈ antidiagonal l, ((l.factorial : ℂ) * (c ^ p.1 * (rv p.1 x : ℂ)) * s ^ p.2) *
        (rv p.2 y : ℂ) := fun y => by
    rw [aeval_He, hv_add _ _ _ _ h, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [hv_ofReal, hv_ofReal]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => (rv_integrable p.2).ofReal.const_mul _]
  have e2 : ∀ p : ℕ × ℕ, ∫ y, ((l.factorial : ℂ) * (c ^ p.1 * (rv p.1 x : ℂ)) * s ^ p.2) *
      (rv p.2 y : ℂ) ∂gaussianReal 0 1 =
      ((l.factorial : ℂ) * (c ^ p.1 * (rv p.1 x : ℂ)) * s ^ p.2) * if p.2 = 0 then 1 else 0 := by
    intro p
    rw [integral_const_mul]
    have : ∫ y, (rv p.2 y : ℂ) ∂gaussianReal 0 1 = ((∫ y, rv p.2 y ∂gaussianReal 0 1 : ℝ) : ℂ) :=
      integral_ofReal
    rw [this, rv_mean]; split_ifs <;> simp
  simp_rw [e2]
  rw [sum_eq_single (l, 0)]
  · have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
    simp only [pow_zero, mul_one, if_true, rv]; push_cast; field_simp
  · intro p hp hne
    have : p.2 ≠ 0 := fun h0 => hne (by
      have := mem_antidiagonal.1 hp
      exact Prod.ext (by simp; omega) h0)
    rw [if_neg this, mul_zero]
  · intro hn; exact absurd (mem_antidiagonal.2 (by simp)) hn

theorem norm_one (c s : ℂ) (h : c ^ 2 + s ^ 2 = 1) (l m : ℕ) :
    ∫ z : ℝ × ℝ, Polynomial.aeval (c * (z.1 : ℂ) + s * (z.2 : ℂ)) (He l) *
        conj (Polynomial.aeval (c * (z.1 : ℂ) + s * (z.2 : ℂ)) (He m))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      if l = m then (l.factorial : ℂ) * ((‖c‖ ^ 2 + ‖s‖ ^ 2) ^ l : ℝ) else 0 := by
  have e : ∀ z : ℝ × ℝ, Polynomial.aeval (c * (z.1 : ℂ) + s * (z.2 : ℂ)) (He l) *
        conj (Polynomial.aeval (c * (z.1 : ℂ) + s * (z.2 : ℂ)) (He m)) =
      ∑ p ∈ antidiagonal l, ∑ q ∈ antidiagonal m,
        ((l.factorial : ℂ) * (m.factorial : ℂ) * (c ^ p.1 * s ^ p.2 * conj (c ^ q.1 * s ^ q.2))) *
          (((rv p.1 z.1 * rv q.1 z.1 : ℝ) : ℂ) * ((rv p.2 z.2 * rv q.2 z.2 : ℝ) : ℂ)) := fun z => by
    rw [aeval_He, aeval_He, hv_add _ _ _ _ h, hv_add _ _ _ _ h, map_mul, map_sum, mul_sum, mul_sum,
      sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [hv_ofReal, map_mul, Complex.conj_ofReal, map_natCast]
    push_cast; ring
  have hint : ∀ p q : ℕ × ℕ, Integrable (fun z : ℝ × ℝ =>
      ((rv p.1 z.1 * rv q.1 z.1 : ℝ) : ℂ) * ((rv p.2 z.2 * rv q.2 z.2 : ℝ) : ℂ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun p q =>
    (rv_mul_integrable p.1 q.1).ofReal.mul_prod (rv_mul_integrable p.2 q.2).ofReal
  have I : ∀ a b : ℕ, ∫ t : ℝ, ((rv a t * rv b t : ℝ) : ℂ) ∂gaussianReal 0 1 =
      ((if a = b then (a.factorial : ℝ)⁻¹ else 0 : ℝ) : ℂ) := fun a b => by
    rw [← rv_ortho]; exact integral_ofReal
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hint p q).const_mul _]
  have e2 : ∀ p ∈ antidiagonal l, ∫ z : ℝ × ℝ, ∑ q ∈ antidiagonal m,
        ((l.factorial : ℂ) * (m.factorial : ℂ) * (c ^ p.1 * s ^ p.2 * conj (c ^ q.1 * s ^ q.2))) *
          (((rv p.1 z.1 * rv q.1 z.1 : ℝ) : ℂ) * ((rv p.2 z.2 * rv q.2 z.2 : ℝ) : ℂ))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      ∑ q ∈ antidiagonal m, if p = q then
        ((l.factorial : ℂ) * (m.factorial : ℂ) * (c ^ p.1 * s ^ p.2 * conj (c ^ p.1 * s ^ p.2))) *
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) else 0 := by
    intro p _
    rw [integral_finsetSum _ fun q _ => (hint p q).const_mul _]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, integral_prod_mul (fun t : ℝ => ((rv p.1 t * rv q.1 t : ℝ) : ℂ))
      (fun t : ℝ => ((rv p.2 t * rv q.2 t : ℝ) : ℂ)), I, I]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra hc; push Not at hc; exact hpq (Prod.ext hc.1 hc.2)
      rcases this with h1 | h1 <;> simp [h1]
  rw [sum_congr rfl e2]
  by_cases hlm : l = m
  · subst hlm
    rw [if_pos rfl]
    have e3 : ∀ p ∈ antidiagonal l, (∑ q ∈ antidiagonal l, if p = q then
        ((l.factorial : ℂ) * (l.factorial : ℂ) * (c ^ p.1 * s ^ p.2 * conj (c ^ p.1 * s ^ p.2))) *
          ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) else 0) =
        (l.factorial : ℂ) * (((l.choose p.1 : ℝ) * ((‖c‖ ^ 2) ^ p.1 * (‖s‖ ^ 2) ^ p.2) : ℝ) : ℂ) := by
      intro p hp
      rw [sum_ite_eq, if_pos hp]
      have hs : p.1 + p.2 = l := mem_antidiagonal.1 hp
      have hc : (l.factorial : ℂ) = (l.choose p.1 : ℂ) * p.1.factorial * p.2.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ l by omega)
        rw [show l - p.1 = p.2 by omega] at this
        exact_mod_cast this.symm
      have hn : c ^ p.1 * s ^ p.2 * conj (c ^ p.1 * s ^ p.2) =
          (((‖c‖ ^ 2) ^ p.1 * (‖s‖ ^ 2) ^ p.2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, norm_pow]
        congr 1; ring
      have h1 : (p.1.factorial : ℂ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
      have h2 : (p.2.factorial : ℂ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
      rw [hn]
      nth_rewrite 2 [hc]
      push_cast; field_simp
    rw [sum_congr rfl e3, ← mul_sum, ← Complex.ofReal_sum]
    congr 2
    rw [Commute.add_pow' (Commute.all _ _)]
    exact sum_congr rfl fun p _ => by rw [nsmul_eq_mul]
  · rw [if_neg hlm]
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg ?_
    rintro rfl
    exact hlm ((mem_antidiagonal.1 hp).symm.trans (mem_antidiagonal.1 hq))

#print axioms mean_one
#print axioms norm_one
end
end Sharp
