import Sharp.Lower.HermiteStatements
import Sharp.Lower.GaussPoly

/-! One-variable Hermite identities. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

theorem He_succ (l : ℕ) : He (l + 1) = Polynomial.X * He l - Polynomial.derivative (He l) := rfl

theorem He_deriv (l : ℕ) : Polynomial.derivative (He (l + 1)) = ((l + 1 : ℕ) : ℝ) • He l := by
  induction l with
  | zero => simp [He]
  | succ l ih =>
    rw [He_succ (l + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_smul, mul_smul_comm,
      sub_eq_iff_eq_add]
    nth_rewrite 1 [He_succ l]
    rw [He_succ l]
    push_cast
    module

theorem He_degree (l : ℕ) : (He l).natDegree ≤ l := by
  induction l with
  | zero => simp [He]
  | succ l ih =>
    rw [He_succ]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by have := Polynomial.natDegree_X_le (R := ℝ); omega)
    · exact (Polynomial.natDegree_derivative_le _).trans (by omega)

theorem integrable_uni (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial k a => simp only [Polynomial.eval_monomial]; exact (integrable_pow_gauss k).const_mul a

theorem integrable_x_uni (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => x * p.eval x) (gaussianReal 0 1) := by
  have h := integrable_uni (Polynomial.X * p)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at h
  exact h

/-- Integration by parts in one variable. -/
theorem uni_parts (p : Polynomial ℝ) : ∫ x, x * p.eval x ∂gaussianReal 0 1 =
    ∫ x, (Polynomial.derivative p).eval x ∂gaussianReal 0 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : ∀ p : Polynomial ℝ, Integrable (fun x : ℝ => x * p.eval x) (gaussianReal 0 1) :=
      integrable_x_uni
    simp only [Polynomial.eval_add, mul_add, Polynomial.derivative_add]
    rw [integral_add (h p) (h q), integral_add (integrable_uni _) (integrable_uni _), hp, hq]
  | monomial k a =>
    rw [Polynomial.derivative_monomial]
    simp only [Polynomial.eval_monomial]
    rcases k with _ | k
    · have := (gauss_moments 0).2
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, integral_zero]
      rw [integral_mul_const, integral_id_gaussianReal, zero_mul]
    · have e : ∀ x : ℝ, x * (a * x ^ (k + 1)) = a * x ^ (k + 1 + 1) := fun x => by ring
      simp_rw [e]
      rw [integral_const_mul, moment_step, integral_const_mul]
      push_cast; ring_nf

/-- Raising: `E He_{l+1} p = E He_l p'`. -/
theorem He_lower (l : ℕ) (p : Polynomial ℝ) :
    ∫ x, (He (l + 1)).eval x * p.eval x ∂gaussianReal 0 1 =
      ∫ x, (He l).eval x * (Polynomial.derivative p).eval x ∂gaussianReal 0 1 := by
  have h := uni_parts (He l * p)
  rw [Polynomial.derivative_mul] at h
  have e : ∀ x : ℝ, (He (l + 1)).eval x * p.eval x =
      x * (He l * p).eval x - (Polynomial.derivative (He l) * p).eval x := fun x => by
    rw [He_succ]; simp; ring
  simp_rw [e]
  rw [integral_sub (integrable_x_uni _) (integrable_uni _), h]
  simp only [Polynomial.eval_add]
  rw [integral_add (integrable_uni _) (integrable_uni _), add_sub_cancel_left]
  simp

theorem He_ortho : ∀ l m : ℕ, ∫ x, (He l).eval x * (He m).eval x ∂gaussianReal 0 1 =
    if l = m then (l.factorial : ℝ) else 0 := by
  intro l
  induction l with
  | zero =>
    intro m
    rcases m with _ | m
    · simp [He]
    · have h := He_lower m 1
      simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
        mul_zero, integral_zero] at h
      simpa [He] using h
  | succ l ih =>
    intro m
    rw [He_lower]
    rcases m with _ | m
    · simp [He]
    · rw [He_deriv]
      have e : ∀ x : ℝ, (He l).eval x * (((m + 1 : ℕ) : ℝ) • He m).eval x =
          ((m + 1 : ℕ) : ℝ) * ((He l).eval x * (He m).eval x) := fun x => by
        rw [Polynomial.eval_smul, smul_eq_mul]; ring
      simp_rw [e]
      rw [integral_const_mul, ih]
      by_cases h : l = m
      · subst h; simp [Nat.factorial_succ]
      · simp [h]

/-- Powers are combinations of Hermite polynomials of no larger degree. -/
theorem pow_expand (k : ℕ) : ∃ c : ℕ → ℝ,
    (Polynomial.X ^ k : Polynomial ℝ) = ∑ j ∈ range (k + 1), c j • He j := by
  induction k with
  | zero => exact ⟨fun _ => 1, by simp [He]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun j => (if j = 0 then 0 else c (j - 1)) +
      (if j < k then ((j + 1 : ℕ) : ℝ) * c (j + 1) else 0), ?_⟩
    have hx : ∀ j, Polynomial.X * He j = He (j + 1) + Polynomial.derivative (He j) := fun j => by
      rw [He_succ]; ring
    rw [pow_succ', hc, mul_sum]
    simp_rw [mul_smul_comm, hx, smul_add, add_smul]
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · rw [sum_range_succ' _ (k + 1)]; simp
    · rw [sum_range_succ']
      have h0 : Polynomial.derivative (He 0) = 0 := by simp [He]
      rw [h0, smul_zero, add_zero, sum_range_succ _ (k + 1), sum_range_succ _ k]
      simp only [lt_self_iff_false, if_false, zero_smul, add_zero,
        show ¬ (k + 1 < k) by omega]
      refine sum_congr rfl fun j hj => ?_
      rw [if_pos (mem_range.1 hj), He_deriv, smul_smul, mul_comm]

/-- Normalized Hermite values `He_l(x)/l!` in any commutative real algebra. -/
def hv {A : Type*} [CommRing A] [Algebra ℝ A] (l : ℕ) (x : A) : A :=
  ((l.factorial : ℝ)⁻¹) • Polynomial.aeval x (He l)

section add
variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem hv_zero (x : A) : hv 0 x = 1 := by simp [hv, He]
theorem hv_one (x : A) : hv 1 x = x := by simp [hv, He]

theorem hv_rec (l : ℕ) (x : A) :
    ((l + 2 : ℕ) : ℝ) • hv (l + 2) x = x * hv (l + 1) x - hv l x := by
  unfold hv
  have hf : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k => by positivity
  rw [He_succ (l + 1), He_deriv, map_sub, map_mul, Polynomial.aeval_X, map_smul, smul_sub, smul_sub,
    mul_smul_comm, smul_smul, smul_smul, smul_smul]
  have e1 : ((l + 2 : ℕ) : ℝ) * ((l + 2).factorial : ℝ)⁻¹ = ((l + 1).factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ (l + 1)]; push_cast; have := hf (l + 1); field_simp
    norm_num [add_assoc]
  have e2 : ((l + 1).factorial : ℝ)⁻¹ * ((l + 1 : ℕ) : ℝ) = (l.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ l]; push_cast; have := hf l; field_simp
  rw [e1, e2]

/-- Predecessor with value zero at zero. -/
def pr (f : ℕ → A) (i : ℕ) : A := if i = 0 then 0 else f (i - 1)

theorem scaled_rec (c x : A) (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) • (c ^ (i + 1) * hv (i + 1) x) =
      c * x * (c ^ i * hv i x) - c ^ 2 * pr (fun i => c ^ i * hv i x) i := by
  rcases i with _ | i
  · simp [pr, hv_zero, hv_one]
  · rw [← mul_smul_comm, hv_rec]
    simp only [pr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    ring

/-- Addition formula for a combination with `c² + s² = 1`. -/
theorem hv_add (c s x y : A) (h : c ^ 2 + s ^ 2 = 1) (l : ℕ) :
    hv l (c * x + s * y) =
      ∑ p ∈ antidiagonal l, (c ^ p.1 * hv p.1 x) * (s ^ p.2 * hv p.2 y) := by
  set α : ℕ → A := fun i => c ^ i * hv i x
  set β : ℕ → A := fun i => s ^ i * hv i y
  set γ : ℕ → A := fun l => ∑ p ∈ antidiagonal l, α p.1 * β p.2
  have hstep : ∀ l, ((l + 1 : ℕ) : ℝ) • γ (l + 1) = (c * x + s * y) * γ l - pr γ l := by
    intro l
    have h1 : ((l + 1 : ℕ) : ℝ) • γ (l + 1) =
        ∑ p ∈ antidiagonal (l + 1), ((p.1 : ℝ) • α p.1) * β p.2 +
          ∑ p ∈ antidiagonal (l + 1), α p.1 * ((p.2 : ℝ) • β p.2) := by
      rw [← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← mem_antidiagonal.1 hp, smul_mul_assoc, mul_smul_comm, ← add_smul]; push_cast; rfl
    rw [h1, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_smul, zero_mul, mul_zero, zero_add]
    have a1 : ∀ p : ℕ × ℕ, (((p.1 + 1 : ℕ) : ℝ) • α (p.1 + 1)) * β p.2 =
        c * x * (α p.1 * β p.2) - c ^ 2 * (pr α p.1 * β p.2) := fun p => by
      rw [scaled_rec]; ring
    have a2 : ∀ p : ℕ × ℕ, α p.1 * (((p.2 + 1 : ℕ) : ℝ) • β (p.2 + 1)) =
        s * y * (α p.1 * β p.2) - s ^ 2 * (α p.1 * pr β p.2) := fun p => by
      rw [scaled_rec]; ring
    simp_rw [a1, a2]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    have b1 : ∑ p ∈ antidiagonal l, pr α p.1 * β p.2 = pr γ l := by
      rcases l with _ | l
      · simp [pr]
      · rw [Nat.sum_antidiagonal_succ]; simp [pr, γ]
    have b2 : ∑ p ∈ antidiagonal l, α p.1 * pr β p.2 = pr γ l := by
      rcases l with _ | l
      · simp [pr]
      · rw [Nat.sum_antidiagonal_succ']; simp [pr, γ]
    rw [b1, b2]
    linear_combination (-(pr γ l)) * h
  have hz : γ 0 = 1 := by simp [γ, α, β, hv_zero]
  have key : ∀ l, hv l (c * x + s * y) = γ l ∧ hv (l + 1) (c * x + s * y) = γ (l + 1) := by
    intro l
    induction l with
    | zero =>
      refine ⟨by rw [hz, hv_zero], ?_⟩
      have := hstep 0
      simpa [hz, pr, hv_one] using this.symm
    | succ l ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := hv_rec l (c * x + s * y)
      have h2 := hstep (l + 1)
      rw [ih.1, ih.2] at h1
      have h3 : pr γ (l + 1) = γ l := by simp [pr]
      rw [h3] at h2
      exact smul_right_injective A (Nat.cast_ne_zero.2 (by omega : l + 2 ≠ 0) : ((l + 2 : ℕ) : ℝ) ≠ 0)
        (h1.trans h2.symm)
  exact (key l).1

end add

#print axioms He_ortho
#print axioms pow_expand
#print axioms hv_add
end
end Sharp
