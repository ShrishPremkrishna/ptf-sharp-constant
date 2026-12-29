import Sharp.Transfer.Affine
import Sharp.Transfer.Mixed

/-! The norm of a multilinear form is unchanged if coordinate i is replaced
by aᵢ times a Gaussian plus bᵢ times a sign, aᵢ²+bᵢ²=1. -/
namespace Sharp.Transfer
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

def blend (a b : Fin n → ℝ) (x : Cube n) (g : Fin n → ℝ) (i : Fin n) :=
  a i * g i + b i * coord x i

def pairedPower (a b : ℝ) (k : ℕ) (t : ℝ) := ((a*t+b)^k + (a*t-b)^k) / 2

lemma pairedPower_integral (a b : ℝ) (hab : a^2+b^2=1) (k : ℕ) (hk : k ≤ 2) :
    Integrable (pairedPower a b k) (gaussianReal 0 1) ∧
      (∫ t, pairedPower a b k t ∂gaussianReal 0 1) = gmom k := by
  interval_cases k
  · have he : pairedPower a b 0 = fun _ => 1 := by funext t; norm_num [pairedPower]
    rw [he]
    exact ⟨integrable_const _, by simp [gmom]⟩
  · have he : pairedPower a b 1 = fun t => a*t := by funext t; unfold pairedPower; ring
    rw [he]
    constructor
    · simpa using (integrable_pow_gauss 1).const_mul a
    · rw [integral_const_mul]
      simp [gmom, integral_id_gaussianReal]
  · have he : pairedPower a b 2 = fun t => a^2*t^2 + b^2 := by funext t; unfold pairedPower; ring
    rw [he]
    have hi := (integrable_pow_gauss 2).const_mul (a^2)
    have h2 := (gauss_moments 1).1
    norm_num [evenMoment, Nat.factorial] at h2
    constructor
    · exact hi.fun_add (integrable_const _)
    · unfold gmom
      rw [integral_add hi (integrable_const _), integral_const_mul, h2]
      simpa using hab

lemma paired_product (a b g : Fin n → ℝ) (k : Fin n → ℕ) :
    (𝔼 x, ∏ i, blend a b x g i ^ k i) = ∏ i, pairedPower (a i) (b i) (k i) (g i) := by
  have h (i) : pairedPower (a i) (b i) (k i) (g i) =
      (∑ x : Bool, (a i * g i + b i * (if x then (1:ℝ) else -1)) ^ k i) / 2 := by
    rw [Fintype.sum_bool]
    simp [pairedPower, sub_eq_add_neg]
  simp_rw [h, Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  simp [Cube]

lemma blend_monomial (a b : Fin n → ℝ) (hab : ∀ i, a i^2 + b i^2 = 1)
    (k : Fin n → ℕ) (hk : ∀ i, k i ≤ 2) :
    Integrable (fun g => 𝔼 x, ∏ i, blend a b x g i ^ k i) (gauss (Fin n)) ∧
      (∫ g, 𝔼 x, ∏ i, blend a b x g i ^ k i ∂gauss (Fin n)) =
        𝔼 x, ∏ i, coord x i ^ k i := by
  simp only [paired_product, cube_monomial]
  have hp (i) := pairedPower_integral (a i) (b i) (hab i) (k i) (hk i)
  constructor
  · exact Integrable.fintype_prod (f := fun i => pairedPower (a i) (b i) (k i))
      fun i => (hp i).1
  · rw [show gauss (Fin n) = Measure.pi (fun _ => gaussianReal 0 1) from rfl,
      integral_fintype_prod_eq_prod (fun i => pairedPower (a i) (b i) (k i))]
    exact prod_congr rfl fun i _ => (hp i).2.trans (smom_small (hk i)).symm

theorem blend_second (a b : Fin n → ℝ) (hab : ∀ i, a i^2 + b i^2 = 1)
    (P : MvPolynomial (Fin n) ℝ) (hp : Multi P) :
    (∫ g, 𝔼 x, MvPolynomial.eval (blend a b x g) P ^ 2 ∂gauss (Fin n)) = gsq P := by
  have e (y : Fin n → ℝ) : MvPolynomial.eval y P ^ 2 =
      ∑ k ∈ P.support, ∑ l ∈ P.support,
        P.coeff k * P.coeff l * ∏ i, y i ^ (k i + l i) := by
    rw [pow_two, MvPolynomial.eval_eq', sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp_rw [pow_add]
    rw [prod_mul_distrib]
    ring
  have h (k) (hk : k ∈ P.support) (l) (hl : l ∈ P.support) :=
    blend_monomial a b hab (fun i => k i + l i) (fun i => Nat.add_le_add (hp k hk i) (hp l hl i))
  rw [gsq_eq, ← cip_multi hp hp]
  unfold cip
  simp only [← pow_two, e, expect_sum_comm, ← mul_expect]
  rw [integral_finsetSum _ fun k hk => integrable_finsetSum _ fun l hl =>
    (h k hk l hl).1.const_mul _]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun l hl => (h k hk l hl).1.const_mul _]
  refine sum_congr rfl fun l hl => ?_
  rw [integral_const_mul, (h k hk l hl).2]

theorem blend_fourth (a b : Fin n → ℝ) (hab : ∀ i, a i^2 + b i^2 = 1)
    (P : MvPolynomial (Fin n) ℝ) (hp : Multi P) (hd : P.totalDegree ≤ d) :
    (∫ g, 𝔼 x, MvPolynomial.eval (blend a b x g) P ^ 4 ∂gauss (Fin n)) ≤
       9^d * 9^d * gsq P ^ 2 := by
  let f (x : Cube n) (g : Fin n → ℝ) := MvPolynomial.eval (blend a b x g) P
  let Q (x : Cube n) := affine (fun i => b i * coord x i) a P
  let R (g : Fin n → ℝ) := affine (fun i => a i * g i) b P
  have hq (x g) : f x g = MvPolynomial.eval g (Q x) := by
    simp only [Q, eval_affine, f]
    refine congrArg (fun u => MvPolynomial.eval u P) ?_
    funext i
    exact add_comm _ _
  have hr (g x) : f x g = MvPolynomial.eval (coord x) (R g) := (eval_affine _ _ _ _).symm
  have hint (x) (k : ℕ) : Integrable (fun g => f x g ^ k) (gauss (Fin n)) := by
    simp_rw [hq]
    exact int_pow _ _
  rw [← blend_second a b hab P hp]
  refine mixed_fourth f (by positivity) (by positivity) (fun x => hint x 2) (fun x => hint x 4) ?_ ?_
  · intro g
    simp_rw [hr]
    exact sign_fourth _ d (R g) ((degree_affine _ _ _).trans hd)
  · intro x
    simp_rw [hq]
    exact gauss_fourth_moment d (Q x) ((degree_affine _ _ _).trans hd)

end
end Sharp.Transfer
