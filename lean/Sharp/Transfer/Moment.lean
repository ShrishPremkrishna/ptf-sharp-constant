import Sharp.Transfer.Blend
import Sharp.Transfer.Split

/-! The hybrid substitutions: coordinates in S are Gaussian slices, the
others Boolean restrictions with mask T. Third moment of one direction. -/
namespace Sharp.Transfer
open Finset MvPolynomial MeasureTheory ProbabilityTheory Function
open scoped BigOperators
noncomputable section
variable {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}

def hA (a : ℝ) (S T : Finset (Fin n)) (z : Cube n) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ S then a * g i else outside T z i

def hB (b : ℝ) (S T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then b else keeping T i

def weightA (a : ℝ) (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then a else 0
def weightB (b : ℝ) (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then b else 1

lemma weight_sq {a b : ℝ} (hab : a^2+b^2=1) (S : Finset (Fin n)) (i : Fin n) :
    weightA a S i ^ 2 + weightB b S i ^ 2 = 1 := by
  unfold weightA weightB
  split_ifs
  · exact hab
  · norm_num

lemma onCube_hybrid (a b : ℝ) (S T : Finset (Fin n)) (z y : Cube n) (g : Fin n → ℝ)
    (Q : MvPolynomial (Fin n) ℝ) :
    onCube (affine (hA a S T z g) (hB b S T) Q) y =
      eval (blend (weightA a S) (weightB b S) (splice (S ∪ T) z y) g) Q := by
  unfold onCube
  rw [eval_affine]
  apply congrArg (fun u => eval u Q)
  funext i
  by_cases h : i ∈ S
  · simp [hA, hB, blend, weightA, weightB, coord, splice, h]
  · by_cases h' : i ∈ T <;>
      simp [hA, hB, blend, weightA, weightB, coord, splice, outside, keeping, h, h']

/-- The integrand which bounds the cube of a norm. -/
def cubic (a b l : ℝ) (S : Finset (Fin n)) (Q : MvPolynomial (Fin n) ℝ) (x : Cube n)
    (g : Fin n → ℝ) : ℝ :=
  (l * eval (blend (weightA a S) (weightB b S) x g) Q ^ 2 +
    eval (blend (weightA a S) (weightB b S) x g) Q ^ 4 / l) / 2

lemma eval_blend_int (u v : Fin n → ℝ) (x : Cube n) (Q : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Integrable (fun g => eval (blend u v x g) Q ^ k) (gauss (Fin n)) := by
  have h := int_pow (affine (fun i => v i * coord x i) u Q) k
  simp only [eval_affine] at h
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  have : (fun i => v i * coord x i + u i * g i) = blend u v x g := by
    funext i; exact add_comm _ _
  simp only [this]

lemma cubic_int (a b l : ℝ) (S : Finset (Fin n)) (Q : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    Integrable (cubic a b l S Q x) (gauss (Fin n)) :=
  (((eval_blend_int _ _ x Q 2).const_mul l).add
    ((eval_blend_int _ _ x Q 4).div_const l)).div_const 2

lemma cube_bound {s l m : ℝ} (hl : 0 < l) (h : s^4 ≤ m) : s^3 ≤ (l * s^2 + m/l)/2 := by
  have h1 : s^4/l ≤ m/l := by gcongr
  have h2 : 0 ≤ s^2 * (s - l)^2 / l := by positivity
  have h3 : s^2 * (s-l)^2 / l = s^4/l - 2*s^3 + l*s^2 := by field_simp; ring
  linarith

lemma gnorm_cubic (hp : Multi P) (i : Fin n) (a b : ℝ) {l : ℝ} (hl : 0 < l)
    (S T : Finset (Fin n)) (z : Cube n) (g : Fin n → ℝ) :
    gnorm (dirH i (hA a S T z g) (hB b S T) P) ^ 3 ≤
      𝔼 y, cubic a b l S (pderiv i P) (splice (S ∪ T) z y) g := by
  let H := dirH i (hA a S T z g) (hB b S T) P
  have h2 : gsq H = 𝔼 y, onCube H y ^ 2 := (second_eq (dirH_multi hp i _ _)).symm
  have h0 : 0 ≤ gsq H := by rw [h2]; exact expect_nonneg fun _ _ => sq_nonneg _
  have hs : gnorm H ^ 2 = gsq H := Real.sq_sqrt h0
  have h4 : gnorm H ^ 4 ≤ 𝔼 y, onCube H y ^ 4 := by
    have h := variance_nonneg (fun y => onCube H y ^ 2)
    rw [variance_eq] at h
    simp only [mean, ← pow_mul, show 2*2 = 4 by rfl, ← h2] at h
    calc gnorm H ^ 4 = (gnorm H ^ 2)^2 := by ring
      _ ≤ _ := by rw [hs]; linarith
  refine (cube_bound hl h4).trans (le_of_eq ?_)
  rw [hs, h2, mul_expect, expect_div, ← expect_add_distrib, expect_div]
  refine expect_congr rfl fun y _ => ?_
  simp only [H, dirH, onCube_hybrid, cubic]

lemma cubic_total (hp : Multi P) (hd : P.totalDegree ≤ d) (i : Fin n) {a b l : ℝ}
    (hab : a^2+b^2 = 1) (hl : 0 < l) (S : Finset (Fin n)) :
    (𝔼 x, ∫ g, cubic a b l S (pderiv i P) x g ∂gauss (Fin n)) ≤
      (l * gsq (pderiv i P) + 9^d * 9^d * gsq (pderiv i P)^2 / l) / 2 := by
  have h2 := blend_second _ _ (weight_sq hab S) _ (derivative_multi hp i)
  have h4 := blend_fourth (d := d) _ _ (weight_sq hab S) _ (derivative_multi hp i)
    ((pderiv_degree i P).trans hd)
  rw [integral_expect _ fun x => eval_blend_int _ _ x _ 2] at h2
  rw [integral_expect _ fun x => eval_blend_int _ _ x _ 4] at h4
  have e (x) : (∫ g, cubic a b l S (pderiv i P) x g ∂gauss (Fin n)) =
      (l * (∫ g, eval (blend (weightA a S) (weightB b S) x g) (pderiv i P) ^ 2 ∂gauss (Fin n)) +
        (∫ g, eval (blend (weightA a S) (weightB b S) x g) (pderiv i P) ^ 4 ∂gauss (Fin n)) / l)/2 := by
    unfold cubic
    rw [integral_div, integral_add ((eval_blend_int _ _ x _ 2).const_mul l)
      ((eval_blend_int _ _ x _ 4).div_const l), integral_const_mul, integral_div]
  simp only [e]
  rw [← expect_div, expect_add_distrib, ← mul_expect, ← expect_div, h2]
  gcongr

end
end Sharp.Transfer
