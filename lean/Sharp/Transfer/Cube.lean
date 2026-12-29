import Sharp.Transfer.Affine
import Sharp.Transfer.Spec
import Sharp.Influence

namespace Sharp.Transfer
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
variable {n : ℕ} {P : MvPolynomial (Fin n) ℝ}

def onCube (P : MvPolynomial (Fin n) ℝ) (x : Cube n) := eval (coord x) P

lemma second_eq (h : Multi P) : (𝔼 x, onCube P x ^ 2) = gsq P := by
  rw [gsq_eq, ← cip_multi h h]
  simp only [onCube, cip, pow_two]

lemma mean_eq (h : Multi P) : mean (onCube P) = gmean P := by
  have h1 : Multi (1 : MvPolynomial (Fin n) ℝ) := by
    apply multi_of_second
    intro i
    simp
  simpa only [cip, ip, map_one, mul_one, mean, onCube, gmean] using cip_multi h h1

lemma variance_eq_gvar (h : Multi P) : variance (onCube P) = gvar P := by
  rw [variance_eq, second_eq h, mean_eq h]
  rfl

lemma slope_eq_partial (h : Multi P) (i : Fin n) (x : Cube n) :
    slope (onCube P) i x = onCube (pderiv i P) x := by
  rw [slope_eq]
  unfold onCube
  rw [difference_eval h i (coord x) (coord (flip i x))
    (fun j hj => (coord_flip_ne x hj).symm), coord_flip]
  linear_combination eval (coord x) (pderiv i P) * coord_sq x i

lemma energy_eq (h : Multi P) (i : Fin n) :
    energy (onCube P) i = gsq (pderiv i P) := by
  simp only [energy, slope_eq_partial h]
  exact second_eq (derivative_multi h i)

def outside (T : Finset (Fin n)) (z : Cube n) (i : Fin n) : ℝ :=
  if i ∈ T then 0 else coord z i

def keeping (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ T then 1 else 0

lemma bslice_eq (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    bslice T z P = affine (outside T z) (keeping T) P := by
  unfold bslice affine
  have he : (fun i => if i ∈ T then (X i : MvPolynomial (Fin n) ℝ) else C (coord z i)) =
      (fun i => C (outside T z i) + keeping T i • X i) := by
    funext i
    by_cases hi : i ∈ T <;> simp [outside, keeping, hi]
  rw [he]
  rfl

lemma bslice_multi (h : Multi P) (T : Finset (Fin n)) (z : Cube n) : Multi (bslice T z P) := by
  rw [bslice_eq]
  exact affine_multi _ _ h

lemma bslice_degree (T : Finset (Fin n)) (z : Cube n) :
    (bslice T z P).totalDegree ≤ P.totalDegree := by
  rw [bslice_eq]
  exact degree_affine _ _ _

lemma onCube_bslice (T : Finset (Fin n)) (z : Cube n) (P : MvPolynomial (Fin n) ℝ) :
    onCube (bslice T z P) = slice T z (onCube P) := by
  funext x
  rw [bslice_eq]
  unfold onCube slice
  rw [eval_affine]
  apply congrArg (fun u => eval u P)
  funext i
  by_cases hi : i ∈ T <;> simp [outside, keeping, coord, splice, hi]

lemma bslice_partial (T : Finset (Fin n)) (z : Cube n) (i : Fin n) :
    pderiv i (bslice T z P) = if i ∈ T then bslice T z (pderiv i P) else 0 := by
  simp only [bslice_eq, derivative_affine]
  by_cases hi : i ∈ T <;> simp [keeping, hi]

end
end Sharp.Transfer
