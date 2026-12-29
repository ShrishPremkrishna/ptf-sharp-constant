import Sharp.Transfer.Cube
import Sharp.Transfer.Fiber
import Sharp.Lower.GradPair

/-! One coordinate of an affine substitution. The polynomial depends on it
through two orthogonal directions of equal Gaussian norm. -/
namespace Sharp.Transfer
open Finset MvPolynomial MeasureTheory ProbabilityTheory Function
open scoped BigOperators
noncomputable section
variable {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}

/-- The constant direction. -/
def dirH (i : Fin n) (A B : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :=
  affine A B (pderiv i P)

/-- The direction of the free variable. -/
def dirK (i : Fin n) (A B : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :=
  X i * dirH i A B P

/-- What does not involve coordinate i. -/
def base (i : Fin n) (A B : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :=
  affine (update A i 0) (update B i 0) P

/-- A substitution in a variable which does not occur has no effect. -/
lemma affine_free {i : Fin n} {Q : MvPolynomial (Fin n) ℝ} (h : pderiv i Q = 0)
    (A B : Fin n → ℝ) (α β : ℝ) :
    affine (update A i α) (update B i β) Q = affine A B Q := by
  unfold affine bind₁
  change eval₂Hom _ _ Q = eval₂Hom _ _ Q
  refine eval₂Hom_congr' rfl (fun j hj _ => ?_) rfl
  have hji : j ≠ i := by
    rintro rfl
    obtain ⟨k, hk, hj'⟩ := (mem_vars_iff_mem_support j).mp hj
    have hw := support_down hk (Finsupp.mem_support_iff.mp hj')
    simp [h] at hw
  simp [hji]

lemma split (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) (α β : ℝ) :
    affine (update A i α) (update B i β) P =
      base i A B P + α • dirH i A B P + β • dirK i A B P := by
  let Q := P - X i * pderiv i P
  have hQ : pderiv i Q = 0 := by
    simp only [Q]
    rw [map_sub, pderiv_mul, second_zero hp]
    simp
  have e (a b : ℝ) : affine (update A i a) (update B i b) P =
      affine A B Q + (C a + b • X i) * dirH i A B P := by
    have h : P = Q + X i * pderiv i P := by simp [Q]
    conv_lhs => rw [h]
    have h1 := affine_free hQ A B a b
    have h2 := affine_free (second_zero hp i) A B a b
    simp only [affine, dirH] at h1 h2 ⊢
    rw [map_add, map_mul, h1, h2, bind₁_X_right, update_self, update_self]
  rw [base, e, e, dirK]
  simp only [smul_eq_C_mul, map_zero]
  ring

lemma dirH_free (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) :
    pderiv i (dirH i A B P) = 0 := by
  rw [dirH, derivative_affine, second_zero hp]
  simp [affine]

lemma dirH_update (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) (α β : ℝ) :
    dirH i (update A i α) (update B i β) P = dirH i A B P := by
  exact affine_free (second_zero hp i) A B α β

lemma dirK_update (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) (α β : ℝ) :
    dirK i (update A i α) (update B i β) P = dirK i A B P := by
  rw [dirK, dirH_update hp, dirK]

lemma base_update (i : Fin n) (A B : Fin n → ℝ) (α β : ℝ) :
    base i (update A i α) (update B i β) P = base i A B P := by
  simp only [base, update_idem]

lemma dirH_multi (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) : Multi (dirH i A B P) :=
  affine_multi _ _ (derivative_multi hp i)

lemma dirK_multi (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) : Multi (dirK i A B P) := by
  apply multi_of_second
  intro j
  have h2 := second_zero (dirH_multi hp i A B) j
  by_cases h : i = j
  · subst h
    simp [dirK, dirH_free hp]
  · simp [dirK, pderiv_X_of_ne h, h2]

lemma onCube_dirK (i : Fin n) (A B : Fin n → ℝ) (x : Cube n) :
    onCube (dirK i A B P) x = coord x i * onCube (dirH i A B P) x := by
  simp [onCube, dirK]

lemma gsq_dir (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) :
    gsq (dirH i A B P) = gsq (dirK i A B P) := by
  rw [← second_eq (dirH_multi hp i A B), ← second_eq (dirK_multi hp i A B)]
  refine expect_congr rfl fun x _ => ?_
  rw [onCube_dirK, mul_pow, coord_sq, one_mul]

lemma ip_dir (hp : Multi P) (i : Fin n) (A B : Fin n → ℝ) :
    ip (dirH i A B P) (dirK i A B P) = 0 := by
  rw [← cip_multi (dirH_multi hp i A B) (dirK_multi hp i A B)]
  change 𝔼 x, onCube _ x * onCube _ x = 0
  have h := expect_flip i
    (fun x => onCube (dirH i A B P) x * onCube (dirK i A B P) x)
  have e : ∀ x, onCube (dirH i A B P) (flip i x) = onCube (dirH i A B P) x := fun x =>
    independent_eval (dirH_free hp i A B) _ _ fun j hj => coord_flip_ne x hj
  simp only [onCube_dirK, e, coord_flip] at h ⊢
  have h2 : (𝔼 x, onCube (dirH i A B P) x * (-coord x i * onCube (dirH i A B P) x)) =
      - 𝔼 x, onCube (dirH i A B P) x * (coord x i * onCube (dirH i A B P) x) := by
    rw [← expect_neg_distrib]
    exact expect_congr rfl fun x _ => by ring
  rw [h2] at h
  linarith

lemma dirH_degree (hd : P.totalDegree ≤ d) (i : Fin n) (A B : Fin n → ℝ) :
    (dirH i A B P).totalDegree ≤ d :=
  (degree_affine _ _ _).trans ((pderiv_degree i P).trans hd)

lemma dirK_degree (hp : Multi P) (hd : P.totalDegree ≤ d) (i : Fin n) (A B : Fin n → ℝ) :
    (dirK i A B P).totalDegree ≤ d := by
  have h := split hp i A B 0 1
  rw [zero_smul, one_smul, add_zero] at h
  have h' : dirK i A B P = affine (update A i 0) (update B i 1) P - base i A B P := by
    rw [h]; ring
  rw [h']
  exact (totalDegree_sub _ _).trans
    (max_le ((degree_affine _ _ _).trans hd) ((degree_affine _ _ _).trans hd))

lemma reflect_affine (s A B : Fin n → ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    reflect s (affine A B Q) = affine A (fun j => B j * s j) Q := by
  unfold reflect affine
  change bind₁ _ (bind₁ _ Q) = _
  rw [bind₁_bind₁]
  apply congrArg (fun u => bind₁ u Q)
  funext j
  simp [smul_eq_C_mul, mul_assoc]

/-- The scalar comparison, averaged over the current coordinate. -/
theorem split_step (F : SliceTest) (hF : ∀ (P : MvPolynomial (Fin n) ℝ) (s : Fin n → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) → F (reflect s P) = F P) {L : ℝ} (hL : 0 ≤ L)
    (line : ∀ P H : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d → H.totalDegree ≤ d →
      Test (fun t => F (P + t • H)) (L * gnorm H ^ 3))
    (hp : Multi P) (hd : P.totalDegree ≤ d) (i : Fin n) (A B : Fin n → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 = 1) :
    |a^2 * ((F (affine (update A i 1) (update B i 0) P) +
          F (affine (update A i (-1)) (update B i 0) P))/2) +
        b^2 * F (affine (update A i 0) (update B i 1) P) -
      ∫ t, F (affine (update A i (a*t)) (update B i b) P) ∂gaussianReal 0 1| ≤
      39 * (L * gnorm (dirH i A B P) ^ 3) := by
  have h := fiber (d := d) (@F) L hL line (base i A B P) (dirH i A B P) (dirK i A B P)
    ((degree_affine _ _ _).trans hd) (dirH_degree hd i A B) (dirK_degree hp hd i A B)
    (gsq_dir hp i A B) (ip_dir hp i A B) (fun x y => by
      rw [← split hp, ← split hp]
      rw [← hF (affine (update A i x) (update B i y) P) (update 1 i (-1)) (fun j => by
        by_cases h : j = i
        · subst h; simp
        · simp [h])]
      rw [reflect_affine]
      apply congrArg (fun u => F (affine (update A i x) u P))
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]) a b ha hb hab
  simpa only [split hp, zero_smul, one_smul, add_zero, neg_smul, ← sub_eq_add_neg] using h

end
end Sharp.Transfer
