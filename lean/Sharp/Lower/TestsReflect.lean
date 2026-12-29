import Sharp.Lower.TestsLines
import Sharp.Arc.Loss

/-! Tests in §7.3, invariance of the four tests under coordinate reflections. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι]

section diag
variable [DecidableEq ι] {s : ι → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)

theorem reflect_eq_rotP (s : ι → ℝ) (P : MvPolynomial ι ℝ) :
    reflect s P = rotP (Matrix.diagonal s) P := by
  unfold reflect rotP
  congr 2
  funext i
  simp [linP, Matrix.diagonal_apply, ite_smul, MvPolynomial.smul_eq_C_mul]

include hs
omit [Fintype ι] [DecidableEq ι] in
theorem sign_mul_self (i : ι) : s i * s i = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num

theorem diagonal_sign_sq : Matrix.diagonal s * Matrix.diagonal s = (1 : Matrix ι ι ℝ) := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact sign_mul_self hs i

theorem diagonal_mem : Matrix.diagonal s ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose]
  exact diagonal_sign_sq hs

theorem measurePreserving_sign : MeasurePreserving (fun x : ι → ℝ => s * x) (gauss ι) (gauss ι) := by
  have h := gauss_orthogonal _ (diagonal_mem hs)
  have e : (Matrix.diagonal s).mulVec = fun x : ι → ℝ => s * x := by
    funext x i; rw [Matrix.mulVec_diagonal]; rfl
  rwa [e] at h

theorem gsq_reflect (P : MvPolynomial ι ℝ) : gsq (reflect s P) = gsq P := by
  rw [reflect_eq_rotP, gsq_rot _ (diagonal_mem hs)]

theorem gmean_reflect (P : MvPolynomial ι ℝ) : gmean (reflect s P) = gmean P := by
  have h := ip_rot _ (diagonal_mem hs) P 1
  rw [show rotP (Matrix.diagonal s) (1 : MvPolynomial ι ℝ) = 1 from map_one _] at h
  rw [gmean_eq_ip, gmean_eq_ip, reflect_eq_rotP, h]

theorem gram_reflect (P : MvPolynomial ι ℝ) : gram (reflect s P) =
    Matrix.diagonal s * gram P * Matrix.diagonal s := by
  rw [reflect_eq_rotP, gram_rot _ (diagonal_mem hs), Matrix.diagonal_transpose]

theorem genergy_reflect (P : MvPolynomial ι ℝ) : genergy (reflect s P) = genergy P := by
  unfold genergy
  rw [gram_reflect hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, diagonal_sign_sq hs, Matrix.one_mul]

theorem gramSq_reflect (P : MvPolynomial ι ℝ) : gramSq (reflect s P) = gramSq P := by
  unfold gramSq
  have e : gram (reflect s P) * gram (reflect s P) =
      Matrix.diagonal s * (gram P * gram P) * Matrix.diagonal s := by
    rw [gram_reflect hs]
    calc _ = Matrix.diagonal s * gram P * (Matrix.diagonal s * Matrix.diagonal s) * gram P *
          Matrix.diagonal s := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [diagonal_sign_sq hs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, diagonal_sign_sq hs, Matrix.one_mul]

theorem measurePreserving_sign3 : MeasurePreserving
    (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => (s * p.1, (s * p.2.1, s * p.2.2)))
    (gauss3 ι) (gauss3 ι) :=
  (measurePreserving_sign hs).prod ((measurePreserving_sign hs).prod (measurePreserving_sign hs))
end diag

omit [Fintype ι] in
theorem cval_reflect (β : ℝ) (s : ι → ℝ) (P : MvPolynomial ι ℝ) (w w' : ι → ℝ) :
    cval β (reflect s P) w w' = cval β P (s * w) (s * w') := by
  unfold cval reflect
  rw [MvPolynomial.comp_aeval_apply]
  congr 3
  funext i
  simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Complex.coe_algebraMap,
    Pi.mul_apply]
  push_cast
  ring

omit [Fintype ι] in
theorem rot_sign (s : ι → ℝ) (θ : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    (rot θ (s * p.1, s * p.2)).1 = s * (rot θ p).1 := by
  funext i; simp only [rot, Pi.mul_apply]; ring

theorem testScore_reflect {s : ι → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (P : MvPolynomial ι ℝ)
    (a β θ ℓ : ℝ) : testScore a β θ ℓ (reflect s P) = testScore a β θ ℓ P := by
  classical
  unfold testScore
  rw [gsq_reflect hs]
  congr 1
  have hm := measurePreserving_sign3 hs
  have h := integral_map (μ := gauss3 ι) hm.measurable.aemeasurable
    (f := fun p => psi (ℓ / Real.sqrt 2) (cval β P p.2.1 p.1 / Real.sqrt (gsq P + a))
      (cval β P (rot θ p.2).1 p.1 / Real.sqrt (gsq P + a)))
    (by rw [hm.map_eq]
        have h1 := continuous_pair β θ P
        exact ((continuous_psi (ℓ / Real.sqrt 2)).comp
          (((continuous_fst.comp h1).div_const _).prodMk
            ((continuous_snd.comp h1).div_const _))).aestronglyMeasurable)
  rw [hm.map_eq] at h
  rw [h]
  simp only [cval_reflect, rot_sign]

theorem test_reflect : TestsSpec.TestReflect := by
  intro ι _ P s hs a k K δ β θ ℓ
  classical
  refine ⟨?_, ?_, ?_, testScore_reflect hs P a β θ ℓ⟩
  · unfold testNorm; rw [gsq_reflect hs]
  · unfold testRatio gvar; rw [gsq_reflect hs, gmean_reflect hs]
  · unfold testPlanar; rw [gsq_reflect hs, genergy_reflect hs, gramSq_reflect hs]

end
end Sharp
