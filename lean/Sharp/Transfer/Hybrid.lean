import Sharp.Transfer.Resample
import Sharp.Transfer.Measurable
import Sharp.Transfer.Moment

/-! Replacement of the Boolean restriction by the Gaussian slice in one
coordinate, with everything else averaged. -/
namespace Sharp.Transfer
open Finset MvPolynomial MeasureTheory ProbabilityTheory Function
open scoped BigOperators
noncomputable section
variable {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}

/-- Mean of the test when the coordinates in S are Gaussian. -/
def stage (F : SliceTest) (η : ℝ) (S : Finset (Fin n)) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ T, mask η T * 𝔼 z, ∫ g, F (affine (hA √(1-η) S T z g) (hB √η S T) P) ∂gauss (Fin n)

lemma hA_measurable (a : ℝ) (S T : Finset (Fin n)) (z : Cube n) (i : Fin n) :
    Measurable fun g => hA a S T z g i := by
  unfold hA
  split_ifs
  · exact measurable_const.mul (measurable_pi_apply i)
  · exact measurable_const

lemma test_int {F : SliceTest} (hF : AdmissibleTest d (@F)) (hp : Multi P)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Ω → Fin n → ℝ) (hA : ∀ i, Measurable fun w => A w i)
    (hB : ∀ i, Measurable fun w => B w i) :
    Integrable (fun w => F (affine (A w) (B w) P)) μ := by
  obtain ⟨M, hM⟩ := hF.bdd
  exact Integrable.of_bound (test_measurable hF A B hA hB hp).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w => hM _)

section cases
variable (a b : ℝ) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (T : Finset (Fin n))
  (z : Cube n) (g : Fin n → ℝ)
include hi

lemma hA_true : hA a S (T.erase i) (update z i true) g = update (hA a S T z g) i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [hA, hi, outside, coord]
  · simp [hA, outside, coord, h]

lemma hA_false : hA a S (T.erase i) (update z i false) g = update (hA a S T z g) i (-1) := by
  funext j
  by_cases h : j = i
  · subst h; simp [hA, hi, outside, coord]
  · simp [hA, outside, coord, h]

lemma hB_erase : hB b S (T.erase i) = update (hB b S T) i 0 := by
  funext j
  by_cases h : j = i
  · subst h; simp [hB, hi, keeping]
  · simp [hB, keeping, h]

lemma hA_insert : hA a S (insert i T) z g = update (hA a S T z g) i 0 := by
  funext j
  by_cases h : j = i
  · subst h; simp [hA, hi, outside]
  · simp [hA, outside, h]

lemma hB_insert : hB b S (insert i T) = update (hB b S T) i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [hB, hi, keeping]
  · simp [hB, keeping, h]

omit hi in
lemma hA_gauss (t : ℝ) :
    hA a (insert i S) T z (update g i t) = update (hA a S T z g) i (a*t) := by
  funext j
  by_cases h : j = i
  · subst h; simp [hA]
  · simp [hA, h]

omit hi in
lemma hB_gauss : hB b (insert i S) T = update (hB b S T) i b := by
  funext j
  by_cases h : j = i
  · subst h; simp [hB]
  · simp [hB, h]
end cases

lemma expect_abs_le {ι : Type} [Fintype ι] (f : ι → ℝ) : |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  simp only [Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  gcongr
  exact abs_sum_le_sum_abs _ _

lemma combine_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (c e : ℝ) :
    Integrable (fun w => c * ((f w + g w)/2) + e * h w) μ ∧
      ∫ w, (c * ((f w + g w)/2) + e * h w) ∂μ =
        c * ((∫ w, f w ∂μ + ∫ w, g w ∂μ)/2) + e * ∫ w, h w ∂μ := by
  have h1 : Integrable (fun w => c * ((f w + g w)/2)) μ := ((hf.add hg).div_const 2).const_mul c
  have h2 : Integrable (fun w => e * h w) μ := hh.const_mul e
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_div, integral_add hf hg]

theorem stage_step {F : SliceTest} (hF : AdmissibleTest d (@F)) {L : ℝ} (hL : 0 ≤ L)
    (line : ∀ P H : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d → H.totalDegree ≤ d →
      Test (fun t => F (P + t • H)) (L * gnorm H ^ 3))
    (hp : Multi P) (hd : P.totalDegree ≤ d) {η l : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hl : 0 < l)
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    |stage (@F) η S P - stage (@F) η (insert i S) P| ≤
      39 * L * ((l * gsq (pderiv i P) + 9^d * 9^d * gsq (pderiv i P)^2 / l) / 2) := by
  set a := √(1-η) with ha
  set b := √η with hb
  have ha2 : a^2 = 1-η := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = η := Real.sq_sqrt h0
  have hab : a^2+b^2 = 1 := by rw [ha2, hb2]; ring
  let A T z g := hA a S T z g
  let B T := hB b S T
  let E (T : Finset (Fin n)) (z : Cube n) (g : Fin n → ℝ) (α β : ℝ) :=
    F (affine (update (A T z g) i α) (update (B T) i β) P)
  have hE (T z α β) : Integrable (fun g => E T z g α β) (gauss (Fin n)) := by
    refine test_int hF hp _ _ _ (fun j => ?_) (fun j => measurable_const)
    by_cases h : j = i
    · subst h; simp
    · simpa [h] using hA_measurable a S T z j
  have s1 : stage (@F) η S P = ∑ T, mask η T * 𝔼 z, ∫ g,
      (a^2 * ((E T z g 1 0 + E T z g (-1) 0)/2) + b^2 * E T z g 0 1) ∂gauss (Fin n) := by
    unfold stage
    rw [mask_resample η i]
    refine sum_congr rfl fun T _ => ?_
    congr 1
    rw [cube_resample i, mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun z _ => ?_
    simp only [← ha, ← hb, hA_true a hi, hA_false a hi, hB_erase b hi, hA_insert a hi, hB_insert b hi]
    rw [(combine_integral (hE T z 1 0) (hE T z (-1) 0) (hE T z 0 1) _ _).2, ha2, hb2]
  have hG (T z) := gauss_resample i
    (fun g => F (affine (hA a (insert i S) T z g) (hB b (insert i S) T) P))
    (test_int hF hp _ _ _ (hA_measurable a _ T z) (fun j => measurable_const))
  simp only [hA_gauss, hB_gauss] at hG
  have s2 : stage (@F) η (insert i S) P = ∑ T, mask η T * 𝔼 z, ∫ g,
      ∫ t, E T z g (a*t) b ∂gaussianReal 0 1 ∂gauss (Fin n) := by
    unfold stage
    refine sum_congr rfl fun T _ => ?_
    congr 1
    refine expect_congr rfl fun z _ => ?_
    simp only [← ha, ← hb, hB_gauss]
    exact (hG T z).2
  rw [s1, s2, ← sum_sub_distrib]
  simp only [← mul_sub, ← expect_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set R := (l * gsq (pderiv i P) + 9^d * 9^d * gsq (pderiv i P)^2 / l) / 2 with hR
  have key (T : Finset (Fin n)) : |𝔼 z, ((∫ g, (a^2 * ((E T z g 1 0 + E T z g (-1) 0)/2) +
      b^2 * E T z g 0 1) ∂gauss (Fin n)) -
      ∫ g, ∫ t, E T z g (a*t) b ∂gaussianReal 0 1 ∂gauss (Fin n))| ≤ 39 * L * R := by
    refine (expect_abs_le _).trans ?_
    have hc := cubic_total hp hd i hab hl S
    rw [← expect_splice (S ∪ T)] at hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 39 * L))
    rw [mul_expect]
    refine expect_le_expect fun z _ => ?_
    have hi1 : Integrable (fun g => a^2 * ((E T z g 1 0 + E T z g (-1) 0)/2) +
        b^2 * E T z g 0 1) (gauss (Fin n)) :=
      (combine_integral (hE T z 1 0) (hE T z (-1) 0) (hE T z 0 1) _ _).1
    rw [← integral_sub hi1 (hG T z).1, ← integral_expect _ fun y => cubic_int a b l S _ _,
      ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono ((hi1.sub (hG T z).1).abs)
      ((integrable_expect _ fun y => cubic_int a b l S _ _).const_mul _) fun g => ?_
    have h := split_step F (fun P s hs => hF.symm P s hs) hL line hp hd i (A T z g) (B T)
      (Real.sqrt_nonneg (1-η)) (Real.sqrt_nonneg η) hab
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (gnorm_cubic hp i a b hl S T z g) (by positivity)
  calc _ ≤ ∑ T : Finset (Fin n), mask η T * (39 * L * R) := by
        refine sum_le_sum fun T _ => ?_
        rw [abs_mul, abs_of_nonneg (mask_nonneg h0 h1 T)]
        exact mul_le_mul_of_nonneg_left (key T) (mask_nonneg h0 h1 T)
    _ = _ := by rw [← sum_mul, mask_total, one_mul]

end
end Sharp.Transfer
