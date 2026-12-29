import Sharp.Lower.Recursion
import Sharp.Lower.GaussPoly

/-! Replacement of signs by standard Gaussians, one coordinate at a time. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- A bounded continuous test with a uniform cubic Taylor remainder. -/
structure Test (g : ℝ → ℝ) (M : ℝ) : Prop where
  cont : Continuous g
  bdd : ∃ B, ∀ x, |g x| ≤ B
  taylor : ∃ g1 g2 : ℝ → ℝ, ∀ z h, |g (z + h) - g z - g1 z * h - g2 z * h ^ 2| ≤ M * |h| ^ 3

theorem Test.integrable {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => g (f x)) μ := by
  obtain ⟨B, hB⟩ := hg.bdd
  exact Integrable.of_bound (hg.cont.measurable.comp hf).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => hB _)

theorem abs_cube_moment : ∫ t, |t| ^ 3 ∂gaussianReal 0 1 ≤ 2 := by
  have h2 := (gauss_moments 1).1
  have h4 := (gauss_moments 2).1
  norm_num [evenMoment, Nat.factorial] at h2 h4
  have hi : Integrable (fun t : ℝ => (t ^ 2 + t ^ 4) / 2) (gaussianReal 0 1) :=
    ((integrable_pow_gauss 2).add (integrable_pow_gauss 4)).div_const 2
  have := integral_mono_of_nonneg (μ := gaussianReal 0 1) (f := fun t : ℝ => |t| ^ 3)
    (Filter.Eventually.of_forall fun t => by positivity) hi
    (Filter.Eventually.of_forall fun t => by
      show |t| ^ 3 ≤ (t ^ 2 + t ^ 4) / 2
      have h : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      have h' : t ^ 4 = |t| ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h]; ring
      rw [h, h']; nlinarith [mul_nonneg (sq_nonneg |t|) (sq_nonneg (|t| - 1))])
  rw [integral_div, integral_add (integrable_pow_gauss 2) (integrable_pow_gauss 4), h2, h4] at this
  linarith

theorem one_step {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) (hM : 0 ≤ M) (z a : ℝ) :
    |(g (z + a) + g (z - a)) / 2 - ∫ t, g (z + a * t) ∂gaussianReal 0 1| ≤ 3 * M * |a| ^ 3 := by
  obtain ⟨g1, g2, h⟩ := hg.taylor
  have hi : Integrable (fun t : ℝ => g (z + a * t)) (gaussianReal 0 1) :=
    hg.integrable _ (by fun_prop)
  have h1 : ∫ t, g1 z * (a * t) ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_const_mul, integral_id_gaussianReal]; ring
  have h2 : ∫ t, g2 z * (a * t) ^ 2 ∂gaussianReal 0 1 = g2 z * a ^ 2 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_const_mul]
    have := (gauss_moments 1).1
    norm_num [evenMoment, Nat.factorial] at this
    rw [this]; ring
  have i1 : Integrable (fun t : ℝ => g1 z * (a * t)) (gaussianReal 0 1) := by
    simpa using ((integrable_pow_gauss 1).const_mul a).const_mul (g1 z)
  have i2 : Integrable (fun t : ℝ => g2 z * (a * t) ^ 2) (gaussianReal 0 1) := by
    simp_rw [mul_pow]; exact ((integrable_pow_gauss 2).const_mul _).const_mul _
  have hR : |∫ t, (g (z + a * t) - g z - g1 z * (a * t) - g2 z * (a * t) ^ 2) ∂gaussianReal 0 1|
      ≤ 2 * M * |a| ^ 3 := by
    have i3 : Integrable (fun t : ℝ => M * |a| ^ 3 * |t| ^ 3) (gaussianReal 0 1) := by
      refine Integrable.const_mul ?_ _
      simpa [abs_pow] using (integrable_pow_gauss 3).abs
    have hb : ∀ t : ℝ, ‖g (z + a * t) - g z - g1 z * (a * t) - g2 z * (a * t) ^ 2‖ ≤
        M * |a| ^ 3 * |t| ^ 3 := by
      intro t
      rw [Real.norm_eq_abs]
      refine (h z (a * t)).trans (le_of_eq ?_)
      rw [abs_mul]; ring
    have hc := norm_integral_le_of_norm_le i3 (Filter.Eventually.of_forall hb)
    rw [Real.norm_eq_abs] at hc
    refine hc.trans ?_
    · rw [integral_const_mul]
      nlinarith [abs_cube_moment, mul_nonneg hM (pow_nonneg (abs_nonneg a) 3)]
  have e : ∫ t, (g (z + a * t) - g z - g1 z * (a * t) - g2 z * (a * t) ^ 2) ∂gaussianReal 0 1 =
      (∫ t, g (z + a * t) ∂gaussianReal 0 1) - g z - g2 z * a ^ 2 := by
    have j1 : Integrable (fun t : ℝ => g (z + a * t) - g z) (gaussianReal 0 1) :=
      hi.sub (integrable_const _)
    have j2 : Integrable (fun t : ℝ => g (z + a * t) - g z - g1 z * (a * t)) (gaussianReal 0 1) :=
      j1.sub i1
    rw [integral_sub j2 i2, integral_sub j1 i1, integral_sub hi (integrable_const _), h1, h2]
    simp
  rw [e] at hR
  have hp := h z a
  have hn := h z (-a)
  rw [abs_neg] at hn
  rw [← sub_eq_add_neg] at hn
  rw [abs_le] at *
  constructor <;> nlinarith [hR.1, hR.2, hp.1, hp.2, hn.1, hn.2]

/-- The replacement bound, uniform in the shift `s`. -/
theorem lindeberg {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) (hM : 0 ≤ M) :
    ∀ (n : ℕ) (a : Fin n → ℝ) (s : ℝ),
      |𝔼 x, g (s + clin a x) - ∫ y, g (s + lin a y) ∂gauss (Fin n)| ≤
        3 * M * ∑ i, |a i| ^ 3 := by
  intro n
  induction n with
  | zero => intro a s; simp [clin, lin]
  | succ n ih =>
    intro a s
    set b := Fin.tail a
    let H : ℝ → ℝ := fun u => ∫ y, g (u + lin b y) ∂gauss (Fin n)
    have h1 : 𝔼 x, g (s + clin a x) =
        (𝔼 x : Cube n, g (s + a 0 + clin b x) + 𝔼 x : Cube n, g (s - a 0 + clin b x)) / 2 := by
      rw [expect_cons, ← expect_add_distrib, expect_div]
      refine expect_congr rfl fun x _ => ?_
      rw [clin_cons, clin_cons]
      simp only [if_true, Bool.false_eq_true, if_false]
      congr 3 <;> ring
    have hml := measurable_lin b
    have hF : ∫ y, g (s + lin a y) ∂gauss (Fin (n + 1)) =
        ∫ y, ∫ t, g (s + lin b y + a 0 * t) ∂gaussianReal 0 1 ∂gauss (Fin n) := by
      rw [integral_lin_cons a (fun u => g (s + u)) (hg.cont.measurable.comp (by fun_prop)),
        integral_prod_symm]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        show g _ = g _
        congr 1; ring
      · exact hg.integrable _ (by fun_prop)
    have hI : ∀ u, Integrable (fun y => g (u + lin b y)) (gauss (Fin n)) := fun u =>
      hg.integrable _ (by fun_prop)
    have hJ : Integrable (fun y => ∫ t, g (s + lin b y + a 0 * t) ∂gaussianReal 0 1)
        (gauss (Fin n)) := by
      have : Integrable (fun z : (Fin n → ℝ) × ℝ => g (s + lin b z.1 + a 0 * z.2))
          ((gauss (Fin n)).prod (gaussianReal 0 1)) := hg.integrable _ (by fun_prop)
      exact this.integral_prod_left
    have h2 : |(H (s + a 0) + H (s - a 0)) / 2 - ∫ y, g (s + lin a y) ∂gauss (Fin (n + 1))| ≤
        3 * M * |a 0| ^ 3 := by
      rw [hF]
      have : (H (s + a 0) + H (s - a 0)) / 2 -
          ∫ y, ∫ t, g (s + lin b y + a 0 * t) ∂gaussianReal 0 1 ∂gauss (Fin n) =
          ∫ y, ((g (s + lin b y + a 0) + g (s + lin b y - a 0)) / 2 -
            ∫ t, g (s + lin b y + a 0 * t) ∂gaussianReal 0 1) ∂gauss (Fin n) := by
        have e1 : ∀ y, g (s + lin b y + a 0) = g (s + a 0 + lin b y) := fun y => by congr 1; ring
        have e2 : ∀ y, g (s + lin b y - a 0) = g (s - a 0 + lin b y) := fun y => by congr 1; ring
        simp_rw [e1, e2]
        have j1 : Integrable (fun y => (g (s + a 0 + lin b y) + g (s - a 0 + lin b y)) / 2)
            (gauss (Fin n)) := ((hI (s + a 0)).add (hI (s - a 0))).div_const 2
        rw [integral_sub j1 hJ, integral_div,
          integral_add (hI _) (hI _)]
      rw [this]
      have hb : ∀ y : Fin n → ℝ, ‖(g (s + lin b y + a 0) + g (s + lin b y - a 0)) / 2 -
          ∫ t, g (s + lin b y + a 0 * t) ∂gaussianReal 0 1‖ ≤ 3 * M * |a 0| ^ 3 := fun y =>
        one_step hg hM _ _
      have hc := norm_integral_le_of_norm_le_const (μ := gauss (Fin n))
        (Filter.Eventually.of_forall hb)
      simpa using hc
    have i1 := ih b (s + a 0)
    have i2 := ih b (s - a 0)
    rw [h1, sum_cons a fun t => |t| ^ 3]
    change |_ - H (s + a 0)| ≤ _ at i1
    change |_ - H (s - a 0)| ≤ _ at i2
    rw [abs_le] at *
    constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, h2.1, h2.2]

#print axioms lindeberg
end
end Sharp
