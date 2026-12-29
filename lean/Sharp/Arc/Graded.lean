import Sharp.Arc.ScoreBasic
import Sharp.Lower.Lindeberg
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-! Functions of one variable with graded bounds on their first three derivatives, and the
integration of their Taylor remainders. -/
namespace Sharp
open MeasureTheory Filter Topology
noncomputable section

/-- The `k`-th derivative is at most `C X^k` everywhere, for `k ≤ 3`. -/
structure Gr (C X : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  bound : ∀ k : ℕ, k ≤ 3 → ∀ t, |iteratedDeriv k f t| ≤ C * X ^ k

theorem Gr.mono {C C' X X' : ℝ} {f : ℝ → ℝ} (h : Gr C X f) (hX : 0 ≤ X) (hC' : 0 ≤ C')
    (hCC : C ≤ C') (hXX : X ≤ X') : Gr C' X' f :=
  ⟨h.smooth, fun k hk t => (h.bound k hk t).trans
    ((mul_le_mul_of_nonneg_right hCC (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hXX k) hC'))⟩

theorem gr_const {C X : ℝ} (hX : 0 ≤ X) {c : ℝ} (hc : |c| ≤ C) : Gr C X fun _ => c := by
  refine ⟨contDiff_const, fun k _ t => ?_⟩
  rw [iteratedDeriv_const]
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  split_ifs with h
  · subst h; simpa using hc
  · rw [abs_zero]; positivity

theorem Gr.add {C C' X : ℝ} {f g : ℝ → ℝ} (hf : Gr C X f) (hg : Gr C' X g) :
    Gr (C + C') X fun t => f t + g t := by
  refine ⟨hf.smooth.add hg.smooth, fun k hk t => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have h := iteratedDeriv_fun_add (x := t) (hf.smooth.contDiffAt.of_le hk')
    (hg.smooth.contDiffAt.of_le hk')
  rw [h, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound k hk t) (hg.bound k hk t))

theorem Gr.mul {C C' X : ℝ} {f g : ℝ → ℝ} (hf : Gr C X f) (hg : Gr C' X g) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') : Gr (8 * C * C') X fun t => f t * g t := by
  refine ⟨hf.smooth.mul hg.smooth, fun k hk t => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have h := norm_iteratedFDeriv_mul_le hf.smooth hg.smooth t hk'
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans ?_
  have h1 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |iteratedDeriv i f t| *
      |iteratedDeriv (k - i) g t| ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * C' * X ^ k) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul (hf.bound i (hi'.trans hk) t) (hg.bound (k - i) ((Nat.sub_le _ _).trans hk) t)
      (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    calc C * X ^ i * (C' * X ^ (k - i)) = C * C' * (X ^ i * X ^ (k - i)) := by ring
      _ = C * C' * X ^ k := by rw [← pow_add, Nat.add_sub_cancel' hi']
  refine h1.trans ?_
  rw [← Finset.sum_mul]
  have h2 : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have h3 : (2 : ℝ) ^ k ≤ 8 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
      _ = 8 := by norm_num
  rw [h2]
  calc (2 : ℝ) ^ k * (C * C' * X ^ k) ≤ 8 * (C * C' * X ^ k) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 8 * C * C' * X ^ k := by ring

theorem Gr.const_mul {C X : ℝ} {f : ℝ → ℝ} (hf : Gr C X f) (a : ℝ) :
    Gr (|a| * C) X fun t => a * f t := by
  refine ⟨contDiff_const.mul hf.smooth, fun k hk t => ?_⟩
  have h : iteratedDeriv k (fun t => a * f t) t = a * iteratedDeriv k f t :=
    iteratedDeriv_const_mul_field a f
  rw [h, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound k hk t) (abs_nonneg a)

/-- Composition with a function having bounded derivatives. -/
theorem gr_comp {J f : ℝ → ℝ} {B X : ℝ} (hJ : ContDiff ℝ 3 J)
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x, |iteratedDeriv k J x| ≤ B) (hf : ContDiff ℝ 3 f)
    (hX : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ t, |iteratedDeriv k f t| ≤ X ^ k) (hX0 : 0 ≤ X) :
    Gr (6 * B) X fun t => J (f t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num) 0)
  refine ⟨hJ.comp hf, fun k hk t => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have h := norm_iteratedFDeriv_comp_le hJ hf hk' t (C := B) (D := X)
    (fun i hi => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hB i (hi.trans hk) _)
    (fun i hi hi' => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hX i hi (hi'.trans hk) t)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB0) (by positivity))
  have : k.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hk
  exact_mod_cast this

/-- Three explicit derivatives. -/
theorem gr_of_derivs {f f1 f2 f3 : ℝ → ℝ} {C X : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (h3 : ∀ t, HasDerivAt f2 (f3 t) t) (hc : Continuous f3)
    (b0 : ∀ t, |f t| ≤ C) (b1 : ∀ t, |f1 t| ≤ C * X) (b2 : ∀ t, |f2 t| ≤ C * X ^ 2)
    (b3 : ∀ t, |f3 t| ≤ C * X ^ 3) : Gr C X f := by
  have e1 : deriv f = f1 := funext fun t => (h1 t).deriv
  have e2 : deriv f1 = f2 := funext fun t => (h2 t).deriv
  have e3 : deriv f2 = f3 := funext fun t => (h3 t).deriv
  have i0 : iteratedDeriv 0 f = f := iteratedDeriv_zero
  have i1 : iteratedDeriv 1 f = f1 := by rw [iteratedDeriv_one, e1]
  have i2 : iteratedDeriv 2 f = f2 := by rw [iteratedDeriv_succ, i1, e2]
  have i3 : iteratedDeriv 3 f = f3 := by rw [iteratedDeriv_succ, i2, e3]
  have hs : ContDiff ℝ (3 : ℕ) f := by
    refine contDiff_nat_iff_iteratedDeriv.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
    · interval_cases m
      · rw [i0]; exact continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
      · rw [i1]; exact continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
      · rw [i2]; exact continuous_iff_continuousAt.2 fun t => (h3 t).continuousAt
      · rw [i3]; exact hc
    · interval_cases m
      · rw [i0]; exact fun t => (h1 t).differentiableAt
      · rw [i1]; exact fun t => (h2 t).differentiableAt
      · rw [i2]; exact fun t => (h3 t).differentiableAt
  refine ⟨by exact_mod_cast hs, fun k hk t => ?_⟩
  interval_cases k
  · rw [i0]; simpa using b0 t
  · rw [i1]; simpa using b1 t
  · rw [i2]; exact b2 t
  · rw [i3]; exact b3 t

/-- Cubic Taylor remainder. -/
theorem Gr.taylor {C X : ℝ} {f : ℝ → ℝ} (hf : Gr C X f) (z h : ℝ) :
    |f (z + h) - f z - iteratedDeriv 1 f z * h - iteratedDeriv 2 f z / 2 * h ^ 2| ≤
      C * X ^ 3 * |h| ^ 3 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hne : z ≠ z + h := by simpa using hh
  obtain ⟨x', -, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
    (by norm_num; exact hf.smooth.contDiffOn)
  have hu : UniqueDiffOn ℝ (Set.uIcc z (z + h)) := uniqueDiffOn_uIcc hne
  have hd (k : ℕ) (hk : k ≤ 3) : iteratedDerivWithin k f (Set.uIcc z (z + h)) z =
      iteratedDeriv k f z :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.smooth.contDiffAt.of_le (by exact_mod_cast hk)) Set.left_mem_uIcc
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num)] at hx'
  simp only [add_sub_cancel_left, smul_eq_mul, iteratedDeriv_zero] at hx'
  norm_num [Nat.factorial] at hx'
  have e : f (z + h) - f z - iteratedDeriv 1 f z * h - iteratedDeriv 2 f z / 2 * h ^ 2 =
      iteratedDeriv 3 f x' * h ^ 3 / 6 := by
    rw [← hx', iteratedDeriv_one]; ring
  rw [e, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h3 := mul_le_mul_of_nonneg_right (hf.bound 3 le_rfl x') (by positivity : 0 ≤ |h| ^ 3)
  have h4 : 0 ≤ |iteratedDeriv 3 f x'| * |h| ^ 3 := by positivity
  linarith

theorem Gr.test {C X : ℝ} {f : ℝ → ℝ} (hf : Gr C X f) : Test f (C * X ^ 3) where
  cont := hf.smooth.continuous
  bdd := ⟨C, fun x => by simpa using hf.bound 0 (by norm_num) x⟩
  taylor := ⟨iteratedDeriv 1 f, fun z => iteratedDeriv 2 f z / 2, hf.taylor⟩

/-- Changing the variable affinely rescales the cubic constant. -/
theorem Test.affine {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    Test (fun t => g (h * t + c)) (M * h ^ 3) := by
  obtain ⟨g1, g2, ht⟩ := hg.taylor
  refine ⟨hg.cont.comp (by fun_prop), ?_, fun z => g1 (h * z + c) * h, fun z => g2 (h * z + c) * h ^ 2,
    fun z t => ?_⟩
  · obtain ⟨B, hB⟩ := hg.bdd
    exact ⟨B, fun x => hB _⟩
  · have := ht (h * z + c) (h * t)
    rw [abs_mul, abs_of_nonneg hh] at this
    rw [show h * (z + t) + c = h * z + c + h * t by ring]
    calc |g (h * z + c + h * t) - g (h * z + c) - g1 (h * z + c) * h * t -
          g2 (h * z + c) * h ^ 2 * t ^ 2|
        = |g (h * z + c + h * t) - g (h * z + c) - g1 (h * z + c) * (h * t) -
          g2 (h * z + c) * (h * t) ^ 2| := by congr 1; ring
      _ ≤ _ := this
      _ = M * h ^ 3 * |t| ^ 3 := by ring

theorem Test.mono {g : ℝ → ℝ} {M M' : ℝ} (hg : Test g M) (h : M ≤ M') : Test g M' := by
  obtain ⟨g1, g2, ht⟩ := hg.taylor
  exact ⟨hg.cont, hg.bdd, g1, g2, fun z t => (ht z t).trans
    (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem test_const (c : ℝ) : Test (fun _ => c) 0 :=
  ⟨continuous_const, ⟨|c|, fun _ => le_rfl⟩, fun _ => 0, fun _ => 0, fun z t => by simp⟩

/-- Derivatives in a parameter are measurable. -/
theorem measurable_deriv_param {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : ∀ t, Measurable fun ω => f ω t) (hd : ∀ ω, Differentiable ℝ (f ω)) (t : ℝ) :
    Measurable fun ω => deriv (f ω) t := by
  have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω =>
    (1 / ((n : ℝ) + 1))⁻¹ * (f ω (t + 1 / ((n : ℝ) + 1)) - f ω t)) (fun n => ?_) ?_
  · exact ((hf _).sub (hf _)).const_mul _
  · refine tendsto_pi_nhds.2 fun ω => ?_
    exact ((hd ω t).hasDerivAt.tendsto_slope_zero).comp hlim

/-- Pointwise Taylor remainders can be integrated. -/
theorem gr_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ → ℝ} {X : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ ω, Gr C (X ω) (f ω))
    (hm : ∀ t, Measurable fun ω => f ω t) (hX1 : ∀ ω, 1 ≤ X ω)
    (hXi : Integrable (fun ω => X ω ^ 4) μ) :
    Test (fun t => ∫ ω, f ω t ∂μ) (C * ∫ ω, X ω ^ 4 ∂μ) := by
  have hle : ∀ ω (k : ℕ), k ≤ 4 → X ω ^ k ≤ X ω ^ 4 := fun ω k hk =>
    pow_le_pow_right₀ (hX1 ω) hk
  have b0 : ∀ ω t, |f ω t| ≤ C := fun ω t => by simpa using (hf ω).bound 0 (by norm_num) t
  have d1 (ω : Ω) : Differentiable ℝ (f ω) := (hf ω).smooth.differentiable (by norm_num)
  have d2 (ω : Ω) : Differentiable ℝ (iteratedDeriv 1 (f ω)) :=
    (hf ω).smooth.differentiable_iteratedDeriv 1 (by norm_num)
  have m1 (t : ℝ) : Measurable fun ω => iteratedDeriv 1 (f ω) t := by
    simp only [iteratedDeriv_one]; exact measurable_deriv_param hm d1 t
  have m2 (t : ℝ) : Measurable fun ω => iteratedDeriv 2 (f ω) t := by
    have h := measurable_deriv_param m1 d2 t
    simpa only [← iteratedDeriv_succ] using h
  have i0 (t : ℝ) : Integrable (fun ω => f ω t) μ :=
    Integrable.of_bound (hm t).aestronglyMeasurable C (Eventually.of_forall fun ω => b0 ω t)
  have ib {k : ℕ} (hk : k ≤ 3) (t : ℝ) (hmk : Measurable fun ω => iteratedDeriv k (f ω) t) :
      Integrable (fun ω => iteratedDeriv k (f ω) t) μ :=
    (hXi.const_mul C).mono' hmk.aestronglyMeasurable (Eventually.of_forall fun ω =>
      ((hf ω).bound k hk t).trans (mul_le_mul_of_nonneg_left (hle ω k (by omega)) hC))
  have i1 (t : ℝ) := ib (k := 1) (by norm_num) t (m1 t)
  have i2 (t : ℝ) := ib (k := 2) (by norm_num) t (m2 t)
  refine ⟨?_, ⟨C, fun t => ?_⟩, fun z => ∫ ω, iteratedDeriv 1 (f ω) z ∂μ,
    fun z => ∫ ω, iteratedDeriv 2 (f ω) z / 2 ∂μ, fun z h => ?_⟩
  · exact continuous_of_dominated (fun t => (hm t).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun ω => b0 ω t) (integrable_const C)
      (Eventually.of_forall fun ω => (hf ω).smooth.continuous)
  · have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => f ω t) (C := C)
      (Eventually.of_forall fun ω => b0 ω t)
    simpa using h
  · have e : ∫ ω, f ω (z + h) ∂μ - ∫ ω, f ω z ∂μ - (∫ ω, iteratedDeriv 1 (f ω) z ∂μ) * h -
        (∫ ω, iteratedDeriv 2 (f ω) z / 2 ∂μ) * h ^ 2 =
        ∫ ω, (f ω (z + h) - f ω z - iteratedDeriv 1 (f ω) z * h -
          iteratedDeriv 2 (f ω) z / 2 * h ^ 2) ∂μ := by
      have j1 : Integrable (fun ω => f ω (z + h) - f ω z) μ := (i0 _).sub (i0 _)
      have j2 : Integrable (fun ω => iteratedDeriv 1 (f ω) z * h) μ := (i1 z).mul_const h
      have j3 : Integrable (fun ω => iteratedDeriv 2 (f ω) z / 2 * h ^ 2) μ :=
        ((i2 z).div_const 2).mul_const _
      have j4 : Integrable (fun ω => f ω (z + h) - f ω z - iteratedDeriv 1 (f ω) z * h) μ :=
        j1.sub j2
      rw [integral_sub j4 j3, integral_sub j1 j2, integral_sub (i0 _) (i0 _),
        integral_mul_const, integral_mul_const]
    rw [e, ← integral_const_mul, ← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hXi.const_mul C).mul_const _)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact ((hf ω).taylor z h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle ω 3 (by norm_num)) hC) (by positivity))

end
end Sharp
