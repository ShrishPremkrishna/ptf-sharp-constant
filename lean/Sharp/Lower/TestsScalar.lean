import Sharp.Arc.Graded

/-! Tests in §7.3, scalar part. The two functions `A/√(A²+τ²)` and `τ/√(A²+τ²)` and their quartic forms
have graded derivative bounds, and so do smooth cutoffs of such forms. -/
namespace Sharp
open MeasureTheory Filter Topology
noncomputable section

/-- `c = A/r` and `s = τ/r` with `r = √(A²+τ²)`. -/
def fc (A τ : ℝ) : ℝ := A / Real.sqrt (A ^ 2 + τ ^ 2)
def fs (A τ : ℝ) : ℝ := τ / Real.sqrt (A ^ 2 + τ ^ 2)

section
variable {A : ℝ} (hA : 0 < A)
include hA

theorem fr_pos (τ : ℝ) : 0 < Real.sqrt (A ^ 2 + τ ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem fr_sq (τ : ℝ) : Real.sqrt (A ^ 2 + τ ^ 2) ^ 2 = A ^ 2 + τ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem fc_fs (τ : ℝ) : fc A τ ^ 2 + fs A τ ^ 2 = 1 := by
  have h := fr_pos hA τ
  have h2 := fr_sq hA τ
  unfold fc fs
  rw [div_pow, div_pow, ← add_div, h2, div_self (by positivity)]

theorem abs_fc (τ : ℝ) : |fc A τ| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [fc_fs hA τ, sq_nonneg (fs A τ)])

theorem abs_fs (τ : ℝ) : |fs A τ| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [fc_fs hA τ, sq_nonneg (fc A τ)])

theorem hasDerivAt_fr (τ : ℝ) : HasDerivAt (fun τ => Real.sqrt (A ^ 2 + τ ^ 2))
    (τ / Real.sqrt (A ^ 2 + τ ^ 2)) τ := by
  have h := fr_pos hA τ
  have h1 : HasDerivAt (fun τ : ℝ => A ^ 2 + τ ^ 2) (2 * τ) τ := by
    simpa using ((hasDerivAt_id τ).pow 2).const_add (A ^ 2)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  field_simp

theorem hasDerivAt_fc (τ : ℝ) : HasDerivAt (fc A) (-(fs A τ * fc A τ ^ 2 / A)) τ := by
  have h := fr_pos hA τ
  refine ((hasDerivAt_const τ A).div (hasDerivAt_fr hA τ) h.ne').congr_deriv ?_
  unfold fc fs
  field_simp
  ring

theorem hasDerivAt_fs (τ : ℝ) : HasDerivAt (fs A) (fc A τ ^ 3 / A) τ := by
  have h := fr_pos hA τ
  refine ((hasDerivAt_id τ).div (hasDerivAt_fr hA τ) h.ne').congr_deriv ?_
  have h2 := fr_sq hA τ
  unfold fc
  simp only [id]
  field_simp
  linarith

theorem abs_mono_le (i j : ℕ) (τ : ℝ) : |fs A τ ^ i * fc A τ ^ j| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_fs hA τ)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_fc hA τ))

theorem continuous_fc : Continuous (fc A) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fc hA t).continuousAt

theorem continuous_fs : Continuous (fs A) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fs hA t).continuousAt

theorem gr_fc : Gr 15 (1 / A) (fc A) := by
  have hc := continuous_fc hA
  have hs := continuous_fs hA
  have b := abs_mono_le hA
  refine gr_of_derivs (hasDerivAt_fc hA)
    (f2 := fun t => (2 * (fs A t ^ 2 * fc A t ^ 3) - fs A t ^ 0 * fc A t ^ 5) / A ^ 2)
    (f3 := fun t => (9 * (fs A t ^ 1 * fc A t ^ 6) - 6 * (fs A t ^ 3 * fc A t ^ 4)) / A ^ 3)
    (fun t => ?_) (fun t => ?_) (by fun_prop) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · refine (((hasDerivAt_fs hA t).mul ((hasDerivAt_fc hA t).pow 2)).div_const A).neg.congr_deriv ?_
    field_simp
    simp
    ring
  · refine ((((((hasDerivAt_fs hA t).pow 2).mul ((hasDerivAt_fc hA t).pow 3)).const_mul 2).sub
      (((hasDerivAt_fs hA t).pow 0).mul ((hasDerivAt_fc hA t).pow 5))).div_const (A ^ 2)).congr_deriv ?_
    field_simp
    simp
    ring
  · linarith [abs_fc hA t]
  · have h := b 1 2 t
    rw [abs_neg, abs_div, abs_of_pos hA, mul_one_div]
    gcongr
    rw [pow_one] at h; linarith
  · have h1 := abs_le.1 (b 2 3 t)
    have h2 := abs_le.1 (b 0 5 t)
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 2), one_div_pow, mul_one_div]
    gcongr
    rw [abs_le]; constructor <;> linarith
  · have h1 := abs_le.1 (b 1 6 t)
    have h2 := abs_le.1 (b 3 4 t)
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 3), one_div_pow, mul_one_div]
    gcongr
    rw [abs_le]; constructor <;> linarith

theorem gr_fs : Gr 15 (1 / A) (fs A) := by
  have hc := continuous_fc hA
  have hs := continuous_fs hA
  have b := abs_mono_le hA
  refine gr_of_derivs (hasDerivAt_fs hA)
    (f2 := fun t => (-3 * (fs A t ^ 1 * fc A t ^ 4)) / A ^ 2)
    (f3 := fun t => (12 * (fs A t ^ 2 * fc A t ^ 5) - 3 * (fs A t ^ 0 * fc A t ^ 7)) / A ^ 3)
    (fun t => ?_) (fun t => ?_) (by fun_prop) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · refine (((hasDerivAt_fc hA t).pow 3).div_const A).congr_deriv ?_
    field_simp
    simp
    try ring
  · refine (((((hasDerivAt_fs hA t).pow 1).mul ((hasDerivAt_fc hA t).pow 4)).const_mul
      (-3)).div_const (A ^ 2)).congr_deriv ?_
    field_simp
    simp
    ring
  · linarith [abs_fs hA t]
  · have h := b 0 3 t
    rw [abs_div, abs_of_pos hA, mul_one_div]
    gcongr
    rw [pow_zero, one_mul] at h; linarith
  · have h1 := abs_le.1 (b 1 4 t)
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 2), one_div_pow, mul_one_div]
    gcongr
    rw [abs_le]; constructor <;> linarith
  · have h1 := abs_le.1 (b 2 5 t)
    have h2 := abs_le.1 (b 0 7 t)
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 3), one_div_pow, mul_one_div]
    gcongr
    rw [abs_le]; constructor <;> linarith
end

/-- A quartic form. -/
def qf (k : Fin 5 → ℝ) (u v : ℝ) : ℝ :=
  k 0 * u ^ 4 + k 1 * (u ^ 3 * v) + k 2 * (u ^ 2 * v ^ 2) + k 3 * (u * v ^ 3) + k 4 * v ^ 4

theorem Gr.pow_succ {C X : ℝ} {f : ℝ → ℝ} (hf : Gr C X f) (hX : 0 ≤ X) (hC : 0 ≤ C) (n : ℕ) :
    ∃ C', 0 ≤ C' ∧ C' = (8 * C) ^ n * C ∧ Gr C' X fun t => f t ^ (n + 1) := by
  induction n with
  | zero => exact ⟨_, by positivity, rfl, by simpa using hf⟩
  | succ n ih =>
    obtain ⟨C', h0, h1, h2⟩ := ih
    refine ⟨_, by positivity, rfl, ?_⟩
    have h := hf.mul h2 hX hC h0
    rw [show (8 * C) ^ (n + 1) * C = 8 * C * C' by rw [h1]; ring]
    simpa only [_root_.pow_succ' (f _) (n + 1)] using h

/-- Uniform graded bound for quartic forms in `c, s`. -/
theorem gr_quartic : ∃ N : ℝ, 0 ≤ N ∧ ∀ (A X M : ℝ) (k : Fin 5 → ℝ), 0 < A → 1 / A ≤ X → 0 ≤ M →
    (∀ i, |k i| ≤ M) → Gr (N * M) X fun τ => qf k (fc A τ) (fs A τ) := by
  refine ⟨5 * (8 * (120 ^ 3 * 15) * (120 ^ 3 * 15)), by positivity, fun A X M k hA hX hM hk => ?_⟩
  have hA' : 0 ≤ 1 / A := by positivity
  have hX0 : 0 ≤ X := hA'.trans hX
  have gc := (gr_fc hA).mono hA' (by norm_num) le_rfl hX
  have gs := (gr_fs hA).mono hA' (by norm_num) le_rfl hX
  have pw : ∀ {f : ℝ → ℝ}, Gr 15 X f → ∀ n : ℕ, n ≤ 4 → Gr (120 ^ 3 * 15) X fun t => f t ^ n := by
    intro f hf n hn
    rcases n with _ | n
    · simpa using gr_const (C := 120 ^ 3 * 15) hX0 (c := 1) (by norm_num)
    · obtain ⟨C', h0, h1, h2⟩ := hf.pow_succ hX0 (by norm_num) n
      refine h2.mono hX0 (by norm_num) ?_ le_rfl
      rw [h1]
      have : (8 * 15 : ℝ) ^ n ≤ (8 * 15) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢
      linarith
  have tm : ∀ (i : Fin 5) (a b : ℕ), a ≤ 4 → b ≤ 4 →
      Gr (M * (8 * (120 ^ 3 * 15) * (120 ^ 3 * 15))) X fun t => k i * (fc A t ^ a * fs A t ^ b) := by
    intro i a b ha hb
    refine (((pw gc a ha).mul (pw gs b hb) hX0 (by norm_num) (by norm_num)).const_mul (k i)).mono
      hX0 (by positivity) (mul_le_mul_of_nonneg_right (hk i) (by norm_num)) le_rfl
  have h := ((((tm 0 4 0 (by norm_num) (by norm_num)).add (tm 1 3 1 (by norm_num) (by norm_num))).add
    (tm 2 2 2 (by norm_num) (by norm_num))).add (tm 3 1 3 (by norm_num) (by norm_num))).add
    (tm 4 0 4 (by norm_num) (by norm_num))
  have e : (fun τ => qf k (fc A τ) (fs A τ)) = fun t => k 0 * (fc A t ^ 4 * fs A t ^ 0) +
      k 1 * (fc A t ^ 3 * fs A t ^ 1) + k 2 * (fc A t ^ 2 * fs A t ^ 2) +
      k 3 * (fc A t ^ 1 * fs A t ^ 3) + k 4 * (fc A t ^ 0 * fs A t ^ 4) := by
    funext t; unfold qf; ring
  rw [e]
  exact h.mono hX0 (by positivity) (le_of_eq (by ring)) le_rfl

/-- Composition with a cutoff when the inner bound has a constant. -/
theorem Gr.comp {J f : ℝ → ℝ} {B C X : ℝ} (hJ : ContDiff ℝ 3 J)
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x, |iteratedDeriv k J x| ≤ B) (hf : Gr C X f) (hC : 0 ≤ C)
    (hX : 0 ≤ X) : Gr (6 * B) ((C + 1) * X) fun t => J (f t) := by
  refine gr_comp hJ hB hf.smooth (fun k h1 hk t => (hf.bound k hk t).trans ?_) (by positivity)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc C ≤ (C + 1) ^ 1 := by linarith [pow_one (C + 1)]
    _ ≤ (C + 1) ^ k := pow_le_pow_right₀ (by linarith) h1

theorem contDiff_cut : ContDiff ℝ 3 cut := Real.smoothTransition.contDiff

/-- `J` has bounded derivatives up to order three. -/
theorem cut_derivs : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, k ≤ 3 → ∀ x, |iteratedDeriv k cut x| ≤ B := by
  have h1 : ∀ k : ℕ, k ≤ 3 → ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv k cut x| ≤ B := by
    intro k hk
    have hc : Continuous (iteratedDeriv k cut) :=
      contDiff_cut.continuous_iteratedDeriv k (by exact_mod_cast hk)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    have hcst : ∀ (c x : ℝ), |c| ≤ 1 → cut =ᶠ[𝓝 x] (fun _ => c) → |iteratedDeriv k cut x| ≤ 1 := by
      intro c x h1 h2
      rw [h2.iteratedDeriv_eq k, iteratedDeriv_const]
      split_ifs
      · exact h1
      · simp
    refine ⟨max B 1, le_max_of_le_right zero_le_one, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
    · exact (hB x hx).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · refine hcst 0 x (by simp) ?_
        filter_upwards [gt_mem_nhds hx] with y hy
        exact cut_of_nonpos (by linarith)
      · refine hcst 1 x (by simp) ?_
        filter_upwards [lt_mem_nhds hx] with y hy
        exact cut_of_one_le (by linarith)
  obtain ⟨B0, p0, b0⟩ := h1 0 (by norm_num)
  obtain ⟨B1, p1, b1⟩ := h1 1 (by norm_num)
  obtain ⟨B2, p2, b2⟩ := h1 2 (by norm_num)
  obtain ⟨B3, p3, b3⟩ := h1 3 le_rfl
  refine ⟨B0 + B1 + B2 + B3, by positivity, fun k hk x => ?_⟩
  interval_cases k
  · linarith [b0 x]
  · linarith [b1 x]
  · linarith [b2 x]
  · linarith [b3 x]

theorem one_sub_cut (x : ℝ) : 1 - cut x = cut (1 - x) := by
  unfold cut Real.smoothTransition
  have h := Real.smoothTransition.pos_denom x
  rw [show (1 : ℝ) - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x))]
  field_simp
  ring

end
end Sharp
