import Sharp.Lower.Lindeberg
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth steps. The logistic function has bounded derivatives of all orders,
since each is a polynomial in the function itself. -/
namespace Sharp
noncomputable section

theorem diff_bound {f f' : ℝ → ℝ} {K r z : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hK : ∀ x, |x - z| ≤ r → |f' x| ≤ K) (h : ℝ) (hh : |h| ≤ r) :
    |f (z + h) - f z| ≤ K * |h| := by
  have hc := (convex_closedBall z r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := K) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => hK x (by simpa [Real.dist_eq] using hx))
    (Metric.mem_closedBall_self ((abs_nonneg h).trans hh))
    (show z + h ∈ Metric.closedBall z r by simpa [Real.dist_eq] using hh)
  simpa using hc

theorem taylor_two {f f1 f2 : ℝ → ℝ} {K : ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
    (h1 : ∀ x, HasDerivAt f1 (f2 x) x) (hK : ∀ x, |f2 x| ≤ K) (z h : ℝ) :
    |f (z + h) - f z - f1 z * h| ≤ K * |h| ^ 2 := by
  have hd : ∀ x, HasDerivAt (fun x => f x - f1 z * x) (f1 x - f1 z) x := fun x =>
    ((h0 x).sub ((hasDerivAt_id x).const_mul (f1 z))).congr_deriv (by ring)
  have := diff_bound (z := z) (r := |h|) (K := K * |h|) hd (fun x hx => by
    have h2 := diff_bound (z := z) h1 (fun x _ => hK x) (x - z) le_rfl
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    rw [add_sub_cancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hx hK0)) h le_rfl
  calc _ = |f (z + h) - f1 z * (z + h) - (f z - f1 z * z)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

theorem taylor_three {f f1 f2 f3 : ℝ → ℝ} {K : ℝ} (h0 : ∀ x, HasDerivAt f (f1 x) x)
    (h1 : ∀ x, HasDerivAt f1 (f2 x) x) (h2 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hK : ∀ x, |f3 x| ≤ K) (z h : ℝ) :
    |f (z + h) - f z - f1 z * h - f2 z / 2 * h ^ 2| ≤ K * |h| ^ 3 := by
  have hd : ∀ x, HasDerivAt (fun x => f x - f1 z * x - f2 z / 2 * (x - z) ^ 2)
      (f1 x - f1 z - f2 z * (x - z)) x := fun x => by
    have h3 := ((h0 x).sub ((hasDerivAt_id x).const_mul (f1 z))).sub
      ((((hasDerivAt_id x).sub_const z).pow 2).const_mul (f2 z / 2))
    refine h3.congr_deriv ?_
    simp; ring
  have := diff_bound (z := z) (r := |h|) (K := K * |h| ^ 2) hd (fun x hx => by
    have h2 := taylor_two h1 h2 hK z (x - z)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    rw [add_sub_cancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) hK0)) h le_rfl
  calc _ = |f (z + h) - f1 z * (z + h) - f2 z / 2 * (z + h - z) ^ 2 -
        (f z - f1 z * z - f2 z / 2 * (z - z) ^ 2)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

def logis (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

theorem logis_pos (x : ℝ) : 0 < logis x := by unfold logis; positivity
theorem logis_lt (x : ℝ) : logis x < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])

theorem logis_deriv (x : ℝ) : HasDerivAt logis (logis x - logis x ^ 2) x := by
  have : (1 + Real.exp (-x)) ≠ 0 := by positivity
  have h0 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (Real.exp (-x) * -1) x :=
    ((hasDerivAt_id x).neg.exp).const_add 1
  refine (h0.inv this).congr_deriv ?_
  simp only [logis]
  field_simp; ring

theorem logis_low {A x : ℝ} (hA : 0 < A) (hx : x ≤ -A) : logis x ≤ A⁻¹ := by
  unfold logis
  refine inv_anti₀ hA ?_
  have := Real.add_one_le_exp (-x)
  linarith

theorem logis_high {A x : ℝ} (hA : 0 < A) (hx : A ≤ x) : 1 - logis x ≤ A⁻¹ := by
  have h : 1 - logis x = logis (-x) := by
    unfold logis
    rw [neg_neg, Real.exp_neg]
    have := Real.exp_pos x
    field_simp; ring
  rw [h]; exact logis_low hA (by linarith)

/-- A step at `r` of width `w`, and its derivatives. -/
def st (r w x : ℝ) : ℝ := logis ((x - r) / w)
def st1 (r w x : ℝ) : ℝ := (st r w x - st r w x ^ 2) / w
def st2 (r w x : ℝ) : ℝ := (st r w x - 3 * st r w x ^ 2 + 2 * st r w x ^ 3) / w ^ 2
def st3 (r w x : ℝ) : ℝ :=
  (st r w x - 7 * st r w x ^ 2 + 12 * st r w x ^ 3 - 6 * st r w x ^ 4) / w ^ 3
def st4 (r w x : ℝ) : ℝ := (st r w x - 15 * st r w x ^ 2 + 50 * st r w x ^ 3 -
  60 * st r w x ^ 4 + 24 * st r w x ^ 5) / w ^ 4

variable {r w : ℝ}

theorem st_deriv (x : ℝ) : HasDerivAt (st r w) (st1 r w x) x := by
  have h := (logis_deriv ((x - r) / w)).comp x (((hasDerivAt_id x).sub_const r).div_const w)
  exact h.congr_deriv (by unfold st1 st; ring)

theorem st1_deriv (hw : 0 < w) (x : ℝ) : HasDerivAt (st1 r w) (st2 r w x) x := by
  have h := st_deriv (r := r) (w := w) x
  refine ((h.sub (h.pow 2)).div_const w).congr_deriv ?_
  unfold st1 st2; field_simp; push_cast; ring

theorem st2_deriv (hw : 0 < w) (x : ℝ) : HasDerivAt (st2 r w) (st3 r w x) x := by
  have h := st_deriv (r := r) (w := w) x
  refine (((h.sub ((h.pow 2).const_mul 3)).add ((h.pow 3).const_mul 2)).div_const
    (w ^ 2)).congr_deriv ?_
  unfold st1 st3; field_simp; push_cast; ring

theorem st3_deriv (hw : 0 < w) (x : ℝ) : HasDerivAt (st3 r w) (st4 r w x) x := by
  have h := st_deriv (r := r) (w := w) x
  refine ((((h.sub ((h.pow 2).const_mul 7)).add ((h.pow 3).const_mul 12)).sub
    ((h.pow 4).const_mul 6)).div_const (w ^ 3)).congr_deriv ?_
  unfold st1 st4; field_simp; push_cast; ring

theorem st_mem (x : ℝ) (k : ℕ) : 0 ≤ st r w x ^ k ∧ st r w x ^ k ≤ 1 :=
  ⟨pow_nonneg (logis_pos _).le k, pow_le_one₀ (logis_pos _).le (logis_lt _).le⟩

theorem st1_bound (hw : 0 < w) (x : ℝ) : |st1 r w x| ≤ 1 / w := by
  have h1 := st_mem (r := r) (w := w) x 1; have h2 := st_mem (r := r) (w := w) x 2
  rw [pow_one] at h1
  unfold st1; rw [abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hw.le

theorem st2_bound (hw : 0 < w) (x : ℝ) : |st2 r w x| ≤ 6 / w ^ 2 := by
  have h1 := st_mem (r := r) (w := w) x 1; have h2 := st_mem (r := r) (w := w) x 2
  have h3 := st_mem (r := r) (w := w) x 3
  rw [pow_one] at h1
  unfold st2; rw [abs_div, abs_of_pos (pow_pos hw 2)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

theorem st3_bound (hw : 0 < w) (x : ℝ) : |st3 r w x| ≤ 26 / w ^ 3 := by
  have h1 := st_mem (r := r) (w := w) x 1; have h2 := st_mem (r := r) (w := w) x 2
  have h3 := st_mem (r := r) (w := w) x 3; have h4 := st_mem (r := r) (w := w) x 4
  rw [pow_one] at h1
  unfold st3; rw [abs_div, abs_of_pos (pow_pos hw 3)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

theorem st4_bound (hw : 0 < w) (x : ℝ) : |st4 r w x| ≤ 150 / w ^ 4 := by
  have h1 := st_mem (r := r) (w := w) x 1; have h2 := st_mem (r := r) (w := w) x 2
  have h3 := st_mem (r := r) (w := w) x 3; have h4 := st_mem (r := r) (w := w) x 4
  have h5 := st_mem (r := r) (w := w) x 5
  rw [pow_one] at h1
  unfold st4; rw [abs_div, abs_of_pos (pow_pos hw 4)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

theorem st_test (hw : 0 < w) : Test (st r w) (26 / w ^ 3) where
  cont := continuous_iff_continuousAt.2 fun x => (st_deriv x).continuousAt
  bdd := ⟨1, fun x => by
    have h1 := st_mem (r := r) (w := w) x 1
    rw [pow_one] at h1
    exact abs_le.2 ⟨by linarith, h1.2⟩⟩
  taylor := ⟨_, _, taylor_three st_deriv (st1_deriv hw) (st2_deriv hw) (st3_bound hw)⟩

theorem st1_test (hw : 0 < w) : Test (st1 r w) (150 / w ^ 4) where
  cont := continuous_iff_continuousAt.2 fun x => (st1_deriv hw x).continuousAt
  bdd := ⟨_, st1_bound hw⟩
  taylor := ⟨_, _, taylor_three (st1_deriv hw) (st2_deriv hw) (st3_deriv hw) (st4_bound hw)⟩

/-- At width `h²` the step is within `h` of its limits outside distance `h`. -/
theorem st_low {h x : ℝ} (hh : 0 < h) (hx : x ≤ r - h) : st r (h ^ 2) x ≤ h := by
  have := logis_low (A := h⁻¹) (x := (x - r) / h ^ 2) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    have : -h⁻¹ * h ^ 2 = -h := by field_simp
    linarith)
  rwa [inv_inv] at this

theorem st_high {h x : ℝ} (hh : 0 < h) (hx : r + h ≤ x) : 1 - st r (h ^ 2) x ≤ h := by
  have := logis_high (A := h⁻¹) (x := (x - r) / h ^ 2) (by positivity) (by
    rw [le_div_iff₀ (by positivity)]
    have : h⁻¹ * h ^ 2 = h := by field_simp
    linarith)
  rwa [inv_inv] at this

#print axioms st1_test
end
end Sharp
