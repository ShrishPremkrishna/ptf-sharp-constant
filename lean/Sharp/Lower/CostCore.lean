import Sharp.Lower.RootGap
import Sharp.Lower.Moments
import Sharp.Dominance

/-! §3.3 for one restriction. A polynomial close to `h(μ + W)` with a small linear form `W`
has small cost if `μ` is far from the roots of `h`. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section

/-- The cost is controlled by the relative squared distance to any constant. -/
theorem cost_const {d m : ℕ} (hd : 1 ≤ d) {q : Cube m → ℝ} (hq : HasDegree d q) (H : ℝ) :
    H ^ 2 * AS (signFn q) ≤ 2 * (largeConstant d + coarseConstant d) *
      (𝔼 x, (q x - H) ^ 2) * √m := by
  have hA := as_nonneg (signFn q)
  have h1 := mean_sq_as hd hq
  have h2 := hq.as_le hd
  have hC := largeConstant_nonneg hd
  have hm : (𝔼 x, (q x - H) ^ 2) = variance q + (mean q - H) ^ 2 := by
    have e : ∀ x, (q x - H) ^ 2 = q x ^ 2 - 2 * H * q x + H ^ 2 := fun x => by ring
    simp_rw [e, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
    rw [variance_eq]; unfold mean; ring
  have hv := variance_nonneg q
  set R := 𝔼 x, (q x - H) ^ 2
  have hr1 : variance q ≤ R := by linarith [sq_nonneg (mean q - H)]
  have hr2 : (mean q - H) ^ 2 ≤ R := by linarith
  have h3 : H ^ 2 ≤ 2 * mean q ^ 2 + 2 * (mean q - H) ^ 2 := by nlinarith [sq_nonneg (2 * mean q - H)]
  have h4 := mul_le_mul_of_nonneg_right h3 hA
  have h5 : largeConstant d * variance q * √m ≤ largeConstant d * R * √m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hC) (Real.sqrt_nonneg _)
  have h6 : (mean q - H) ^ 2 * AS (signFn q) ≤ R * (coarseConstant d * √m) :=
    mul_le_mul hr2 h2 hA (hv.trans hr1)
  linarith

theorem evenMoment_nonneg (l : ℕ) : 0 ≤ evenMoment l := by unfold evenMoment; positivity

/-- Even moments of a linear form of norm at most `w`. -/
theorem clin_moment {m : ℕ} (c : Fin m → ℝ) {w : ℝ} (hw : 0 < w) (hc : ∑ i, c i ^ 2 ≤ w ^ 2)
    (l : ℕ) : 𝔼 x, clin c x ^ (2 * l) ≤ evenMoment l * w ^ (2 * l) := by
  have h1 := (cube_moments l m (fun i => c i / w) (by
    simp_rw [div_pow]; rw [← sum_div, div_le_one (by positivity)]; exact hc)).1
  have e : ∀ x, clin (fun i => c i / w) x ^ (2 * l) = clin c x ^ (2 * l) / w ^ (2 * l) := fun x => by
    rw [← div_pow]; congr 1
    simp only [clin, lin, sum_div]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e] at h1
  rw [← expect_div, div_le_iff₀ (by positivity)] at h1
  exact h1

/-- The estimate for one restriction, with explicit dependence on `w`, `Δ` and the error. -/
theorem cost_core (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (q : Cube m → ℝ) (c : Fin m → ℝ) (μ w Δ : ℝ), HasDegree d q →
      0 < w → 0 < Δ → Δ ≤ 1 → Far h Δ μ → ∑ i, c i ^ 2 ≤ w ^ 2 →
      AS (signFn q) ≤ C * ((w / Δ) ^ 2 +
        (𝔼 x, (q x - h.eval (μ + clin c x)) ^ 2) / w ^ (2 * d)) * √m := by
  have hA := zero_le_one.trans (coarseConstant_ge_one hd)
  have hB := largeConstant_nonneg hd
  have hlead : 0 < |h.leadingCoeff| := abs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 hh)
  set A := coarseConstant d
  set B := 2 * (largeConstant d + A)
  have hBn : 0 ≤ B := by positivity
  set E1 := 2 * 4 ^ d * (evenMoment 1 + evenMoment d)
  have hE1 : 0 ≤ E1 := by have := evenMoment_nonneg 1; have := evenMoment_nonneg d; positivity
  set E2 := 2 / h.leadingCoeff ^ 2
  have hE2 : 0 ≤ E2 := by positivity
  have hC : 0 < A + B * E1 + B * E2 + 1 := by positivity
  refine ⟨A + B * E1 + B * E2 + 1, hC, fun m q c μ w Δ hq hw hΔ hΔ1 hf hc => ?_⟩
  set Z := 𝔼 x, (q x - h.eval (μ + clin c x)) ^ 2
  have hZ : 0 ≤ Z := expect_nonneg fun _ _ => sq_nonneg _
  have hs := Real.sqrt_nonneg (m : ℝ)
  have hZw : 0 ≤ Z / w ^ (2 * d) := by positivity
  have hq2 : 0 ≤ (w / Δ) ^ 2 := by positivity
  rcases le_total Δ w with hcase | hcase
  · -- the trivial range
    have h1 : 1 ≤ (w / Δ) ^ 2 := one_le_pow₀ ((one_le_div hΔ).2 hcase)
    refine (hq.as_le hd).trans (mul_le_mul_of_nonneg_right ?_ hs)
    have h2 : A * 1 ≤ (A + B * E1 + B * E2 + 1) * ((w / Δ) ^ 2 + Z / w ^ (2 * d)) :=
      mul_le_mul (by have : 0 ≤ B * E1 := by positivity
                     have : 0 ≤ B * E2 := by positivity
                     linarith) (by linarith) (by norm_num) hC.le
    linarith
  set H := h.eval μ
  have hHl := eval_lower hdeg hΔ hΔ1 hf
  have hH2 : h.leadingCoeff ^ 2 * Δ ^ (2 * d) ≤ H ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hHl 2
    rwa [mul_pow, sq_abs, sq_abs, ← pow_mul, mul_comm d 2] at this
  have hHp : 0 < H ^ 2 := lt_of_lt_of_le (by
    have := Polynomial.leadingCoeff_ne_zero.2 hh; positivity) hH2
  -- the linear form
  set u := w / Δ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hΔ).2 hcase
  have hud : u ^ (2 * d) ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by omega)
  have hW : 𝔼 x, (h.eval (μ + clin c x) - H) ^ 2 ≤
      H ^ 2 * (4 ^ d * ((evenMoment 1 + evenMoment d) * u ^ 2)) := by
    have k1 := expect_le_expect (s := (univ : Finset (Cube m))) fun x _ =>
      eval_shift hdeg hΔ hf (clin c x)
    refine k1.trans ?_
    rw [← mul_expect, ← mul_expect, expect_add_distrib]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hHp.le
    have k2 : ∀ l : ℕ, 𝔼 x, (|clin c x| / Δ) ^ (2 * l) ≤ evenMoment l * u ^ (2 * l) := fun l => by
      have e : ∀ x, (|clin c x| / Δ) ^ (2 * l) = clin c x ^ (2 * l) / Δ ^ (2 * l) := fun x => by
        rw [div_pow, pow_mul, sq_abs, ← pow_mul]
      simp_rw [e]
      rw [← expect_div, div_le_iff₀ (by positivity)]
      refine (clin_moment c hw hc l).trans (le_of_eq ?_)
      simp only [u]; rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hΔ.ne']
    have k3 := k2 1
    have k4 := (k2 d).trans (mul_le_mul_of_nonneg_left hud (evenMoment_nonneg d))
    simp only [mul_one] at k3
    linarith
  -- the total distance to the constant
  have hR : 𝔼 x, (q x - H) ^ 2 ≤ 2 * Z + 2 * 𝔼 x, (h.eval (μ + clin c x) - H) ^ 2 := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    nlinarith [sq_nonneg ((q x - h.eval (μ + clin c x)) - (h.eval (μ + clin c x) - H))]
  have hZ2 : 2 * Z ≤ H ^ 2 * (E2 * (Z / w ^ (2 * d))) := by
    have k1 : h.leadingCoeff ^ 2 * w ^ (2 * d) ≤ H ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hcase _) (sq_nonneg _)).trans hH2
    have k2 := mul_le_mul_of_nonneg_right k1 (mul_nonneg hE2 hZw)
    refine le_trans (le_of_eq ?_) k2
    have := Polynomial.leadingCoeff_ne_zero.2 hh
    simp only [E2]; field_simp
  have hfin : H ^ 2 * AS (signFn q) ≤
      H ^ 2 * ((B * E1 * u ^ 2 + B * E2 * (Z / w ^ (2 * d))) * √m) := by
    refine (cost_const hd hq H).trans ?_
    have k1 : 𝔼 x, (q x - H) ^ 2 ≤ H ^ 2 * (E1 * u ^ 2 + E2 * (Z / w ^ (2 * d))) := by
      refine hR.trans ?_
      have e : H ^ 2 * (E1 * u ^ 2) =
          2 * (H ^ 2 * (4 ^ d * ((evenMoment 1 + evenMoment d) * u ^ 2))) := by
        simp only [E1]; ring
      rw [mul_add, e]; linarith
    have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hBn) hs
    refine k2.trans (le_of_eq (by ring))
  refine (le_of_mul_le_mul_left hfin hHp).trans (mul_le_mul_of_nonneg_right ?_ hs)
  have a1 : 0 ≤ A * u ^ 2 := by positivity
  have a2 : 0 ≤ A * (Z / w ^ (2 * d)) := by positivity
  have a3 : 0 ≤ B * E1 * (Z / w ^ (2 * d)) := by positivity
  have a4 : 0 ≤ B * E2 * u ^ 2 := by positivity
  linarith

end
end Sharp
