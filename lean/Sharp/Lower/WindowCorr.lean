import Sharp.Lower.WindowMask
import Sharp.Lower.Correlation
import Sharp.Multiplicity.Window

/-! §3.5, second part, uniformly in the dimension. The correlation of a sign field with the retained
coordinates in a window around `r` is at most the full correlation of `sgn(λ-r)`. -/
namespace Sharp
open Finset Multiplicity
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem sgn_mono {s t : ℝ} (h : s ≤ t) : sgn s ≤ sgn t := by
  unfold sgn; split_ifs <;> linarith

theorem sgn_sq (t : ℝ) : sgn t * sgn t = 1 := by unfold sgn; split_ifs <;> norm_num

/-- The sum of the retained signs is positively correlated with a threshold, given the others. -/
theorem retained_nonneg (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (r : ℝ) (T : Finset (Fin n))
    (z : Cube n) {i : Fin n} (hi : i ∈ T) :
    0 ≤ 𝔼 y, sgn (clin b (splice T z y) - r) * coord (splice T z y) i := by
  have h := expect_flip i (fun y => sgn (clin b (splice T z y) - r) * coord (splice T z y) i)
  have h2 : 0 ≤ (𝔼 y, sgn (clin b (splice T z y) - r) * coord (splice T z y) i) +
      𝔼 y, sgn (clin b (splice T z (flip i y)) - r) * coord (splice T z (flip i y)) i := by
    rw [← expect_add_distrib]
    refine expect_nonneg fun y _ => ?_
    rw [splice_flip_of_mem hi, coord_flip_linear, clin_flip]
    set x := splice T z y
    rcases coord_sign x i with hc | hc <;> rw [hc]
    · have := sgn_mono (s := clin b x + -(2 * b i * 1) - r) (t := clin b x - r)
        (by linarith [hb i])
      linarith
    · have := sgn_mono (s := clin b x - r) (t := clin b x + -(2 * b i * -1) - r)
        (by linarith [hb i])
      linarith
  linarith

/-- A window depending on the fixed signs can only lower the correlation. -/
theorem drop_window (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (r : ℝ) (I : Set ℝ)
    (U T : Finset (Fin n)) {m : ℝ} (hm : 0 ≤ m) :
    𝔼 x, gate b I T x * (sgn (clin b x - r) * ((∑ i ∈ U ∩ T, coord x i) / m)) ≤
      𝔼 x, sgn (clin b x - r) * ((∑ i ∈ U ∩ T, coord x i) / m) := by
  rw [← expect_splice T, ← expect_splice T (fun x => sgn (clin b x - r) * _)]
  refine expect_le_expect fun z _ => ?_
  simp only [gate_fixed]
  rw [← mul_expect]
  refine mul_le_of_le_one_left ?_ (gate_mem b I T z).2
  have e : ∀ y, sgn (clin b (splice T z y) - r) *
      ((∑ i ∈ U ∩ T, coord (splice T z y) i) / m) =
      ∑ i ∈ U ∩ T, (sgn (clin b (splice T z y) - r) * coord (splice T z y) i) / m := fun y => by
    rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_div_assoc]
  simp only [e]
  rw [expect_sum_comm]
  refine sum_nonneg fun i hi => ?_
  simp only [div_eq_mul_inv]
  rw [← expect_mul]
  exact mul_nonneg (retained_nonneg b hb r T z (mem_inter.1 hi).2) (inv_nonneg.2 hm)

/-- The retained part of the linear form. -/
def kept (b : Fin n → ℝ) (T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ T then b i else 0

theorem clin_split (b : Fin n → ℝ) (T : Finset (Fin n)) (x : Cube n) :
    clin b x = fixedSum b T x + clin (kept b T) x := by
  unfold clin lin fixedSum kept
  rw [← sum_add_sum_compl T, add_comm]
  congr 1
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

theorem kept_sq (b : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ i, kept b T i ^ 2 = ∑ i ∈ T, b i ^ 2 := by
  unfold kept
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_ite_mem, univ_inter]

theorem two_abs_le {c : ℝ} (hc : 0 < c) (s : ℝ) : 2 * |s| ≤ c + s ^ 2 / c := by
  rw [← sub_nonneg, show c + s ^ 2 / c - 2 * |s| = (c - |s|) ^ 2 / c by
    rw [← sq_abs s]; field_simp; ring]
  positivity

/-- Replacing a sign field by `sgn(λ-r)` inside the window. -/
theorem window_pointwise (b : Fin n → ℝ) {ρ c c₂ : ℝ} (r : ℝ) (hc : 0 < c) (hc₂ : 0 < c₂)
    (T : Finset (Fin n)) (x : Cube n) {g : ℝ} (hg : |g| ≤ 1) (s : ℝ) :
    gate b (Set.Icc (r - ρ) (r + ρ)) T x * (g * s) ≤
      gate b (Set.Icc (r - ρ) (r + ρ)) T x * (sgn (clin b x - r) * s) +
      ((c * (if ρ ≤ |clin (kept b T) x| then 1 else 0) + s ^ 2 / c) +
       (c₂ * (if |clin b x - r| < 2 * ρ ∧ g ≠ sgn (clin b x - r) then 1 else 0) + s ^ 2 / c₂)) := by
  have p1 : 0 ≤ s ^ 2 / c := by positivity
  have p2 : 0 ≤ s ^ 2 / c₂ := by positivity
  have p3 : 0 ≤ c * (if ρ ≤ |clin (kept b T) x| then (1:ℝ) else 0) := by
    split_ifs <;> simp [hc.le]
  have p4 : 0 ≤ c₂ * (if |clin b x - r| < 2 * ρ ∧ g ≠ sgn (clin b x - r) then (1:ℝ) else 0) := by
    split_ifs <;> simp [hc₂.le]
  by_cases hI : fixedSum b T x ∈ Set.Icc (r - ρ) (r + ρ)
  swap
  · have : gate b (Set.Icc (r - ρ) (r + ρ)) T x = 0 := Set.indicator_of_notMem hI _
    rw [this]; linarith
  have h1 : gate b (Set.Icc (r - ρ) (r + ρ)) T x = 1 := Set.indicator_of_mem hI _
  rw [h1, one_mul, one_mul]
  by_cases he : g = sgn (clin b x - r)
  · rw [← he] at p4 ⊢; linarith
  have hd : g * s ≤ sgn (clin b x - r) * s + 2 * |s| := by
    have h2 : |(g - sgn (clin b x - r)) * s| ≤ 2 * |s| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
      exact (abs_sub _ _).trans (by linarith [sgn_abs (clin b x - r)])
    have := le_abs_self ((g - sgn (clin b x - r)) * s)
    linarith
  by_cases hf : ρ ≤ |clin (kept b T) x|
  · rw [if_pos hf] at p3 ⊢
    linarith [two_abs_le hc s]
  · have hlt : |clin b x - r| < 2 * ρ := by
      rw [clin_split b T x]
      have h3 : |fixedSum b T x - r| ≤ ρ := abs_le.2 ⟨by linarith [hI.1], by linarith [hI.2]⟩
      have h4 := abs_add_le (fixedSum b T x - r) (clin (kept b T) x)
      rw [show fixedSum b T x + clin (kept b T) x - r =
        fixedSum b T x - r + clin (kept b T) x by ring]
      linarith [not_le.1 hf]
    rw [if_pos (show |clin b x - r| < 2 * ρ ∧ g ≠ sgn (clin b x - r) from ⟨hlt, he⟩)] at p4 ⊢
    linarith [two_abs_le hc₂ s]

/-- Average chance that the retained part is large. -/
theorem far_average {κ ρ τ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hρ : 0 < ρ) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i ^ 2 = 1) (hτ : ∀ i, b i ≤ τ) :
    ∑ T, mask κ T / κ * 𝔼 x, (if ρ ≤ |clin (kept b T) x| then (1:ℝ) else 0) ≤
      3 * (τ ^ 2 + κ) / ρ ^ 4 := by
  have hT : ∀ T : Finset (Fin n), 𝔼 x, (if ρ ≤ |clin (kept b T) x| then (1:ℝ) else 0) ≤
      3 / ρ ^ 4 * (∑ i ∈ T, b i ^ 2) ^ 2 := fun T => by
    have h2 := clin_moment_four (kept b T)
    rw [kept_sq] at h2
    have h3 : 𝔼 x, (if ρ ≤ |clin (kept b T) x| then (1:ℝ) else 0) ≤
        𝔼 x, clin (kept b T) x ^ 4 / ρ ^ 4 := expect_le_expect fun x _ => by
      split_ifs with h
      · rw [one_le_div (by positivity), ← Even.pow_abs (by decide : Even 4) (clin _ x)]
        exact pow_le_pow_left₀ hρ.le h 4
      · positivity
    refine h3.trans ?_
    simp only [div_eq_mul_inv]
    rw [← expect_mul]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (ρ ^ 4)⁻¹)
    linarith
  have h4 := mask_square hκ.le (fun i => b i ^ 2) fun i => sq_nonneg _
  rw [h1] at h4
  have h5 : ∑ i, (b i ^ 2) ^ 2 ≤ τ ^ 2 := by
    calc ∑ i, (b i ^ 2) ^ 2 ≤ ∑ i, τ ^ 2 * b i ^ 2 := sum_le_sum fun i _ => by
          rw [pow_two (b i ^ 2)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb i) (hτ i) 2) (sq_nonneg _)
      _ = τ ^ 2 := by rw [← mul_sum, h1, mul_one]
  calc _ ≤ ∑ T, mask κ T / κ * (3 / ρ ^ 4 * (∑ i ∈ T, b i ^ 2) ^ 2) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hT T)
          (div_nonneg (mask_nonneg hκ.le hκ1 T) hκ.le)
    _ = 3 / ρ ^ 4 / κ * ∑ T, mask κ T * (∑ i ∈ T, b i ^ 2) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
    _ ≤ 3 / ρ ^ 4 / κ * (κ * τ ^ 2 + κ ^ 2 * 1 ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left h5 hκ.le
        linarith
    _ = 3 * (τ ^ 2 + κ) / ρ ^ 4 := by field_simp

/-- Average second moment of the normalized retained sum over `U`. -/
theorem retained_average {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (U : Finset (Fin n)) :
    ∑ T, mask κ T / κ * 𝔼 x, ((∑ i ∈ U ∩ T, coord x i) / Real.sqrt n) ^ 2 ≤ 1 := by
  set c : Fin n → ℝ := fun i => if i ∈ U then 1 / Real.sqrt n else 0 with hc
  have hT : ∀ T : Finset (Fin n), 𝔼 x, ((∑ i ∈ U ∩ T, coord x i) / Real.sqrt n) ^ 2 ≤
      ∑ i ∈ T, c i ^ 2 := fun T => by
    have h := clin_moment_two (kept c T)
    rw [kept_sq] at h
    refine le_trans (le_of_eq ?_) h
    refine expect_congr rfl fun x _ => ?_
    congr 1
    unfold clin lin kept
    simp only [ite_mul, zero_mul, hc]
    rw [sum_ite_mem, univ_inter, sum_ite_mem, inter_comm T U, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, c i ^ 2 ≤ 1 := by
    have : ∑ i, c i ^ 2 ≤ ∑ _i : Fin n, (1 / (n : ℝ)) := sum_le_sum fun i _ => by
      rw [hc]; dsimp only
      split_ifs
      · rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      · rw [zero_pow two_ne_zero]; positivity
    refine this.trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_self_le_one _
  calc _ ≤ ∑ T, mask κ T / κ * ∑ i ∈ T, c i ^ 2 :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hT T)
          (div_nonneg (mask_nonneg hκ.le hκ1 T) hκ.le)
    _ = 1 / κ * ∑ T, mask κ T * ∑ i ∈ T, c i ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
    _ = ∑ i, c i ^ 2 := by rw [mask_linear]; field_simp
    _ ≤ 1 := hsum

/-- §3.5, second part, with explicit uniformity. -/
theorem corr_core {ρ κ ε : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → ∑ i, b i ^ 2 = 1 →
      (∀ i, b i ≤ τ) → ∀ (r : ℝ) (U : Finset (Fin n)) (g : Cube n → ℝ), (∀ x, |g x| ≤ 1) →
      𝔼 x, (if |clin b x - r| < 2 * ρ ∧ g x ≠ sgn (clin b x - r) then (1:ℝ) else 0) ≤ τ →
      ∑ T, mask κ T / κ * 𝔼 x, gate b (Set.Icc (r - ρ) (r + ρ)) T x *
          (g x * ((∑ i ∈ U ∩ T, coord x i) / Real.sqrt n)) ≤
        2 * phi r * ((∑ i ∈ U, b i) / Real.sqrt n) + (4 * Real.sqrt κ / ρ ^ 2 + ε) := by
  obtain ⟨τ₁, hτ₁, hcor⟩ := correlation_general (ε / 4) (by positivity)
  have hs := Real.sqrt_pos.2 hκ
  have hs2 := Real.sq_sqrt hκ.le
  set c := ρ ^ 2 / Real.sqrt κ with hc
  have hc0 : 0 < c := by positivity
  set c₂ := 4 / ε with hc₂
  have hc20 : 0 < c₂ := by positivity
  refine ⟨min τ₁ (min 1 (min (ε * κ / (4 * c₂)) (ε * ρ ^ 4 / (12 * c)))), by positivity,
    fun n b hb h1 hτ r U g hg hbad => ?_⟩
  set τ := min τ₁ (min 1 (min (ε * κ / (4 * c₂)) (ε * ρ ^ 4 / (12 * c)))) with hτdef
  have hτ0 : 0 < τ := by positivity
  have t1 : τ ≤ τ₁ := min_le_left _ _
  have t2 : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : τ ≤ ε * κ / (4 * c₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : τ ≤ ε * ρ ^ 4 / (12 * c) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let I := Set.Icc (r - ρ) (r + ρ)
  let s : Finset (Fin n) → Cube n → ℝ := fun T x => (∑ i ∈ U ∩ T, coord x i) / Real.sqrt n
  let far : Finset (Fin n) → Cube n → ℝ := fun T x =>
    if ρ ≤ |clin (kept b T) x| then 1 else 0
  let bad : Cube n → ℝ := fun x =>
    if |clin b x - r| < 2 * ρ ∧ g x ≠ sgn (clin b x - r) then 1 else 0
  have hw : ∀ T : Finset (Fin n), 0 ≤ mask κ T / κ := fun T =>
    div_nonneg (mask_nonneg hκ.le hκ1 T) hκ.le
  have hstep : ∀ T, 𝔼 x, gate b I T x * (g x * s T x) ≤
      𝔼 x, sgn (clin b x - r) * s T x + c * 𝔼 x, far T x + (1 / c + 1 / c₂) * 𝔼 x, s T x ^ 2 +
        c₂ * 𝔼 x, bad x := fun T => by
    refine (expect_le_expect fun x _ =>
      window_pointwise b r hc0 hc20 T x (hg x) (s T x)).trans ?_
    rw [expect_add_distrib]
    have d := drop_window b hb r I U T (Real.sqrt_nonneg n)
    have e2 : 𝔼 x, ((c * far T x + s T x ^ 2 / c) + (c₂ * bad x + s T x ^ 2 / c₂)) =
        c * 𝔼 x, far T x + (1 / c + 1 / c₂) * 𝔼 x, s T x ^ 2 + c₂ * 𝔼 x, bad x := by
      rw [mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
      exact expect_congr rfl fun x _ => by ring
    have := add_le_add d e2.le
    linarith
  have hsum := sum_le_sum fun T (_ : T ∈ (univ : Finset (Finset (Fin n)))) =>
    mul_le_mul_of_nonneg_left (hstep T) (hw T)
  refine hsum.trans ?_
  have hsplit : ∑ T, mask κ T / κ * (𝔼 x, sgn (clin b x - r) * s T x + c * 𝔼 x, far T x +
      (1 / c + 1 / c₂) * 𝔼 x, s T x ^ 2 + c₂ * 𝔼 x, bad x) =
      ∑ T, mask κ T / κ * 𝔼 x, sgn (clin b x - r) * s T x +
      c * ∑ T, mask κ T / κ * 𝔼 x, far T x +
      (1 / c + 1 / c₂) * ∑ T, mask κ T / κ * 𝔼 x, s T x ^ 2 +
      (∑ T : Finset (Fin n), mask κ T / κ) * (c₂ * 𝔼 x, bad x) := by
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hsplit]
  have q1 := far_average hκ hκ1 hρ b hb h1 hτ
  have q2 := retained_average (n := n) hκ hκ1 U
  have q3 : ∑ T : Finset (Fin n), mask κ T / κ = 1 / κ := by rw [← sum_div, mask_total]
  have q4 : ∑ T, mask κ T / κ * 𝔼 x, sgn (clin b x - r) * s T x ≤
      2 * phi r * ((∑ i ∈ U, b i) / Real.sqrt n) + ε / 4 := by
    set u : Fin n → ℝ := fun i => if i ∈ U then 1 / Real.sqrt n else 0 with hu
    have hs1 : ∀ T x, s T x = ∑ i ∈ T, u i * coord x i := fun T x => by
      show (∑ i ∈ U ∩ T, coord x i) / Real.sqrt n = _
      simp only [hu, ite_mul, zero_mul]
      rw [sum_ite_mem, inter_comm T U, sum_div]
      exact sum_congr rfl fun i _ => by ring
    have e1 : ∑ T, mask κ T / κ * 𝔼 x, sgn (clin b x - r) * s T x =
        𝔼 x, sgn (clin b x - r) * clin u x := by
      simp only [mul_expect]
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ => ?_
      have h6 := mask_linear κ (fun i => u i * coord x i)
      calc ∑ T, mask κ T / κ * (sgn (clin b x - r) * s T x) =
          sgn (clin b x - r) / κ * ∑ T, mask κ T * ∑ i ∈ T, u i * coord x i := by
            rw [mul_sum]; exact sum_congr rfl fun T _ => by rw [hs1]; ring
        _ = _ := by rw [h6]; unfold clin lin; field_simp
    have hu1 : ∑ i, u i ^ 2 ≤ 1 := by
      have : ∑ i, u i ^ 2 ≤ ∑ _i : Fin n, (1 / (n : ℝ)) := sum_le_sum fun i _ => by
        rw [hu]; dsimp only
        split_ifs
        · rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        · rw [zero_pow two_ne_zero]; positivity
      refine this.trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      exact div_self_le_one _
    have h7 := (abs_le.1 (hcor n b u h1 hu1
      (fun i => by rw [abs_of_nonneg (hb i)]; exact (hτ i).trans t1) r)).2
    have e2 : ∑ i, b i * u i = (∑ i ∈ U, b i) / Real.sqrt n := by
      simp only [hu, mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [e1]; rw [e2] at h7; linarith
  have r1 : c * (3 * (τ ^ 2 + κ) / ρ ^ 4) ≤ ε / 4 + 3 * Real.sqrt κ / ρ ^ 2 := by
    have u1 : τ ^ 2 ≤ τ := by nlinarith
    have u2 : 12 * c * τ ≤ ε * ρ ^ 4 := by
      rw [le_div_iff₀ (by positivity)] at t4; linarith
    have u3 : c * (3 * τ / ρ ^ 4) ≤ ε / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    have u4 : c * (3 * κ / ρ ^ 4) = 3 * Real.sqrt κ / ρ ^ 2 := by
      rw [hc]; nth_rewrite 2 [← hs2]; field_simp
    have u5 : c * (3 * (τ ^ 2 + κ) / ρ ^ 4) ≤ c * (3 * (τ + κ) / ρ ^ 4) := by gcongr
    have u6 : c * (3 * (τ + κ) / ρ ^ 4) = c * (3 * τ / ρ ^ 4) + c * (3 * κ / ρ ^ 4) := by ring
    linarith
  have r2 : 1 / c = Real.sqrt κ / ρ ^ 2 := by rw [hc]; field_simp
  have r3 : 1 / c₂ = ε / 4 := by rw [hc₂]; field_simp
  have r4 : 1 / κ * (c₂ * 𝔼 x, bad x) ≤ ε / 4 := by
    have u1 : c₂ * 𝔼 x, bad x ≤ c₂ * τ := mul_le_mul_of_nonneg_left hbad hc20.le
    have u2 : τ * (4 * c₂) ≤ ε * κ := by rwa [le_div_iff₀ (by positivity)] at t3
    rw [one_div, inv_mul_le_iff₀ hκ]; linarith
  have r5 := mul_le_mul_of_nonneg_left q1 hc0.le
  have r6 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ 1 / c + 1 / c₂)
  rw [q3]
  have r7 : 4 * Real.sqrt κ / ρ ^ 2 = 3 * Real.sqrt κ / ρ ^ 2 + Real.sqrt κ / ρ ^ 2 := by ring
  rw [r7]
  linarith

end
end Sharp
