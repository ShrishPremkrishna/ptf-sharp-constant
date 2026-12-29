import Sharp.Lower.TestsFrame
import Sharp.Arc.Loss

/-! Tests in §7.3, cubic remainder of the smooth score along lines. -/
namespace Sharp
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type}

theorem cval_comb (β u v : ℝ) (E G : MvPolynomial ι ℝ) (w w' : ι → ℝ) :
    cval β (u • E + v • G) w w' = u * cval β E w w' + v * cval β G w w' := by
  unfold cval
  rw [map_add, map_smul, map_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

section moments
variable [Fintype ι]

theorem measurePreserving_end (θ : ℝ) : MeasurePreserving
    (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => ((rot θ p.2).1, p.1))
    (gauss3 ι) ((gauss ι).prod (gauss ι)) :=
  Measure.measurePreserving_swap.comp (measurePreserving_endpoint θ)

theorem cval_fourth_prod (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d)
    (h1 : gsq q ≤ 1) (β : ℝ) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2 ^ 4) ((gauss ι).prod (gauss ι)) ∧
    ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 ^ 4 ∂(gauss ι).prod (gauss ι) ≤
      9 ^ d * ((1 + 2 * β ^ 2) ^ d) ^ 2 := by
  classical
  constructor
  · have h := (memLp_cval β q 4 (by norm_num)).integrable_norm_pow (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    show ‖cval β q z.1 z.2‖ ^ (4 : ℕ) = _
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  · obtain ⟨R, hR, hRe⟩ := exists_joint β q
    have h4 := integral_joint R 4
    have h2 := integral_joint R 2
    simp only [hRe] at h4 h2
    rw [h4]
    refine (gauss_fourth_gnorm d R (hR.trans hq)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show gnorm R ^ 4 = (gnorm R ^ 2) ^ 2 by ring]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
    rw [gnorm_sq, ← h2]
    refine (cval_sq_upper d q hq β).trans ?_
    rw [gnorm_sq_gsq]
    exact mul_le_of_le_one_right (by positivity) h1

theorem cval_fourth (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d) (h1 : gsq q ≤ 1)
    (β θ : ℝ) :
    Integrable (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => cval β q (rot θ p.2).1 p.1 ^ 4)
      (gauss3 ι) ∧
    ∫ p, cval β q (rot θ p.2).1 p.1 ^ 4 ∂gauss3 ι ≤ 9 ^ d * ((1 + 2 * β ^ 2) ^ d) ^ 2 := by
  classical
  obtain ⟨hi, hb⟩ := cval_fourth_prod d q hq h1 β
  have hm := measurePreserving_end (ι := ι) θ
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  have h := integral_map (μ := gauss3 ι) hm.measurable.aemeasurable
    (f := fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2 ^ 4)
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at h
  exact h.symm.trans_le hb

omit [Fintype ι] in
theorem rot_zero_fst (p : (ι → ℝ) × (ι → ℝ)) : (rot 0 p).1 = p.1 := by
  simp [rot]

end moments

/-- One cutoff of a combination of `c` and `s`. -/
theorem gr_cut_lin {B A X b : ℝ} (hB : ∀ k : ℕ, k ≤ 3 → ∀ x, |iteratedDeriv k cut x| ≤ B)
    (_hB0 : 0 ≤ B) (hA : 0 < A) (hX : 1 / A ≤ X) (hb : 0 ≤ b) (U V S : ℝ) (hS : |U| + |V| ≤ S) :
    Gr (6 * B) ((15 * b * S + 1) * X) fun τ => cut (b * (U * fc A τ + V * fs A τ)) := by
  have hA' : 0 ≤ 1 / A := by positivity
  have hX0 : 0 ≤ X := hA'.trans hX
  have hS0 : 0 ≤ S := (add_nonneg (abs_nonneg U) (abs_nonneg V)).trans hS
  have gc := ((gr_fc hA).mono hA' (by norm_num) le_rfl hX).const_mul U
  have gs := ((gr_fs hA).mono hA' (by norm_num) le_rfl hX).const_mul V
  have h := ((gc.add gs).const_mul b).mono (C' := 15 * b * S) hX0 (by positivity)
    (by rw [abs_of_nonneg hb]; nlinarith [mul_le_mul_of_nonneg_left hS hb]) le_rfl
  exact h.comp contDiff_cut hB (by positivity) hX0

/-- The score integrand along a frame line. -/
theorem gr_psi {B A X ℓ : ℝ} (hB : ∀ k : ℕ, k ≤ 3 → ∀ x, |iteratedDeriv k cut x| ≤ B)
    (hB0 : 0 ≤ B) (hA : 0 < A) (hX : 1 / A ≤ X) (hℓ : 0 < ℓ) (U V U' V' : ℝ) :
    Gr (2 * (8 * (6 * B) * (6 * B)))
      ((15 * (1 / ℓ) * (|U| + |V| + |U'| + |V'|) + 1) * X)
      fun τ => psi ℓ (U * fc A τ + V * fs A τ) (U' * fc A τ + V' * fs A τ) := by
  have hA' : 0 ≤ 1 / A := by positivity
  have hX0 : 0 ≤ X := hA'.trans hX
  have hl : 0 ≤ 1 / ℓ := by positivity
  set S := |U| + |V| + |U'| + |V'| with hS
  have hS0 : 0 ≤ S := by positivity
  have n1 := abs_nonneg U
  have n2 := abs_nonneg V
  have n3 := abs_nonneg U'
  have n4 := abs_nonneg V'
  have g1 := gr_cut_lin hB hB0 hA hX hl U V S (by linarith)
  have g2 := gr_cut_lin hB hB0 hA hX hl (-U) (-V) S (by rw [abs_neg, abs_neg]; linarith)
  have g3 := gr_cut_lin hB hB0 hA hX hl U' V' S (by linarith)
  have g4 := gr_cut_lin hB hB0 hA hX hl (-U') (-V') S (by rw [abs_neg, abs_neg]; linarith)
  have hY : 0 ≤ (15 * (1 / ℓ) * S + 1) * X := by positivity
  have h := (g1.mul g4 hY (by positivity) (by positivity)).add
    (g2.mul g3 hY (by positivity) (by positivity))
  rw [← two_mul] at h
  convert h using 2 with τ
  unfold psi
  congr 3 <;> ring_nf

theorem fourth_sum (x y z w : ℝ) : (x + y + z + w) ^ 4 ≤ 64 * (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) := by
  have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
  have h4 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
    have h := pow_le_pow_left₀ (sq_nonneg _) (h2 a b) 2
    have h' := h2 (a ^ 2) (b ^ 2)
    nlinarith
  have h := h4 (x + y) (z + w)
  have h1 := h4 x y
  have h3 := h4 z w
  rw [show x + y + z + w = (x + y) + (z + w) by ring]
  linarith

theorem Test.div_const {g : ℝ → ℝ} {M c : ℝ} (hg : Test g M) (hc : 0 < c) :
    Test (fun t => g t / c) (M / c) := by
  obtain ⟨g1, g2, h⟩ := hg.taylor
  obtain ⟨b, hb⟩ := hg.bdd
  refine ⟨hg.cont.div_const c, ⟨b / c, fun x => ?_⟩, fun z => g1 z / c, fun z => g2 z / c,
    fun z t => ?_⟩
  · rw [abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right (hb x) hc.le
  · rw [show g (z + t) / c - g z / c - g1 z / c * t - g2 z / c * t ^ 2 =
      (g (z + t) - g z - g1 z * t - g2 z * t ^ 2) / c by ring, abs_div, abs_of_pos hc,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h z t) hc.le

theorem testScore_line : TestsSpec.ScoreLine := by
  intro d a β θ ℓ ha hθ hℓ
  obtain ⟨B, hB, hc⟩ := cut_derivs
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hcs := mul_pos hθ cstar_pos
  set ℓ' := ℓ / Real.sqrt 2 with hℓ'
  have hl : 0 < ℓ' := by positivity
  set b := 15 * (1 / ℓ') with hb
  have hb0 : 0 ≤ b := by positivity
  set X := max 1 (1 / Real.sqrt a) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hX0 : 0 ≤ X := by linarith
  set W : ℝ := 9 ^ d * ((1 + 2 * β ^ 2) ^ d) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set C := 2 * (8 * (6 * B) * (6 * B)) with hC
  have hC0 : 0 ≤ C := by positivity
  set W' := X ^ 4 * (8 * (b ^ 4 * (64 * (W + W + W + W)) + 1)) with hW'
  refine line_of_frame (L := C * W' / (θ * cstar)) ha (by positivity)
    (fun P => testScore a β θ ℓ P) fun {ι} _ E G A hE hG hA haA gE gG hEG => ?_
  have hAX : 1 / A ≤ X := (one_div_le_one_div_of_le hs ((Real.sqrt_le_left hA.le).2 haA)).trans
    (le_max_right _ _)
  have hE1 : gsq E ≤ 1 := by
    rw [gE]; have : 0 ≤ a / A ^ 2 := by positivity
    linarith
  let U : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p => cval β E p.2.1 p.1
  let V : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p => cval β G p.2.1 p.1
  let U' : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p => cval β E (rot θ p.2).1 p.1
  let V' : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p => cval β G (rot θ p.2).1 p.1
  let Y : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun p =>
    (b * (|U p| + |V p| + |U' p| + |V' p|) + 1) * X
  have cU : Continuous U := continuous_fst.comp (continuous_pair β θ E)
  have cU' : Continuous U' := continuous_snd.comp (continuous_pair β θ E)
  have cV : Continuous V := continuous_fst.comp (continuous_pair β θ G)
  have cV' : Continuous V' := continuous_snd.comp (continuous_pair β θ G)
  have cY : Continuous Y := by fun_prop
  have iU : Integrable (fun p => U p ^ 4) (gauss3 ι) ∧ ∫ p, U p ^ 4 ∂gauss3 ι ≤ W := by
    simpa only [rot_zero_fst] using cval_fourth d E hE hE1 β 0
  have iV : Integrable (fun p => V p ^ 4) (gauss3 ι) ∧ ∫ p, V p ^ 4 ∂gauss3 ι ≤ W := by
    simpa only [rot_zero_fst] using cval_fourth d G hG gG.le β 0
  have iU' : Integrable (fun p => U' p ^ 4) (gauss3 ι) ∧ ∫ p, U' p ^ 4 ∂gauss3 ι ≤ W :=
    cval_fourth d E hE hE1 β θ
  have iV' : Integrable (fun p => V' p ^ 4) (gauss3 ι) ∧ ∫ p, V' p ^ 4 ∂gauss3 ι ≤ W :=
    cval_fourth d G hG gG.le β θ
  have i1 := iU.1.add iV.1
  have i2 := i1.add iU'.1
  have i3 := i2.add iV'.1
  have : IsProbabilityMeasure (gauss3 ι) := by unfold gauss3; infer_instance
  have i4 := (((i3.const_mul 64).const_mul (b ^ 4)).add (integrable_const (1 : ℝ)))
  have i5 := (i4.const_mul 8).const_mul (X ^ 4)
  have hYle : ∀ p, Y p ^ 4 ≤ X ^ 4 * (8 * (b ^ 4 * (64 * (U p ^ 4 + V p ^ 4 + U' p ^ 4 + V' p ^ 4))
      + 1)) := by
    intro p
    show ((b * (|U p| + |V p| + |U' p| + |V' p|) + 1) * X) ^ 4 ≤ _
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := fourth_sum |U p| |V p| |U' p| |V' p|
    simp only [Even.pow_abs (by decide : Even 4)] at h1
    have h2 : ∀ y : ℝ, (y + 1) ^ 4 ≤ 8 * (y ^ 4 + 1) := fun y => by
      nlinarith [sq_nonneg (y - 1), sq_nonneg (y ^ 2 - 1), sq_nonneg (y ^ 2 - y), sq_nonneg (y+1)]
    refine (h2 _).trans ?_
    rw [mul_pow]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b ^ 4)
    linarith
  have iY : Integrable (fun p => Y p ^ 4) (gauss3 ι) :=
    i5.mono' (cY.pow 4).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hYle p)
  have bY : ∫ p, Y p ^ 4 ∂gauss3 ι ≤ W' := by
    refine (integral_mono iY i5 hYle).trans ?_
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    rw [integral_add' ((i3.const_mul 64).const_mul (b ^ 4)) (integrable_const (1 : ℝ)),
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h3 : ∫ p, (U p ^ 4 + V p ^ 4 + U' p ^ 4 + V' p ^ 4) ∂gauss3 ι ≤ W + W + W + W := by
      have e1 := integral_add i2 iV'.1
      have e2 := integral_add i1 iU'.1
      have e3 := integral_add iU.1 iV.1
      simp only [Pi.add_apply] at e1 e2 e3
      rw [e1, e2, e3]
      linarith [iU.2, iV.2, iU'.2, iV'.2]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 64))
      (by positivity : 0 ≤ b ^ 4)
    simp only [Pi.add_apply] at this ⊢
    linarith
  have hgr : ∀ p, Gr C (Y p) fun τ => psi ℓ' (U p * fc A τ + V p * fs A τ)
      (U' p * fc A τ + V' p * fs A τ) := fun p =>
    gr_psi hc hB hA hAX hl (U p) (V p) (U' p) (V' p)
  have ht := gr_integral (gauss3 ι) hC0 hgr (fun τ => by
      have := continuous_psi ℓ'
      exact (this.comp (((cU.mul continuous_const).add (cV.mul continuous_const)).prodMk
        ((cU'.mul continuous_const).add (cV'.mul continuous_const)))).measurable)
    (fun p => by
      have h0 : 0 ≤ b * (|U p| + |V p| + |U' p| + |V' p|) := by positivity
      show 1 ≤ (b * (|U p| + |V p| + |U' p| + |V' p|) + 1) * X
      nlinarith) iY
  have ht2 := (ht.mono (mul_le_mul_of_nonneg_left bY hC0)).div_const hcs
  convert ht2 using 2 with τ
  unfold testScore
  congr 2
  funext p
  rw [gsq_line hA gE gG hEG, cval_comb, cval_comb]
  congr 1 <;> (simp only [fc, fs, U, V, U', V']; ring)

end
end Sharp
