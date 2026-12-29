import Sharp.Arc.Match
import Sharp.Arc.Gauss
import Sharp.Arc.Score
import Sharp.Lower.GaussPoly
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Lemma 5.4 for one fixed real polynomial: the crossing rate at small angles. -/
namespace Sharp
open Polynomial Set MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

/-- If a zero of odd multiplicity is the only zero in a closed interval, the ends have
opposite signs. -/
theorem mul_neg_of_unique {H : ℝ[X]} {r p q : ℝ} (hr : r ∈ changeZeros H) (hp : p < r)
    (hq : r < q) (hu : ∀ t ∈ Icc p q, H.eval t = 0 → t = r) : H.eval p * H.eval q < 0 := by
  have hH : H ≠ 0 := by rintro rfl; simp [changeZeros] at hr
  have ho := (mem_changeZeros hH).1 hr
  obtain ⟨g, -, hgr, hg⟩ := exists_factor hH r
  have hgn : ∀ t ∈ Icc p q, g.eval t ≠ 0 := fun t ht h0 => by
    have : H.eval t = 0 := by rw [hg, eval_mul, h0, mul_zero]
    rw [hu t ht this] at h0
    exact hgr h0
  have hgpq : 0 < g.eval p * g.eval q := by
    by_contra hc
    have hle := (hp.trans hq).le
    have hc' : ContinuousOn (fun x => g.eval x) (Icc p q) := g.continuous.continuousOn
    have hp0 := hgn p ⟨le_rfl, hle⟩
    have hq0 := hgn q ⟨hle, le_rfl⟩
    have hneg : g.eval p * g.eval q < 0 := lt_of_le_of_ne (not_lt.1 hc) (mul_ne_zero hp0 hq0)
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hle hc' ⟨h2.le, h1.le⟩
      exact hgn t ht h0
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hle hc' ⟨h1.le, h2.le⟩
      exact hgn t ht h0
  rw [hg]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have h4 : (p - r) ^ H.rootMultiplicity r < 0 := ho.pow_neg (by linarith)
  have h5 : 0 < (q - r) ^ H.rootMultiplicity r := pow_pos (by linarith) _
  have h6 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h4 h5) hgpq
  linarith

/-- At a small radius, a sign change across an interval means its centre is near one
sign-changing zero. -/
theorem sign_change_iff {H : ℝ[X]} (hH : H ≠ 0) {e : ℝ} (he : 0 < e)
    (hsep : ∀ r ∈ H.roots.toFinset, ∀ r' ∈ H.roots.toFinset, r ≠ r' → 2 * e < |r - r'|) (m : ℝ) :
    H.eval (m - e) * H.eval (m + e) < 0 ↔ ∃ r ∈ changeZeros H, |m - r| < e := by
  constructor
  · intro h
    obtain ⟨t, ht, h1, h2⟩ := exists_changeZero H (by linarith) h
    exact ⟨t, ht, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    refine mul_neg_of_unique hr (by linarith) (by linarith) fun t ht h0 => ?_
    by_contra hne
    have := hsep t (Multiset.mem_toFinset.2 ((mem_roots hH).2 h0)) r (Finset.mem_filter.1 hr).1 hne
    have h3 : |t - r| ≤ 2 * e := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith

theorem gauss_real_Ioo {a b : ℝ} : (gaussianReal 0 1).real (Ioo a b) = ∫ x in Ioo a b, gphi x := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg fun x => gphi_nonneg x

/-- Mass of a short interval, compared with the density at a point. -/
theorem gauss_real_Ioo_sub {a b r M : ℝ} (hab : a ≤ b) (hM : ∀ x ∈ Ioo a b, |x - r| ≤ M) :
    |(gaussianReal 0 1).real (Ioo a b) - (b - a) * gphi r| ≤ (b - a) * M := by
  have hv : (volume : Measure ℝ).real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hi : IntegrableOn gphi (Ioo a b) := (integrable_gaussianPDFReal 0 1).integrableOn
  have h1 : (gaussianReal 0 1).real (Ioo a b) - (b - a) * gphi r =
      ∫ x in Ioo a b, (gphi x - gphi r) := by
    rw [integral_sub hi (integrableOn_const (by simp)), setIntegral_const, hv,
      gauss_real_Ioo, smul_eq_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) (by simp) fun x hx => ?_).trans_eq ?_
  · have := gphi_lipschitz.dist_le_mul x r
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
    exact this.trans (hM x hx)
  · rw [hv, mul_comm]

theorem gauss_real_Ioo_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Ioo a b) ≤ b - a := by
  have hv : (volume : Measure ℝ).real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  rw [gauss_real_Ioo]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo a b) (f := gphi) (C := 1)
    (by simp) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gphi_nonneg x)]; exact gphi_le_one x
  rw [hv, one_mul] at this
  exact (le_abs_self _).trans this

theorem abs_window {c e r : ℝ} (hc : 0 < c) :
    {x : ℝ | |c * x - r| < e} = Ioo ((r - e) / c) ((r + e) / c) := by
  ext x
  rw [mem_ofPred_eq, abs_lt, mem_Ioo, div_lt_iff₀ hc, lt_div_iff₀ hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem tendsto_sin_half_div : Tendsto (fun θ : ℝ => Real.sin (θ / 2) / θ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : HasDerivAt (fun θ : ℝ => Real.sin (θ / 2)) (1 / 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).div_const 2).sin
    simpa using this
  have h2 := h.tendsto_slope_zero_right
  refine h2.congr' (Eventually.of_forall fun θ => ?_)
  simp [div_eq_inv_mul]

/-- One zero: the scaled mass of its window. -/
theorem tendsto_window (r y : ℝ) : Tendsto (fun θ : ℝ => (gaussianReal 0 1).real
      {x | |Real.cos (θ / 2) * x - r| < Real.sin (θ / 2) * |y|} / θ) (𝓝[>] 0)
    (𝓝 (|y| * gphi r)) := by
  have hc0 : Tendsto (fun θ : ℝ => Real.cos (θ / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun θ : ℝ => Real.cos (θ / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs0 : Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun θ : ℝ => Real.sin (θ / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  let L : ℝ → ℝ := fun θ => 2 * (Real.sin (θ / 2) * |y|) / Real.cos (θ / 2)
  let M : ℝ → ℝ := fun θ => |r| * |1 / Real.cos (θ / 2) - 1| +
    Real.sin (θ / 2) * |y| / Real.cos (θ / 2)
  have hL : Tendsto (fun θ => L θ / θ) (𝓝[>] 0) (𝓝 |y|) := by
    have h := ((tendsto_sin_half_div.const_mul (2 * |y|)).div hc0 one_ne_zero)
    rw [show 2 * |y| * (1 / 2) / 1 = |y| by ring] at h
    refine h.congr fun θ => ?_
    simp only [L, Pi.div_apply]
    ring
  have hM : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).div hc0 one_ne_zero).sub_const 1).abs.const_mul |r|
    have h2 := (hs0.mul_const |y|).div hc0 one_ne_zero
    have h3 := h1.add h2
    simpa [M] using h3
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ 0 < Real.cos (θ / 2) ∧ 0 ≤ Real.sin (θ / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
      with θ h1 h2
    have h1' : 0 < θ := h1
    have := Real.two_le_pi
    exact ⟨h1, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  have hdiff : Tendsto (fun θ : ℝ => (gaussianReal 0 1).real
      {x | |Real.cos (θ / 2) * x - r| < Real.sin (θ / 2) * |y|} / θ - L θ / θ * gphi r)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun θ => L θ / θ * M θ) ?_ (by simpa using hL.mul hM)
    filter_upwards [hev] with θ ⟨hθ, hc, hs⟩
    set c := Real.cos (θ / 2)
    set e := Real.sin (θ / 2) * |y|
    have he : 0 ≤ e := by positivity
    have hle : (r - e) / c ≤ (r + e) / c := div_le_div_of_nonneg_right (by linarith) hc.le
    have hlen : (r + e) / c - (r - e) / c = L θ := by simp only [L]; ring
    have h := gauss_real_Ioo_sub (r := r) (M := M θ) hle fun x hx => by
      have h1 : |x - r / c| ≤ e / c := by
        have hx1 := hx.1; have hx2 := hx.2
        rw [sub_div] at hx1; rw [add_div] at hx2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |r / c - r| = |r| * |1 / c - 1| := by rw [← abs_mul]; congr 1; ring
      calc |x - r| ≤ |x - r / c| + |r / c - r| := abs_sub_le _ _ _
        _ ≤ M θ := by rw [h2]; simp only [M]; linarith
    rw [hlen] at h
    rw [abs_window hc, Real.norm_eq_abs, show ∀ a : ℝ, a / θ - L θ / θ * gphi r =
      (a - L θ * gphi r) / θ from fun a => by ring, abs_div, abs_of_pos hθ,
      show L θ / θ * M θ = L θ * M θ / θ by ring]
    exact div_le_div_of_nonneg_right h hθ.le
  have := hdiff.add (hL.mul_const (gphi r))
  simpa using this

/-- Points at which the two endpoints of the window have strictly opposite signs. -/
def flipSet (H : ℝ[X]) (θ y : ℝ) : Set ℝ :=
  {x | H.eval (Real.cos (θ / 2) * x - Real.sin (θ / 2) * y) *
    H.eval (Real.cos (θ / 2) * x + Real.sin (θ / 2) * y) < 0}

theorem flipSet_abs (H : ℝ[X]) (θ y : ℝ) : flipSet H θ y = flipSet H θ |y| := by
  rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h]
    ext x
    simp only [flipSet, mem_ofPred_eq, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [mul_comm]

/-- Pointwise limit for a fixed difference. -/
theorem tendsto_flipSet {H : ℝ[X]} (hH : H ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun θ : ℝ => (gaussianReal 0 1).real (flipSet H θ y) / θ) (𝓝[>] 0)
      (𝓝 (|y| * zSum H)) := by
  classical
  have hy' : 0 < |y| := abs_pos.2 hy
  have hs0 : Tendsto (fun θ : ℝ => Real.sin (θ / 2) * |y|) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun θ : ℝ => Real.sin (θ / 2) * |y| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsep : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ r ∈ H.roots.toFinset, ∀ r' ∈ H.roots.toFinset, r ≠ r' →
      2 * (Real.sin (θ / 2) * |y|) < |r - r'| := by
    refine (Finset.eventually_all _).2 fun r _ => (Finset.eventually_all _).2 fun r' _ => ?_
    by_cases h : r = r'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have h1 : 0 < |r - r'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 h); positivity
      filter_upwards [hs0.eventually (gt_mem_nhds h1)] with θ hθ _
      linarith
  have hsum : Tendsto (fun θ : ℝ => ∑ r ∈ changeZeros H, (gaussianReal 0 1).real
      {x | |Real.cos (θ / 2) * x - r| < Real.sin (θ / 2) * |y|} / θ) (𝓝[>] 0)
      (𝓝 (∑ r ∈ changeZeros H, |y| * gphi r)) :=
    tendsto_finsetSum _ fun r _ => tendsto_window r y
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [hsep, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
    with θ hsep h1 h2
  have h1' : 0 < θ := h1
  have hpi := Real.two_le_pi
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hset : flipSet H θ y = ⋃ r ∈ changeZeros H,
      {x | |Real.cos (θ / 2) * x - r| < Real.sin (θ / 2) * |y|} := by
    rw [flipSet_abs]
    ext x
    simp only [flipSet, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact sign_change_iff hH (mul_pos hs hy') hsep _
  rw [hset, measureReal_biUnion_finset, Finset.sum_div]
  · intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h3 := hsep r (Finset.mem_filter.1 hr).1 r' (Finset.mem_filter.1 hr').1 hne
    simp only [mem_ofPred_eq] at hx hx'
    have h4 := abs_sub_le r (Real.cos (θ / 2) * x) r'
    rw [abs_sub_comm r (Real.cos (θ / 2) * x)] at h4
    linarith
  · exact fun r _ => (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Domination by a multiple of the difference. -/
theorem flipSet_le (H : ℝ[X]) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (y : ℝ) :
    (gaussianReal 0 1).real (flipSet H θ y) / θ ≤ 2 * (changeZeros H).card * |y| := by
  have hpi := Real.two_le_pi
  have hc : 1 / 2 ≤ Real.cos (θ / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
    nlinarith
  have hc0 : 0 < Real.cos (θ / 2) := by linarith
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  rcases eq_or_ne y 0 with rfl | hy
  · have : flipSet H θ 0 = ∅ := by
      ext x
      simp only [flipSet, mul_zero, sub_zero, add_zero, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_lt]
      exact mul_self_nonneg _
    simp [this]
  have hy' : 0 < |y| := abs_pos.2 hy
  have hsub : flipSet H θ y ⊆ ⋃ r ∈ changeZeros H,
      {x | |Real.cos (θ / 2) * x - r| < Real.sin (θ / 2) * |y|} := by
    rw [flipSet_abs]
    intro x hx
    have he : 0 < Real.sin (θ / 2) * |y| := mul_pos hs hy'
    obtain ⟨t, ht, h2, h3⟩ := exists_changeZero H
      (p := Real.cos (θ / 2) * x - Real.sin (θ / 2) * |y|)
      (q := Real.cos (θ / 2) * x + Real.sin (θ / 2) * |y|) (by linarith) hx
    refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
    rw [mem_ofPred_eq, abs_lt]
    constructor <;> linarith
  rw [div_le_iff₀ h0]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 * θ * |y|) fun r _ => ?_).trans (le_of_eq ?_)
  · rw [abs_window hc0]
    set e := Real.sin (θ / 2) * |y|
    have he : 0 < e := mul_pos hs hy'
    refine (gauss_real_Ioo_le (div_le_div_of_nonneg_right (by linarith) hc0.le)).trans ?_
    rw [← sub_div, div_le_iff₀ hc0]
    have h4 : e ≤ θ / 2 * |y| := mul_le_mul_of_nonneg_right hs1 hy'.le
    have h5 : 0 < θ * |y| := by positivity
    nlinarith
  · rw [nsmul_eq_mul]; ring

theorem gphi_zero : gphi 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [gphi_eq]

theorem cstar_eq : cstar = 2 * gphi 0 := by
  rw [gphi_zero, cstar, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  field_simp
  linarith

theorem cstar_pos : 0 < cstar := by have := Real.pi_pos; unfold cstar; positivity

theorem integrable_abs_gauss : Integrable (fun y : ℝ => |y|) (gaussianReal 0 1) := by
  have h := (integrable_pow_gauss 1).abs
  simpa using h

theorem integral_abs_gauss : ∫ y : ℝ, |y| ∂gaussianReal 0 1 = cstar := by
  have hev (x : ℝ) : phi |x| = phi x := by rw [phi_eq, phi_eq, sq_abs]
  have h1 : ∫ y : ℝ, |y| ∂gaussianReal 0 1 = 2 * ∫ y in Ioi (0 : ℝ), phi y * y := by
    rw [integral_gauss_eq, ← integral_comp_abs (f := fun y => phi y * y)]
    simp only [hev]
  have hint : Integrable fun y : ℝ => phi y * y :=
    (integrable_gauss_iff _).1 (by simpa using integrable_pow_gauss 1)
  have hlim : Tendsto phi atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun x => ?_
    rw [phi_eq, Function.comp_apply, neg_div]
  have h2 : ∫ y in Ioi (0 : ℝ), phi y * y = phi 0 := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun x => -phi x)
      (f' := fun y => phi y * y) (m := 0) (fun x _ => ((hasDerivAt_phi x).neg).congr_deriv (by ring))
      hint.integrableOn (by simpa using hlim.neg)
    simpa using this
  rw [h1, h2, cstar_eq]
  rfl

theorem measurableSet_flip (H : ℝ[X]) (θ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ flipSet H θ p.2} := by
  have h : Continuous fun p : ℝ × ℝ =>
      H.eval (Real.cos (θ / 2) * p.1 - Real.sin (θ / 2) * p.2) *
        H.eval (Real.cos (θ / 2) * p.1 + Real.sin (θ / 2) * p.2) :=
    (H.continuous.comp (by fun_prop)).mul (H.continuous.comp (by fun_prop))
  exact (isOpen_lt h continuous_const).measurableSet

/-- The crossing probability as an average over the difference. -/
theorem crossing_eq (H : ℝ[X]) (θ : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p | H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0} =
    ∫ y, (gaussianReal 0 1).real (flipSet H θ y) ∂gaussianReal 0 1 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ |
      H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0} := by
    have h : Continuous fun p : ℝ × ℝ =>
        H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) :=
      (H.continuous.comp (by fun_prop)).mul (H.continuous.comp (by fun_prop))
    exact (isOpen_lt h continuous_const).measurableSet
  have hT := measurePreserving_rotPlane (-(θ / 2))
  have hpre : rotPlane (-(θ / 2)) ⁻¹' {p : ℝ × ℝ |
      H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0} =
      {p : ℝ × ℝ | p.1 ∈ flipSet H θ p.2} := by
    ext ⟨x, y⟩
    have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      rw [← Real.cos_two_mul']; congr 1; ring
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    simp only [rotPlane, mem_preimage, mem_ofPred_eq, flipSet, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Real.cos_neg, Real.sin_neg, hc, hs]
    have e1 : Real.cos (θ / 2) * x + -Real.sin (θ / 2) * y =
        Real.cos (θ / 2) * x - Real.sin (θ / 2) * y := by ring
    have e2 : (Real.cos (θ / 2) * x + -Real.sin (θ / 2) * y) *
        (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) +
        (Real.cos (θ / 2) * y - -Real.sin (θ / 2) * x) *
          (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) =
        Real.cos (θ / 2) * x + Real.sin (θ / 2) * y := by
      linear_combination (Real.cos (θ / 2) * x + Real.sin (θ / 2) * y) * h1
    rw [e2, e1]
  rw [Measure.real, ← hT.measure_preimage hmeas.nullMeasurableSet, hpre,
    Measure.prod_apply_symm (measurableSet_flip H θ), ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right (measurableSet_flip H θ)).aemeasurable
  · exact Eventually.of_forall fun y => measure_lt_top _ _

/-- The infinitesimal crossing rate of one real polynomial. -/
theorem crossing_limit (H : ℝ[X]) (hH : H ≠ 0) :
    Tendsto (fun θ : ℝ => ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p | H.eval p.1 * H.eval (p.1 * Real.cos θ + p.2 * Real.sin θ) < 0} / (θ * cstar))
      (𝓝[>] 0) (𝓝 (zSum H)) := by
  have hlim : Tendsto (fun θ : ℝ => ∫ y, (gaussianReal 0 1).real (flipSet H θ y) / θ
      ∂gaussianReal 0 1) (𝓝[>] 0) (𝓝 (∫ y, |y| * zSum H ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => 2 * (changeZeros H).card * |y|) ?_ ?_ (integrable_abs_gauss.const_mul _) ?_
    · refine Eventually.of_forall fun θ => ?_
      exact ((measurable_measure_prodMk_right
        (measurableSet_flip H θ)).ennreal_toReal.div_const θ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
        with θ h1 h2
      refine Eventually.of_forall fun y => ?_
      have h1' : 0 < θ := h1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact flipSet_le H h1 (le_of_lt h2) y
    · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h0 : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [h0] with y hy
      exact tendsto_flipSet hH hy
  rw [integral_mul_const, integral_abs_gauss] at hlim
  have h := hlim.div_const cstar
  rw [mul_div_cancel_left₀ _ cstar_pos.ne'] at h
  refine h.congr fun θ => ?_
  rw [crossing_eq, integral_div, div_div]

end
end Sharp
