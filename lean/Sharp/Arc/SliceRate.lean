import Sharp.Arc.ScoreBasic
import Sharp.Arc.RateLine

/-! Lemma 5.2: the average crossing rate and score of Gaussian slices. -/
namespace Sharp
open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-- Two orthonormal combinations of three independent Gaussian vectors. -/
theorem measurePreserving_three {ι : Type} [Fintype ι] (r₁ r₂ r₃ s₁ s₂ s₃ : ℝ)
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 1) (hs : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 = 1)
    (hrs : r₁ * s₁ + r₂ * s₂ + r₃ * s₃ = 0) :
    MeasurePreserving (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) =>
      (r₁ • p.1 + r₂ • p.2.1 + r₃ • p.2.2, s₁ • p.1 + s₂ • p.2.1 + s₃ • p.2.2))
      (gauss3 ι) ((gauss ι).prod (gauss ι)) := by
  classical
  let f1 : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let f2 : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let f3 : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let T : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (r₁ • f1 + r₂ • f2 + r₃ • f3).prod (s₁ • f1 + s₂ • f2 + s₃ • f3)
  have hT : (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) =>
      (r₁ • p.1 + r₂ • p.2.1 + r₃ • p.2.2, s₁ • p.1 + s₂ • p.2.1 + s₃ • p.2.2)) = T := by
    funext p; rfl
  rw [hT]
  refine ⟨T.continuous.measurable, ?_⟩
  have : IsProbabilityMeasure ((gauss3 ι).map T) :=
    Measure.isProbabilityMeasure_map T.continuous.aemeasurable
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, gauss3, charFunDual_prod, charFunDual_prod, charFunDual_prod]
  simp only [charFunDual_gauss, ← Complex.exp_add]
  congr 1
  have hL (x y : (ι → ℝ)) : L (x, y) = L (x, 0) + L (0, y) := by rw [← L.map_add]; simp
  have hs1 (c : ℝ) (x : (ι → ℝ)) : L (c • x, 0) = c * L (x, 0) := by
    rw [← smul_eq_mul, ← L.map_smul]; simp
  have hs2 (c : ℝ) (x : (ι → ℝ)) : L (0, c • x) = c * L (0, x) := by
    rw [← smul_eq_mul, ← L.map_smul]; simp
  have key : sq ((L.comp T).comp (.inl ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))) +
      (sq (((L.comp T).comp (.inr ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))).comp (.inl ℝ (ι → ℝ) (ι → ℝ))) +
        sq (((L.comp T).comp (.inr ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))).comp (.inr ℝ (ι → ℝ) (ι → ℝ)))) =
      sq (L.comp (.inl ℝ (ι → ℝ) (ι → ℝ))) + sq (L.comp (.inr ℝ (ι → ℝ) (ι → ℝ))) := by
    unfold sq
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    set e : (ι → ℝ) := Pi.single i 1
    have e1 : T (e, (0, 0)) = (r₁ • e, s₁ • e) := by simp [T, f1, f2, f3]
    have e2 : T (0, (e, 0)) = (r₂ • e, s₂ • e) := by simp [T, f1, f2, f3]
    have e3 : T (0, (0, e)) = (r₃ • e, s₃ • e) := by simp [T, f1, f2, f3]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [show ((e, 0) : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) = (e, (0, 0)) from rfl, e1, e2, e3,
      hL (r₁ • e), hL (r₂ • e), hL (r₃ • e)]
    simp only [hs1, hs2]
    linear_combination (L (e, 0)) ^ 2 * hr + (L (0, e)) ^ 2 * hs + 2 * L (e, 0) * L (0, e) * hrs
  exact_mod_cast (by linarith : -sq ((L.comp T).comp (.inl ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))) / 2 +
      (-sq (((L.comp T).comp (.inr ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))).comp (.inl ℝ (ι → ℝ) (ι → ℝ))) / 2 +
        -sq (((L.comp T).comp (.inr ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))).comp (.inr ℝ (ι → ℝ) (ι → ℝ))) / 2) =
      -sq (L.comp (.inl ℝ (ι → ℝ) (ι → ℝ))) / 2 + -sq (L.comp (.inr ℝ (ι → ℝ) (ι → ℝ))) / 2)

/-- The induced angle. -/
theorem induced_angle_le {b θ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    2 * Real.arcsin (b * Real.sin (θ / 2)) ≤ b * θ := by
  have hpi := Real.two_le_pi
  have h1 : Real.arcsin (b * Real.sin (θ / 2)) ≤ b * (θ / 2) := by
    refine (Real.arcsin_le_iff_le_sin' ⟨by nlinarith, by nlinarith⟩).2 ?_
    have h := strictConcaveOn_sin_Icc.concaveOn.2 (x := θ / 2) (y := 0)
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩ hb (sub_nonneg.2 hb1) (by ring)
    simpa using h
  linarith

/-- Crossing probability of two correlated mixtures. -/
theorem mixture_cross {ι : Type} [Fintype ι] (R : MvPolynomial ι ℝ) (d : ℕ)
    (hR : R.totalDegree ≤ d) {a b θ : ℝ} (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    gauss3 ι {p | MvPolynomial.eval (a • p.1 + b • p.2.1) R *
      MvPolynomial.eval (a • p.1 + b • (rot θ p.2).1) R < 0} ≤
      ENNReal.ofReal (d * (b * θ) / Real.pi) := by
  have hpi := Real.two_le_pi
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  set u := 2 * Real.arcsin (b * Real.sin (θ / 2)) with hu
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : b * Real.sin (θ / 2) ≤ 1 := by
    nlinarith [Real.sin_le_one (θ / 2)]
  have hu0 : 0 < u := by
    have := Real.arcsin_pos.2 (mul_pos hb hsin)
    linarith
  have hule : u ≤ b * θ := induced_angle_le hb.le hb1 hθ.le hθ1
  have hSu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by nlinarith)
  have hCu : Real.cos u = a ^ 2 + b ^ 2 * Real.cos θ := by
    have h1 : Real.sin (u / 2) = b * Real.sin (θ / 2) := by
      rw [hu, mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.sin_arcsin (by linarith [mul_pos hb hsin]) hs1
    have h2 : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have h3 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [h2, h1, h3]
    linear_combination (-1 : ℝ) * hab
  set C := Real.cos u
  set S := Real.sin u
  have hCS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hθ2 := Real.sin_sq_add_cos_sq θ
  have hT := measurePreserving_three (ι := ι) a b 0 ((a - a * C) / S)
    ((b * Real.cos θ - b * C) / S) (b * Real.sin θ / S) (by linarith)
    (by
      field_simp
      linear_combination hab + b ^ 2 * hθ2 - hCS + 2 * C * hCu + C ^ 2 * hab)
    (by
      field_simp
      linear_combination -hCu - C * hab)
  have hmeas : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) |
      sgn (MvPolynomial.eval p.1 R) ≠ sgn (MvPolynomial.eval (rot u p).1 R)} := by
    have hm : Measurable sgn := by
      unfold sgn; exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    have h1 : Measurable fun p : (ι → ℝ) × (ι → ℝ) => sgn (MvPolynomial.eval p.1 R) :=
      hm.comp ((continuous_mvEval R).comp continuous_fst).measurable
    have h2 : Measurable fun p : (ι → ℝ) × (ι → ℝ) => sgn (MvPolynomial.eval (rot u p).1 R) :=
      hm.comp ((continuous_restrict R).comp (continuous_const.prodMk continuous_id)).measurable
    exact (measurableSet_eq_fun h1 h2).compl
  have h := rotation_disagree _ measurePreserving_rot_gauss d R hR u hu0.le
  rw [← hT.measure_preimage hmeas.nullMeasurableSet] at h
  refine (measure_mono fun p hp => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · have hS := hSu.ne'
    have e1 : a • p.1 + b • p.2.1 + (0 : ℝ) • p.2.2 = a • p.1 + b • p.2.1 := by simp
    have e2 : (rot u (a • p.1 + b • p.2.1 + (0 : ℝ) • p.2.2, ((a - a * C) / S) • p.1 +
        ((b * Real.cos θ - b * C) / S) • p.2.1 + (b * Real.sin θ / S) • p.2.2)).1 =
        a • p.1 + b • (rot θ p.2).1 := by
      funext i
      simp only [rot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change _ * C + _ * S = _
      field_simp
      ring
    rw [Set.mem_preimage, Set.mem_ofPred_eq, e2, e1]
    exact sgn_ne_of_mul_neg hp
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hule (by positivity))
      (by linarith)

section slices
variable {ι : Type} [Fintype ι]

/-- The crossing event for slices, on the full product space. -/
def sliceSet (β η θ : ℝ) (P : MvPolynomial ι ℝ) :
    Set ((ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ)))) :=
  {p | cval β (gslice η p.1 P) p.2.2.1 p.2.1 * cval β (gslice η p.1 P) (rot θ p.2.2).1 p.2.1 < 0}

omit [Fintype ι] in
theorem continuous_cval_gslice {X : Type*} [TopologicalSpace X] (β η : ℝ) (P : MvPolynomial ι ℝ)
    (f g k : X → ι → ℝ) (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun x => cval β (gslice η (f x) P) (g x) (k x) := by
  simp only [cval_gslice]
  refine Complex.continuous_re.comp (continuous_aeval_comp P _ fun i => ?_)
  have h1 : Continuous fun x => f x i := (continuous_apply i).comp hf
  have h2 : Continuous fun x => g x i := (continuous_apply i).comp hg
  have h3 : Continuous fun x => k x i := (continuous_apply i).comp hk
  fun_prop

omit [Fintype ι] in
theorem continuous_rot_fst {X : Type*} [TopologicalSpace X] (θ : ℝ)
    (f : X → (ι → ℝ) × (ι → ℝ)) (hf : Continuous f) : Continuous fun x => (rot θ (f x)).1 :=
  continuous_fst.comp (continuous_rot.comp (continuous_const.prodMk hf))

theorem measurableSet_sliceSet (β η θ : ℝ) (P : MvPolynomial ι ℝ) :
    MeasurableSet (sliceSet β η θ P) := by
  have h1 := continuous_cval_gslice β η P
    (fun p : (ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) => p.1) (fun p => p.2.2.1) (fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 := continuous_cval_gslice β η P
    (fun p : (ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) => p.1) (fun p => (rot θ p.2.2).1)
    (fun p => p.2.1) (by fun_prop) (continuous_rot_fst θ _ (by fun_prop)) (by fun_prop)
  exact (isOpen_lt (h1.mul h2) continuous_const).measurableSet

/-- Lemma 5.2 in probability form, for fixed `w'`. -/
theorem slice_cross (d : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) {β η θ : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (w' : ι → ℝ) :
    gauss3 ι {p | (p.1, (w', p.2)) ∈ sliceSet β η θ P} ≤
      ENNReal.ofReal (d * (Real.sqrt (1 + β ^ 2) * Real.sqrt η * θ) / Real.pi) := by
  have hc : 1 ≤ Real.sqrt (1 + η * β ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [mul_nonneg hη.le (sq_nonneg β)])
  set c := Real.sqrt (1 + η * β ^ 2)
  have hc0 : 0 < c := by linarith
  have hα := one_le_alpha β
  set α := Real.sqrt (1 + β ^ 2)
  have hη0 : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hc2 : c ^ 2 = 1 + η * β ^ 2 := Real.sq_sqrt (by positivity)
  have hα2 : α ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hη2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have hη3 : Real.sqrt (1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  obtain ⟨R, hR, hRe⟩ := exists_affineRe P c
    (fun i => Complex.I * ((Real.sqrt η * (β * w' i) : ℝ) : ℂ))
  have hval (z w : ι → ℝ) : cval β (gslice η z P) w w' =
      MvPolynomial.eval ((Real.sqrt (1 - η) / c) • z + (α * Real.sqrt η / c) • w) R := by
    rw [hRe, cval_gslice]
    congr 3
    funext i
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change _ + _ * (α * _) = _
    field_simp
  simp only [sliceSet, Set.mem_ofPred_eq, hval]
  refine (mixture_cross R d (hR.trans hP) (by positivity) ?_ hθ hθ1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [div_pow, div_pow, mul_pow, hη2, hη3, hα2, hc2]
    have : (1 : ℝ) + η * β ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · have hle : α * Real.sqrt η / c ≤ α * Real.sqrt η := div_le_self (by positivity) hc
    have hpi := Real.pi_pos
    gcongr

theorem lintegral_slice (d : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) {β η θ : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ((gauss ι).prod (gauss3 ι)) (sliceSet β η θ P) ≤
      ENNReal.ofReal (d * (Real.sqrt (1 + β ^ 2) * Real.sqrt η * θ) / Real.pi) := by
  have hS := measurableSet_sliceSet β η θ P
  have h1 : ((gauss ι).prod (gauss3 ι)) (sliceSet β η θ P) =
      ∫⁻ z, ∫⁻ w', ((gauss ι).prod (gauss ι)) {q | (z, (w', q)) ∈ sliceSet β η θ P}
        ∂gauss ι ∂gauss ι := by
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun z => ?_
    rw [gauss3, Measure.prod_apply (measurable_prodMk_left hS)]
    rfl
  have h2 : ∀ w' : ι → ℝ, ∫⁻ z, ((gauss ι).prod (gauss ι)) {q | (z, (w', q)) ∈ sliceSet β η θ P}
      ∂gauss ι ≤ ENNReal.ofReal (d * (Real.sqrt (1 + β ^ 2) * Real.sqrt η * θ) / Real.pi) := by
    intro w'
    refine le_trans (le_of_eq ?_) (slice_cross d P hP (β := β) hη hη1 hθ hθ1 w')
    have hm : MeasurableSet {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
        (p.1, (w', p.2)) ∈ sliceSet β η θ P} :=
      hS.preimage (by fun_prop :
        Measurable fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => (p.1, (w', p.2)))
    rw [gauss3, Measure.prod_apply hm]
    rfl
  rw [h1, lintegral_lintegral_swap]
  · exact (lintegral_mono h2).trans (by simp)
  · have h3 : MeasurableSet {p : ((ι → ℝ) × (ι → ℝ)) × ((ι → ℝ) × (ι → ℝ)) |
        (p.1.1, (p.1.2, p.2)) ∈ sliceSet β η θ P} :=
      hS.preimage (by fun_prop : Measurable
        fun p : ((ι → ℝ) × (ι → ℝ)) × ((ι → ℝ) × (ι → ℝ)) => (p.1.1, (p.1.2, p.2)))
    exact (measurable_measure_prodMk_left h3).aemeasurable

theorem measurable_rate_gslice (β η θ : ℝ) (P : MvPolynomial ι ℝ) :
    Measurable fun z => rate β θ (gslice η z P) :=
  (measurable_measure_prodMk_left (measurableSet_sliceSet β η θ P)).ennreal_toReal.div_const _

/-- Lemma 5.2 for the unsmoothed rate. -/
theorem rate_slice (d : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) (β η θ : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun z => rate β θ (gslice η z P)) (gauss ι) ∧
    ∫ z, rate β θ (gslice η z P) ∂gauss ι ≤
      Real.sqrt (1 + β ^ 2) * d * gphi 0 * Real.sqrt η := by
  have hpi := Real.pi_pos
  have hcs := cstar_pos
  refine ⟨Integrable.of_bound (measurable_rate_gslice β η θ P).aestronglyMeasurable
    (1 / (θ * cstar)) (Eventually.of_forall fun z => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg hθ _ _)]
    exact rate_le hθ _ _
  have hS := measurableSet_sliceSet β η θ P
  have h1 : ∫ z, rate β θ (gslice η z P) ∂gauss ι =
      ((gauss ι).prod (gauss3 ι)).real (sliceSet β η θ P) / (θ * cstar) := by
    unfold rate
    rw [integral_div, Measure.real, Measure.prod_apply hS, ← integral_toReal]
    · rfl
    · exact (measurable_measure_prodMk_left hS).aemeasurable
    · exact Eventually.of_forall fun z => measure_lt_top _ _
  have h2 : ((gauss ι).prod (gauss3 ι)).real (sliceSet β η θ P) ≤
      d * (Real.sqrt (1 + β ^ 2) * Real.sqrt η * θ) / Real.pi :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_slice d P hP hη hη1 hθ hθ1)
  have h3 : Real.pi * cstar * gphi 0 = 1 := by
    rw [cstar_eq, gphi_zero]
    have h4 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have h5 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    generalize Real.sqrt (2 * Real.pi) = t at h4 h5
    field_simp
    linarith
  rw [h1, div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  rw [div_eq_iff hpi.ne']
  linear_combination (-(d * (Real.sqrt (1 + β ^ 2) * Real.sqrt η * θ))) * h3

theorem measurable_score_gslice (β η θ ℓ : ℝ) (P : MvPolynomial ι ℝ) :
    Measurable fun z => score β θ ℓ (gslice η z P) := by
  have hN : Measurable fun z => gnorm (gslice η z P) := by
    unfold gnorm
    refine Measurable.sqrt ?_
    have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) =>
        MvPolynomial.eval p.2 (gslice η p.1 P) ^ 2 := by
      simp only [eval_gslice]
      exact ((continuous_mvEval P).comp (by fun_prop)).pow 2
    exact (hc.measurable.stronglyMeasurable.integral_prod_right').measurable
  have h1 := continuous_cval_gslice β η P
    (fun p : (ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) => p.1) (fun p => p.2.2.1) (fun p => p.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 := continuous_cval_gslice β η P
    (fun p : (ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) => p.1) (fun p => (rot θ p.2.2).1)
    (fun p => p.2.1) (by fun_prop) (continuous_rot_fst θ _ (by fun_prop)) (by fun_prop)
  have h3 : Measurable fun p : (ι → ℝ) × ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) =>
      psi ℓ (cval β (gslice η p.1 P) p.2.2.1 p.2.1 / gnorm (gslice η p.1 P))
        (cval β (gslice η p.1 P) (rot θ p.2.2).1 p.2.1 / gnorm (gslice η p.1 P)) :=
    (continuous_psi ℓ).measurable.comp ((h1.measurable.div (hN.comp measurable_fst)).prodMk
      (h2.measurable.div (hN.comp measurable_fst)))
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := gauss3 ι)).measurable.div_const _

/-- Lemma 5.2. -/
theorem score_slice (d : ℕ) (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) (β η θ ℓ : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hℓ : 0 < ℓ) :
    Integrable (fun z => score β θ ℓ (gslice η z P)) (gauss ι) ∧
    ∫ z, score β θ ℓ (gslice η z P) ∂gauss ι ≤
      Real.sqrt (1 + β ^ 2) * d * gphi 0 * Real.sqrt η := by
  obtain ⟨h1, h2⟩ := rate_slice d P hP β η θ hη hη1 hθ hθ1
  have h3 : Integrable (fun z => score β θ ℓ (gslice η z P)) (gauss ι) := by
    refine Integrable.of_bound (measurable_score_gslice β η θ ℓ P).aestronglyMeasurable
      (1 / (θ * cstar)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (score_nonneg hθ _ _ _)]
    exact (score_le_rate hθ hℓ _ _).trans (rate_le hθ _ _)
  exact ⟨h3, (integral_mono h3 h1 fun z => score_le_rate hθ hℓ _ _).trans h2⟩

end slices
end
end Sharp
