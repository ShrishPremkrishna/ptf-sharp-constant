import Sharp.Arc.Small
import Sharp.Arc.ScoreBasic
import Sharp.Lower.HermiteSubst

/-! Lemma 5.1: norms after the complex substitution, and the smoothing loss. -/
namespace Sharp
open MeasureTheory ProbabilityTheory Filter
noncomputable section
variable {ι : Type} [Fintype ι]

/-- `cval` as one polynomial in the pair `(w,w')`. -/
theorem exists_joint {ι : Type} (β : ℝ) (q : MvPolynomial ι ℝ) : ∃ R : MvPolynomial (ι ⊕ ι) ℝ,
    R.totalDegree ≤ q.totalDegree ∧ ∀ w w' : ι → ℝ,
      MvPolynomial.eval (Sum.elim w w') R = cval β q w w' := by
  obtain ⟨R, hR, h⟩ := exists_rePoly q (fun i : ι =>
    MvPolynomial.C ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) * MvPolynomial.X (Sum.inl i) +
      MvPolynomial.C (Complex.I * (β : ℂ)) * MvPolynomial.X (Sum.inr i)) (fun i => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_ <;>
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  refine ⟨R, hR, fun w w' => ?_⟩
  rw [h, cval]
  congr 3
  funext i
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  push_cast
  ring

theorem measurePreserving_sumElim : MeasurePreserving
    (fun z : (ι → ℝ) × (ι → ℝ) => (Sum.elim z.1 z.2 : ι ⊕ ι → ℝ))
    ((gauss ι).prod (gauss ι)) (gauss (ι ⊕ ι)) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ ι => ℝ)
    (fun _ => gaussianReal 0 1)
  have e : (fun z : (ι → ℝ) × (ι → ℝ) => (Sum.elim z.1 z.2 : ι ⊕ ι → ℝ)) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι => ℝ).symm := by
    funext z i
    cases i <;> rfl
  rw [e]
  exact h

theorem memLp_cval (β : ℝ) (q : MvPolynomial ι ℝ) (r : ENNReal) (hr : r ≠ ⊤) :
    MemLp (fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2) r ((gauss ι).prod (gauss ι)) := by
  classical
  obtain ⟨R, -, hR⟩ := exists_joint β q
  have h := (gauss_polyMemLp (ι := ι ⊕ ι) R r hr).comp_measurePreserving measurePreserving_sumElim
  refine h.congr_norm ?_ (Eventually.of_forall fun z => ?_)
  · exact (continuous_cval_comp β q _ _ continuous_fst continuous_snd).aestronglyMeasurable
  · simp only [Function.comp_apply, hR]

theorem integral_joint (R : MvPolynomial (ι ⊕ ι) ℝ) (k : ℕ) :
    ∫ z : (ι → ℝ) × (ι → ℝ), MvPolynomial.eval (Sum.elim z.1 z.2) R ^ k ∂(gauss ι).prod (gauss ι) =
      ∫ x, MvPolynomial.eval x R ^ k ∂gauss (ι ⊕ ι) := by
  rw [← measurePreserving_sumElim.map_eq, integral_map
    measurePreserving_sumElim.measurable.aemeasurable]
  exact ((continuous_mvEval R).pow k).aestronglyMeasurable

section norms
variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem cval_eq_sub (β : ℝ) (q : MvPolynomial ι ℝ) (z : (ι → ℝ) × (ι → ℝ)) : cval β q z.1 z.2 =
    (sub ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) (Complex.I * (β : ℂ)) q z).re := by
  unfold cval sub
  congr 3
  funext i
  push_cast
  ring

theorem subst_unit (β : ℝ) :
    ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) ^ 2 + (Complex.I * (β : ℂ)) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), mul_pow, Complex.I_sq]
  push_cast
  ring

theorem gsq_level_nonneg (l : ℕ) (q : MvPolynomial ι ℝ) : 0 ≤ gsq (level l q) :=
  integral_nonneg fun _ => sq_nonneg _

theorem cval_sq_upper (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d) (β : ℝ) :
    ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 ^ 2 ∂(gauss ι).prod (gauss ι) ≤
      (1 + 2 * β ^ 2) ^ d * gnorm q ^ 2 := by
  have h := hermite_complex_norm (ι := ι) d q hq _ _ (subst_unit β)
  have h1 : ‖((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ)‖ ^ 2 + ‖Complex.I * (β : ℂ)‖ ^ 2 = 1 + 2 * β ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  rw [h1] at h
  have h2 : ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 ^ 2 ∂(gauss ι).prod (gauss ι) ≤
      ∫ z, ‖sub ((Real.sqrt (1 + β ^ 2) : ℝ) : ℂ) (Complex.I * (β : ℂ)) q z‖ ^ 2
        ∂(gauss ι).prod (gauss ι) := by
    refine integral_mono (memLp_cval β q 2 (by simp)).integrable_sq
      (sub_memLp _ _ q).integrable_norm_pow' fun z => ?_
    rw [cval_eq_sub]
    exact sq_le_sq.2 ((Complex.abs_re_le_norm _).trans (le_abs_self _))
  refine h2.trans (h.le.trans ?_)
  rw [gnorm_sq, show ∫ x, MvPolynomial.eval x q ^ 2 ∂gauss ι = gsq q from rfl,
    hermite_norm (ι := ι) d q hq, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (gsq_level_nonneg l q)
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg β]) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))

/-- Real part of the conditional mean. -/
theorem mean_re (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d) (c s : ℂ)
    (h : c ^ 2 + s ^ 2 = 1) (x : ι → ℝ) : ∫ y, (sub c s q (x, y)).re ∂gauss ι =
      (∑ l ∈ Finset.range (d + 1), c ^ l * (MvPolynomial.eval x (level l q) : ℂ)).re := by
  have h0 (i : ι) (m : ℕ) : MemLp (fun y : ι → ℝ => c * (x i : ℂ) + s * (y i : ℂ)) m (gauss ι) := by
    have e1 : MemLp (fun _ : ι → ℝ => c * (x i : ℂ)) m (gauss ι) := memLp_const _
    have e2 : MemLp (fun y : ι → ℝ => s * (y i : ℂ)) m (gauss ι) := (coordC i m).const_mul s
    exact e1.add e2
  have hm : MemLp (fun y : ι → ℝ => sub c s q (x, y)) 2 (gauss ι) :=
    memLp_aeval _ (fun (y : ι → ℝ) i => c * (x i : ℂ) + s * (y i : ℂ)) h0 q 2 two_ne_zero
  have h1 := integral_re (hm.integrable (by norm_num))
  simp only [RCLike.re_eq_complex_re] at h1
  rw [h1, ← hermite_complex_mean (ι := ι) d q hq c s h x]
  rfl

theorem cval_sq_lower (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d) (β : ℝ) :
    gnorm q ^ 2 ≤
      ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 ^ 2 ∂(gauss ι).prod (gauss ι) := by
  have hα := one_le_alpha β
  set α := Real.sqrt (1 + β ^ 2) with hαdef
  let P : MvPolynomial ι ℝ := ∑ l ∈ Finset.range (d + 1), α ^ l • level l q
  have hmean (x : ι → ℝ) : ∫ y, cval β q x y ∂gauss ι = MvPolynomial.eval x P := by
    have h2 := mean_re d q hq _ _ (subst_unit β) x
    refine (integral_congr_ae (Eventually.of_forall fun y => cval_eq_sub β q (x, y))).trans
      (h2.trans ?_)
    rw [Complex.re_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, MvPolynomial.smul_eval]
  have hPnorm : gsq q ≤ gsq P := by
    have h1 : gsq P = ∑ l ∈ Finset.range (d + 1), α ^ l * α ^ l * gsq (level l q) := by
      rw [gsq_eq, ip_sum_left]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [ip_sum_right, Finset.sum_eq_single_of_mem l hl fun m _ hm => by
        rw [ip_smul, ip_comm, ip_smul, ip_level _ _ hm, mul_zero, mul_zero], ip_smul, ip_comm,
        ip_smul, gsq_eq]
      ring
    rw [h1, hermite_norm (ι := ι) d q hq]
    refine Finset.sum_le_sum fun l _ => ?_
    have h2 : 1 ≤ α ^ l := one_le_pow₀ hα
    exact le_mul_of_one_le_left (gsq_level_nonneg l q) (by nlinarith)
  have hf := memLp_cval β q 2 (by simp)
  have hP : MemLp (fun z : (ι → ℝ) × (ι → ℝ) => MvPolynomial.eval z.1 P) 2
      ((gauss ι).prod (gauss ι)) :=
    (gauss_polyMemLp (ι := ι) P 2 (by simp)).comp_measurePreserving measurePreserving_fst
  have hPP : ∫ z : (ι → ℝ) × (ι → ℝ), MvPolynomial.eval z.1 P ^ 2 ∂(gauss ι).prod (gauss ι) =
      gsq P := by
    rw [integral_prod _ hP.integrable_sq]
    simp [gsq]
  have hfP : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2 * MvPolynomial.eval z.1 P)
      ((gauss ι).prod (gauss ι)) := hf.integrable_mul hP
  have hfd : Integrable (fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2 ^ 2 -
      2 * (cval β q z.1 z.2 * MvPolynomial.eval z.1 P)) ((gauss ι).prod (gauss ι)) :=
    hf.integrable_sq.sub (hfP.const_mul 2)
  have hcross : ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 * MvPolynomial.eval z.1 P
      ∂(gauss ι).prod (gauss ι) = gsq P := by
    rw [integral_prod _ hfP]
    simp only [integral_mul_const, hmean, gsq, pow_two]
  have h0 : 0 ≤ ∫ z : (ι → ℝ) × (ι → ℝ), (cval β q z.1 z.2 - MvPolynomial.eval z.1 P) ^ 2
      ∂(gauss ι).prod (gauss ι) := integral_nonneg fun z => sq_nonneg _
  have h1 : ∫ z : (ι → ℝ) × (ι → ℝ), (cval β q z.1 z.2 - MvPolynomial.eval z.1 P) ^ 2
      ∂(gauss ι).prod (gauss ι) =
      ∫ z : (ι → ℝ) × (ι → ℝ), cval β q z.1 z.2 ^ 2 ∂(gauss ι).prod (gauss ι) - gsq P := by
    have e : ∀ z : (ι → ℝ) × (ι → ℝ), (cval β q z.1 z.2 - MvPolynomial.eval z.1 P) ^ 2 =
        cval β q z.1 z.2 ^ 2 - 2 * (cval β q z.1 z.2 * MvPolynomial.eval z.1 P) +
          MvPolynomial.eval z.1 P ^ 2 := fun z => by ring
    simp only [e]
    rw [integral_add hfd hP.integrable_sq,
      integral_sub hf.integrable_sq (hfP.const_mul 2), integral_const_mul,
      hcross, hPP]
    ring
  rw [gnorm_sq]
  exact hPnorm.trans (by linarith)

end norms

theorem swap_law (F : (ι → ℝ) × (ι → ℝ) → ℝ) (hF : Continuous F) :
    ∫ p, F p.swap ∂(gauss ι).prod (gauss ι) = ∫ p, F p ∂(gauss ι).prod (gauss ι) := by
  have h := Measure.measurePreserving_swap (μ := gauss ι) (ν := gauss ι)
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

omit [Fintype ι] in
theorem continuous_cval_sq (β : ℝ) (q : MvPolynomial ι ℝ) :
    Continuous fun z : (ι → ℝ) × (ι → ℝ) => cval β q z.1 z.2 ^ 2 :=
  (continuous_cval_comp β q _ _ continuous_fst continuous_snd).pow 2

/-- Lemma 5.1, norms. -/
theorem cval_norm (d : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ d) (β : ℝ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => cval β q p.2 p.1 ^ 2) ((gauss ι).prod (gauss ι)) ∧
    gnorm q ^ 2 ≤ ∫ p, cval β q p.2 p.1 ^ 2 ∂(gauss ι).prod (gauss ι) ∧
    ∫ p, cval β q p.2 p.1 ^ 2 ∂(gauss ι).prod (gauss ι) ≤ (1 + 2 * β ^ 2) ^ d * gnorm q ^ 2 := by
  classical
  have h := swap_law _ (continuous_cval_sq β q)
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  rw [h]
  refine ⟨?_, cval_sq_lower d q hq β, cval_sq_upper d q hq β⟩
  exact ((memLp_cval β q 2 (by simp)).comp_measurePreserving
    Measure.measurePreserving_swap).integrable_sq

/-- Small values of the substituted polynomial. -/
theorem cval_small (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι]
    (q : MvPolynomial ι ℝ), q.totalDegree ≤ d → q ≠ 0 → ∀ β u : ℝ, 0 ≤ u →
      ((gauss ι).prod (gauss ι)).real {p | |cval β q p.2 p.1| ≤ u * gnorm q} ≤
        K * u ^ (1 / (2 * d : ℝ)) := by
  obtain ⟨K, hK, hmain⟩ := gauss_small_values d hd
  refine ⟨K, hK, fun {ι} _ q hq h0 β u hu => ?_⟩
  classical
  obtain ⟨R, hR, hRe⟩ := exists_joint β q
  have hnorm : gnorm q ≤ gnorm R := by
    have h1 := cval_sq_lower d q hq β
    simp only [← hRe] at h1
    rw [integral_joint R 2, ← gnorm_sq] at h1
    exact (sq_le_sq₀ (gnorm_nonneg _) (gnorm_nonneg _)).1 h1
  have hR0 : R ≠ 0 := by
    rintro rfl
    have h1 := gnorm_pos h0
    have h2 : gnorm (0 : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by simp [gnorm]
    linarith
  have hm : MeasurableSet {x : ι ⊕ ι → ℝ | |MvPolynomial.eval x R| ≤ u * gnorm R} :=
    (isClosed_le (continuous_mvEval R).abs continuous_const).measurableSet
  refine le_trans ?_ (hmain R (hR.trans hq) hR0 u hu)
  have hT := measurePreserving_sumElim.comp
    (Measure.measurePreserving_swap (μ := gauss ι) (ν := gauss ι))
  rw [← hT.measureReal_preimage hm.nullMeasurableSet]
  refine measureReal_mono fun p hp => ?_
  have h1 : |cval β q p.2 p.1| ≤ u * gnorm R :=
    (show |cval β q p.2 p.1| ≤ u * gnorm q from hp).trans (mul_le_mul_of_nonneg_left hnorm hu)
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Prod.fst_swap,
    Prod.snd_swap, hRe] using h1

/-- `(w', X)` and `(w', rot θ (X,Y)).1` have the same law. -/
theorem measurePreserving_endpoint (θ : ℝ) : MeasurePreserving
    (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => (p.1, (rot θ p.2).1))
    (gauss3 ι) ((gauss ι).prod (gauss ι)) :=
  (MeasurePreserving.id (gauss ι)).prod
    (measurePreserving_fst.comp (measurePreserving_rot_gauss θ))

theorem measurePreserving_rot3 (θ : ℝ) : MeasurePreserving
    (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) => (p.1, rot θ p.2)) (gauss3 ι) (gauss3 ι) :=
  (MeasurePreserving.id (gauss ι)).prod (measurePreserving_rot_gauss θ)

/-- Lemma 5.1, smoothing loss. -/
theorem score_loss (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type} [Fintype ι] (q : MvPolynomial ι ℝ), q.totalDegree ≤ d →
    ∀ β θ ℓ : ℝ, 0 < θ → 0 < ℓ →
      0 ≤ score β θ ℓ q ∧ score β θ ℓ q ≤ rate β θ q ∧
      rate β θ q - score β θ ℓ q ≤ K * ℓ ^ (1 / (2 * d : ℝ)) / θ := by
  obtain ⟨K, hK, hmain⟩ := cval_small d hd
  have hcs := cstar_pos
  refine ⟨2 * K / cstar, by positivity, fun {ι} _ q hq β θ ℓ hθ hℓ =>
    ⟨score_nonneg hθ _ _ _, score_le_rate hθ hℓ _ _, ?_⟩⟩
  by_cases h0 : q = 0
  · subst h0
    have h1 : rate β θ (0 : MvPolynomial ι ℝ) = 0 := by simp [rate, cval]
    have h2 := score_nonneg hθ β ℓ (0 : MvPolynomial ι ℝ)
    have h3 : 0 ≤ 2 * K / cstar * ℓ ^ (1 / (2 * d : ℝ)) / θ := by positivity
    linarith
  have hN := gnorm_pos h0
  set N := gnorm q
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {p | |cval β q p.2 p.1| ≤ ℓ * N}
  have hS : MeasurableSet S := (isClosed_le
    (continuous_cval_comp β q _ _ continuous_snd continuous_fst).abs continuous_const).measurableSet
  let e₀ : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) := fun p => (p.1, p.2.1)
  let e₁ : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) := fun p => (p.1, (rot θ p.2).1)
  have he₀ : MeasurePreserving e₀ (gauss3 ι) ((gauss ι).prod (gauss ι)) :=
    (MeasurePreserving.id (gauss ι)).prod measurePreserving_fst
  have he₁ : MeasurePreserving e₁ (gauss3 ι) ((gauss ι).prod (gauss ι)) :=
    measurePreserving_endpoint θ
  have hSm := hmain q hq h0 β ℓ hℓ.le
  have hA := measurableSet_rate β θ q
  set A := {p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) |
      cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0}
  have hint : (gauss3 ι).real A - ∫ p, psi ℓ (cval β q p.2.1 p.1 / N)
      (cval β q (rot θ p.2).1 p.1 / N) ∂gauss3 ι ≤ 2 * (K * ℓ ^ (1 / (2 * d : ℝ))) := by
    have h1 : (gauss3 ι).real (e₀ ⁻¹' S ∪ e₁ ⁻¹' S) ≤ 2 * (K * ℓ ^ (1 / (2 * d : ℝ))) := by
      refine (measureReal_union_le _ _).trans ?_
      rw [he₀.measureReal_preimage hS.nullMeasurableSet,
        he₁.measureReal_preimage hS.nullMeasurableSet]
      linarith
    refine le_trans ?_ h1
    have hU : MeasurableSet (e₀ ⁻¹' S ∪ e₁ ⁻¹' S) :=
      (he₀.measurable hS).union (he₁.measurable hS)
    have hiA : Integrable (A.indicator (1 : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ)) (gauss3 ι) :=
      (integrable_const (1 : ℝ)).indicator hA
    have hiU : Integrable ((e₀ ⁻¹' S ∪ e₁ ⁻¹' S).indicator (1 : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → ℝ)) (gauss3 ι) :=
      (integrable_const (1 : ℝ)).indicator hU
    rw [sub_le_iff_le_add, ← integral_indicator_one hA, ← integral_indicator_one hU,
      ← integral_add hiU (integrable_psi hℓ _ _ _ _)]
    refine integral_mono hiA (hiU.add (integrable_psi hℓ _ _ _ _)) fun p => ?_
    by_cases hp : p ∈ A
    · by_cases hpU : p ∈ e₀ ⁻¹' S ∪ e₁ ⁻¹' S
      · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hpU]
        exact le_add_of_nonneg_right (psi_nonneg _ _ _)
      · rw [Set.mem_union, not_or] at hpU
        have h2 : ℓ * N < |cval β q p.2.1 p.1| := not_le.1 hpU.1
        have h3 : ℓ * N < |cval β q (rot θ p.2).1 p.1| := not_le.1 hpU.2
        have h4 := psi_of_large hℓ (u := cval β q p.2.1 p.1 / N) (v := cval β q (rot θ p.2).1 p.1 / N)
          (by rw [div_mul_div_comm]; exact div_neg_of_neg_of_pos hp (mul_pos hN hN))
          (by rw [abs_div, abs_of_pos hN, le_div_iff₀ hN]; exact h2.le)
          (by rw [abs_div, abs_of_pos hN, le_div_iff₀ hN]; exact h3.le)
        simp only [Set.indicator_of_mem hp, h4, Pi.one_apply]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · simp only [Set.indicator_of_notMem hp]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (psi_nonneg _ _ _)
  rw [rate, score, ← sub_div]
  refine (div_le_div_of_nonneg_right hint (mul_pos hθ hcs).le).trans (le_of_eq ?_)
  field_simp

/-- Lemma 5.1, monotonicity under halving. -/
theorem rate_half (q : MvPolynomial ι ℝ) (β θ : ℝ) (hθ : 0 < θ) :
    rate β θ q ≤ rate β (θ / 2) q := by
  classical
  have hcs := cstar_pos
  by_cases h0 : q = 0
  · subst h0; simp [rate, cval]
  let f : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => cval β q p.2 p.1
  have hf : Continuous f := continuous_cval_comp β q _ _ continuous_snd continuous_fst
  have hnull : ((gauss ι).prod (gauss ι)) {p | f p = 0} = 0 := by
    obtain ⟨R, hR, hRe⟩ := exists_joint β q
    have hR0 : R ≠ 0 := by
      rintro rfl
      have h1 := cval_sq_lower q.totalDegree q le_rfl β
      simp only [← hRe] at h1
      have h2 := gnorm_pos h0
      simp at h1
      linarith
    have hm : MeasurableSet {x : ι ⊕ ι → ℝ | MvPolynomial.eval x R = 0} :=
      (isClosed_eq (continuous_mvEval R) continuous_const).measurableSet
    have hT := measurePreserving_sumElim.comp
      (Measure.measurePreserving_swap (μ := gauss ι) (ν := gauss ι))
    have h1 := gauss_polyNull (ι := ι ⊕ ι) R hR0
    rw [← hT.measure_preimage hm.nullMeasurableSet] at h1
    refine measure_mono_null (fun p hp => ?_) h1
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Prod.fst_swap,
      Prod.snd_swap, hRe] using hp
  let A : ℝ → Set ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) := fun t =>
    {p | cval β q p.2.1 p.1 * cval β q (rot t p.2).1 p.1 < 0}
  let T : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) :=
    fun p => (p.1, rot (θ / 2) p.2)
  have hT : MeasurePreserving T (gauss3 ι) (gauss3 ι) := measurePreserving_rot3 (θ / 2)
  let Z : Set ((ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) := {p | f (p.1, (rot (θ / 2) p.2).1) = 0}
  have hZ : (gauss3 ι) Z = 0 := by
    have hm : MeasurableSet {p | f p = 0} := (isClosed_eq hf continuous_const).measurableSet
    exact ((measurePreserving_endpoint (θ / 2)).measure_preimage hm.nullMeasurableSet).trans hnull
  have hsub : A θ ⊆ (A (θ / 2) ∪ T ⁻¹' A (θ / 2)) ∪ Z := by
    intro p hp
    by_cases hz : p ∈ Z
    · exact Or.inr hz
    left
    have hp' : cval β q p.2.1 p.1 * cval β q (rot θ p.2).1 p.1 < 0 := hp
    have hz' : cval β q (rot (θ / 2) p.2).1 p.1 ≠ 0 := hz
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    have h1 : 0 ≤ cval β q p.2.1 p.1 * cval β q (rot (θ / 2) p.2).1 p.1 := not_lt.1 hno.1
    have h2 : 0 ≤ cval β q (rot (θ / 2) p.2).1 p.1 *
        cval β q (rot (θ / 2) (rot (θ / 2) p.2)).1 p.1 := not_lt.1 hno.2
    rw [rot_rot, add_halves] at h2
    have h3 := mul_nonneg h1 h2
    have h4 : 0 < cval β q (rot (θ / 2) p.2).1 p.1 * cval β q (rot (θ / 2) p.2).1 p.1 :=
      mul_self_pos.2 hz'
    nlinarith [mul_neg_of_neg_of_pos hp' h4]
  have hle : (gauss3 ι).real (A θ) ≤ 2 * (gauss3 ι).real (A (θ / 2)) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have h1 : (gauss3 ι).real Z = 0 := by rw [Measure.real, hZ]; rfl
    rw [h1, add_zero]
    refine (measureReal_union_le _ _).trans ?_
    rw [hT.measureReal_preimage (measurableSet_rate β (θ / 2) q).nullMeasurableSet]
    linarith
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right hle (mul_pos (half_pos hθ) hcs).le
  linarith

end
end Sharp
