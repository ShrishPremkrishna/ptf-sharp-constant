import Sharp.Lower.PlanarLocal

/-! §6.2. One choice of parameters works for all planar regular polynomials on the cube,
given §3.7 (`OneDim`) and §2.2 (`LargeMean`). -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
noncomputable section

/-! ### Mean and variance on the cube -/

theorem multi_one_fin {n : ℕ} : Multi (1 : MvPolynomial (Fin n) ℝ) := by
  intro k hk i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hk
  have : 0 = k := by by_contra h; simp [h] at hk
  subst this; simp

theorem mean_cube {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (hm : Multi q) :
    mean (fun x => MvPolynomial.eval (coord x) q) = gmean q := by
  have h := cip_multi hm multi_one_fin
  simpa [cip, ip, mean, gmean] using h

theorem variance_cube {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (hm : Multi q) :
    variance (fun x => MvPolynomial.eval (coord x) q) = gvar q := by
  rw [variance_eq, mean_cube q hm]
  unfold gvar
  rw [gsq_eq, ← cip_multi hm hm]
  simp [cip, pow_two]

/-! ### Rescaling -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gram_smul (c : ℝ) (q : MvPolynomial ι ℝ) : gram (c • q) = c ^ 2 • gram q := by
  ext i j
  simp only [gram, Matrix.smul_apply, smul_eq_mul]
  rw [Derivation.map_smul, Derivation.map_smul, ip_smul, ip_comm, ip_smul, ip_comm]; ring

omit [DecidableEq ι] in
theorem planar_smul {δ c : ℝ} {q : MvPolynomial ι ℝ} (h : Planar δ q) : Planar δ (c • q) := by
  unfold Planar at *
  rw [gram_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  simp only [smul_eq_mul]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c ^ 4)
  linarith
end

theorem threshold_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (q : MvPolynomial (Fin n) ℝ) :
    threshold (c • q) = threshold q := by
  funext x
  simp only [threshold, sgn, MvPolynomial.smul_eval, mul_nonneg_iff_of_pos_left hc]

/-! ### The estimate -/

/-- The claim for polynomials of norm one. -/
theorem planar_normalized (d : ℕ) (hd : 1 ≤ d) (hone : OneDim d) (hmean : LargeMean d)
    (ξ β : ℝ) (hξ : 0 < ξ)
    (hβ : ∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d →
      nSum h - ξ ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1) :
    ∃ θ ℓ δ τ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < ℓ ∧ 0 < δ ∧ δ < 1 ∧ 0 < τ ∧ τ < 1 ∧
      ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ), Multi q → q.totalDegree ≤ d → Planar δ q →
        gsq q = 1 → (∀ i, gsq (MvPolynomial.pderiv i q) ≤ τ) →
        AS (threshold q) / (2 * √n) ≤ score β θ ℓ q + 2 * ξ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, hmean⟩ := hmean
  set e := ξ / 4
  have he : 0 < e := by positivity
  set v₀ := min (1 / 2) (e / (C + 1))
  have hv₀ : 0 < v₀ := lt_min (by norm_num) (by positivity)
  have v1 : v₀ ≤ 1 / 2 := min_le_left _ _
  have v2 : v₀ * (C + 1) ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨m, ρ, hρ, hmain⟩ := near_ridge_compact d hd hone ξ β e he hβ
    {c | 1 / 2 ≤ usq (pol d c) ∧ usq (pol d c) ≤ 1} (isCompact_shell d _ _) (fun c hc h => by
      have h1 : (1 / 2 : ℝ) ≤ usq (pol d c) := hc.1
      rw [h] at h1; simp [usq] at h1; norm_num at h1)
  set θ : ℝ := (1 / 2 : ℝ) ^ m
  have hθ : 0 < θ := by positivity
  obtain ⟨K, hK, hloss⟩ := score_loss d hd
  -- the smoothing width
  have hx : (0 : ℝ) < 1 / (2 * d : ℝ) := by positivity
  obtain ⟨ℓ, hℓ1, hℓ⟩ : ∃ ℓ : ℝ, K * ℓ ^ (1 / (2 * d : ℝ)) / θ < e ∧ 0 < ℓ := by
    have h1 : ContinuousAt (fun u : ℝ => u ^ (1 / (2 * d : ℝ))) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hx.le)
    have h2 := (h1.tendsto.const_mul K).div_const θ
    rw [Real.zero_rpow hx.ne', mul_zero, zero_div] at h2
    obtain ⟨ℓ, h3, h4⟩ := (((h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
    exact ⟨ℓ, h3, h4⟩
  set δ := min 1 ρ / (2 * d)
  have hmin : 0 < min 1 ρ := lt_min one_pos hρ
  have hδ : 0 < δ := by positivity
  have d1 : d * δ = min 1 ρ / 2 := by simp only [δ]; field_simp
  have d2 : δ ≤ 1 / 2 := by
    have : 1 * δ ≤ d * δ := mul_le_mul_of_nonneg_right hd' hδ.le
    linarith [min_le_left 1 ρ]
  set τ := min (1 / 2) (ρ ^ 2 * (v₀ / 2))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  refine ⟨θ, ℓ, δ, τ, hθ, pow_le_one₀ (by norm_num) (by norm_num), hℓ, hδ, by linarith, hτ,
    (min_le_left _ _).trans_lt (by norm_num), fun n q hm hq hpl h1 hinf => ?_⟩
  obtain ⟨s0, -, s2⟩ := hloss q hq β θ ℓ hθ hℓ
  have hg : gvar q = 1 - gmean q ^ 2 := by unfold gvar; rw [h1]
  by_cases hv : gvar q < v₀
  · -- small variance
    have h2 := hmean n q hq
    rw [mean_cube q hm, variance_cube q hm] at h2
    have hA : 0 ≤ AS (threshold q) := by
      unfold AS cost influence changes
      exact sum_nonneg fun i _ => expect_nonneg fun x _ => by split <;> norm_num
    have h3 : 1 / 2 * AS (threshold q) ≤ gmean q ^ 2 * AS (threshold q) :=
      mul_le_mul_of_nonneg_right (by linarith) hA
    have h4 : C * gvar q ≤ e := by
      have : C * gvar q ≤ C * v₀ := mul_le_mul_of_nonneg_left hv.le hC
      linarith
    have h5 : C * gvar q * √n ≤ e * √n := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    have h6 : AS (threshold q) / (2 * √n) ≤ e :=
      div_le_of_le_mul₀ (by positivity) he.le (by linarith)
    have : e ≤ 2 * ξ := by simp only [e]; linarith
    linarith
  · have hv := not_lt.1 hv
    have hvp : 0 < gvar q := hv₀.trans_le hv
    have hv1 : gvar q ≤ 1 := by rw [hg]; linarith [sq_nonneg (gmean q)]
    obtain ⟨a, lam, h, ha, -, hh, hlam, herr, hpy, hinf'⟩ :=
      one_direction d δ q hq hδ.le (by linarith) hvp.ne' hpl
    have e1 : gsq (q - ridge a h) ≤ min 1 ρ / 2 := by
      refine herr.trans ?_
      rw [← d1]; exact mul_le_of_le_one_right (by positivity) hv1
    have e0 : 0 ≤ gsq (q - ridge a h) := integral_nonneg fun _ => sq_nonneg _
    have hu : gsq (ridge a h) = usq h := gsq_ridge a ha h
    have hreg : ∀ i, |a i| ≤ ρ := fun i => by
      refine abs_le_of_sq_le_sq ?_ hρ.le
      have k1 := (hinf' i).trans ((hinf i).trans (min_le_right _ _))
      have k2 : v₀ / 2 ≤ lam := by
        have : 1 / 2 * gvar q ≤ (1 - δ) * gvar q := mul_le_mul_of_nonneg_right (by linarith) hvp.le
        linarith
      have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (a i))
      have k4 : v₀ / 2 * a i ^ 2 ≤ v₀ / 2 * ρ ^ 2 := by linarith
      exact le_of_mul_le_mul_left k4 (by positivity)
    have hpol := pol_coeff d h hh
    have h2 := hmain (fun k => h.coeff k) (by
      show 1 / 2 ≤ usq (pol d _) ∧ usq (pol d _) ≤ 1
      rw [hpol, ← hu]
      constructor <;> linarith [min_le_left 1 ρ]) n a q ha hreg hm hq (by
      rw [hpol]; linarith [min_le_right 1 ρ]) m le_rfl
    have h3 : ξ + e + e ≤ 2 * ξ := by simp only [e]; linarith
    linarith

theorem planar_uniform (d : ℕ) (hd : 1 ≤ d) (hone : OneDim d) (hmean : LargeMean d) :
    PlanarUniform d := by
  intro ξ β hξ _ _ hdisp
  obtain ⟨θ, ℓ, δ, τ, h1, h2, h3, h4, h5, h6, h7, h⟩ :=
    planar_normalized d hd hone hmean ξ β hξ hdisp
  refine ⟨θ, ℓ, δ, τ, h1, h2, h3, h4, h5, h6, h7, fun n q hm hq hpl hinf => ?_⟩
  by_cases h0 : q = 0
  · subst h0
    have hA : AS (threshold (0 : MvPolynomial (Fin n) ℝ)) = 0 := by
      simp [AS, cost, influence, changes, threshold]
    have := (score_loss d hd).choose_spec.2 (0 : MvPolynomial (Fin n) ℝ) (by simp) β θ ℓ h1 h3
    rw [hA, zero_div]; linarith [this.1]
  have hN := gnorm_pos h0
  have hN2 : gnorm q ^ 2 = gsq q := gnorm_sq q
  set c := (gnorm q)⁻¹
  have hc : 0 < c := inv_pos.2 hN
  have hc2 : c ^ 2 * gsq q = 1 := by rw [← hN2, ← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
  have h8 := h n (c • q) (fun k hk => hm k (MvPolynomial.support_smul hk))
    ((MvPolynomial.totalDegree_smul_le _ _).trans hq) (planar_smul hpl)
    (by rw [gsq_smul, hc2]) (fun i => by
      rw [Derivation.map_smul, gsq_smul]
      calc c ^ 2 * gsq (MvPolynomial.pderiv i q) ≤ c ^ 2 * (τ * gsq q) :=
            mul_le_mul_of_nonneg_left (hinf i) (sq_nonneg c)
        _ = τ * (c ^ 2 * gsq q) := by ring
        _ = τ := by rw [hc2, mul_one])
  rw [threshold_smul hc, MvPolynomial.smul_eq_C_mul, (score_smul q β θ ℓ c hc).2] at h8
  exact h8

#print axioms planar_uniform
end
end Sharp
