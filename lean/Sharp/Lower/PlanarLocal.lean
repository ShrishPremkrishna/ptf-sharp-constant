import Sharp.Lower.PlanarStatements
import Sharp.Lower.RateStable
import Sharp.Lower.PolySpace
import Sharp.Lower.Ridge
import Sharp.Arc.RateLine

/-! §6.2, second step. The bound near one fixed univariate polynomial. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
noncomputable section

/-- The conclusion for all polynomials close to a ridge polynomial with coefficients in `S`. -/
def NearRidge (d : ℕ) (β e : ℝ) (S : Set (Fin (d + 1) → ℝ)) : Prop :=
  ∃ (m : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ c ∈ S, ∀ (n : ℕ) (a : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ),
    ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ ρ) → Multi q → q.totalDegree ≤ d →
    gsq (q - ridge a (pol d c)) ≤ ρ → ∀ k ≥ m,
      AS (threshold q) / (2 * √n) ≤ rate β ((1 / 2 : ℝ) ^ k) q + e

theorem gsq_tri {ι : Type} [Fintype ι] [DecidableEq ι] (p q r : MvPolynomial ι ℝ) :
    gsq (p - r) ≤ 2 * gsq (p - q) + 2 * gsq (q - r) := by
  have h1 := integrable_eval_sq (p - q)
  have h2 := integrable_eval_sq (q - r)
  unfold gsq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono (integrable_eval_sq (p - r)) ((h1.const_mul 2).add (h2.const_mul 2))
    fun x => ?_
  simp only [map_sub]
  nlinarith [sq_nonneg ((MvPolynomial.eval x p - MvPolynomial.eval x q) -
    (MvPolynomial.eval x q - MvPolynomial.eval x r))]

theorem ridge_sub {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (g h : Polynomial ℝ) :
    ridge a g - ridge a h = ridge a (g - h) := by unfold ridge; rw [map_sub]

/-- An angle and a tolerance at which the rate is nearly the limiting value. -/
theorem rate_near (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (h : Polynomial ℝ) (hh : h ≠ 0)
    (hdeg : h.natDegree ≤ d) (e : ℝ) (he : 0 < e) : ∃ (m : ℕ) (ρ : ℝ), 0 < ρ ∧
    ∀ (n : ℕ) (a : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ), ∑ i, a i ^ 2 = 1 →
      q.totalDegree ≤ d → gsq (q - ridge a h) ≤ ρ → ∀ k ≥ m,
      ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1 ≤ rate β ((1 / 2 : ℝ) ^ k) q + e := by
  set Z := ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1
  have hcs := cstar_pos
  -- the angle
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun m => Set.mem_Ioi.2 (by positivity)⟩
  have hlim := (rate_limit (ι := Fin 1) h hh β (fun _ => 1) (by simp)).comp hpow
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds (show Z - e / 3 < Z by linarith))).exists
  simp only [Function.comp_apply] at hm
  set θ : ℝ := (1 / 2 : ℝ) ^ m
  have hθ : 0 < θ := by positivity
  -- the smallness parameter
  obtain ⟨K, hK, hst⟩ := rate_stable d hd
  have hG := usq_pos hh
  have hx : (0 : ℝ) < 1 / (2 * d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hcont : Tendsto (fun u : ℝ => 2 * (K * u ^ (1 / (2 * d : ℝ))) / (θ * cstar)) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 : ContinuousAt (fun u : ℝ => u ^ (1 / (2 * d : ℝ))) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hx.le)
    have h2 := ((h1.tendsto.const_mul K).const_mul 2).div_const (θ * cstar)
    rw [Real.zero_rpow hx.ne', mul_zero, mul_zero, zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu⟩ := ((hcont.eventually (gt_mem_nhds (show 0 < e / 3 by positivity))).and
    self_mem_nhdsWithin).exists
  have hu : 0 < u := hu
  set B := 2 * ((1 + 2 * β ^ 2) ^ d / (u ^ 2 * usq h)) / (θ * cstar)
  have hB : 0 < B := by positivity
  refine ⟨m, e / 3 / B, by positivity, fun n a q ha hq hρ k hk => ?_⟩
  have hgr : gnorm (ridge a h) ^ 2 = usq h := by
    rw [gnorm_sq]; exact gsq_ridge a ha h
  have hr0 : ridge a h ≠ 0 := by
    intro h0; rw [h0] at hgr; simp [gnorm] at hgr; linarith
  have h1 := hst q (ridge a h) hq ((ridge_degree a h).trans hdeg) hr0 β θ u hθ hu
  have h2 : gnorm (q - ridge a h) ^ 2 = gsq (q - ridge a h) := gnorm_sq _
  have h3 : 2 * (K * u ^ (1 / (2 * d : ℝ)) + (1 + 2 * β ^ 2) ^ d * gnorm (q - ridge a h) ^ 2 /
      (u * gnorm (ridge a h)) ^ 2) / (θ * cstar) =
      2 * (K * u ^ (1 / (2 * d : ℝ))) / (θ * cstar) + B * gsq (q - ridge a h) := by
    rw [mul_pow, hgr, h2]; simp only [B]; ring
  have h4 : B * gsq (q - ridge a h) ≤ e / 3 := by
    rw [mul_comm]; exact (le_div_iff₀ hB).1 hρ
  have h5 : rate β θ (ridge a h) = rate β θ (ridge (fun _ : Fin 1 => 1) h) := by
    rw [rate_ridge h β θ a ha, rate_ridge h β θ _ (by simp)]
  have h6 := rate_dyadic q β hk
  rw [h3, h5] at h1
  linarith

theorem near_ridge_local (d : ℕ) (hd : 1 ≤ d) (hone : OneDim d) (ξ β e : ℝ) (he : 0 < e)
    (c₀ : Fin (d + 1) → ℝ) (hc : pol d c₀ ≠ 0)
    (hξ : nSum (pol d c₀) - ξ ≤ ∫ y, zSum (displaced (pol d c₀) β y) ∂gaussianReal 0 1) :
    ∃ U ∈ 𝓝 c₀, NearRidge d β (ξ + e) U := by
  set h := pol d c₀
  obtain ⟨m, ρ₁, hρ₁, hrate⟩ := rate_near d hd β h hc (pol_degree d c₀) (e / 2) (by positivity)
  obtain ⟨τ, hτ, hdim⟩ := hone h hc (pol_degree d c₀) e he
  obtain ⟨K, hK, htr⟩ := ridge_transfer d
  have hG := usq_nonneg h
  set ρ := min 1 (min (ρ₁ / 4) (τ / (8 + K * usq h)))
  have hden : 1 ≤ 8 + K * usq h := by have := mul_nonneg hK hG; linarith
  have hden0 : 0 < 8 + K * usq h := by linarith
  have hρ : 0 < ρ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have r1 : ρ ≤ 1 := min_le_left _ _
  have r2 : ρ ≤ ρ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ * (8 + K * usq h) ≤ τ :=
    (le_div_iff₀ hden0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have r4 : ρ ≤ τ := (le_mul_of_one_le_right hρ.le hden).trans r3
  refine ⟨{c | usq (pol d (c - c₀)) < ρ}, ?_, m, ρ, hρ, ?_⟩
  · have hcon : Continuous fun c : Fin (d + 1) → ℝ => usq (pol d (c - c₀)) :=
      (continuous_usq d).comp (continuous_id.sub continuous_const)
    refine hcon.continuousAt.eventually_lt continuousAt_const ?_
    simp only [sub_self]
    have : usq (pol d (0 : Fin (d + 1) → ℝ)) = 0 := by simp [usq, pol]
    rw [this]; exact hρ
  · intro c hcU n a q ha hreg hm hq hclose k hk
    have hcU : usq (pol d (c - c₀)) < ρ := hcU
    have h1 : gsq (q - ridge a h) ≤ 4 * ρ := by
      have h2 := gsq_tri q (ridge a (pol d c)) (ridge a h)
      rw [ridge_sub, pol_sub, gsq_ridge a ha] at h2
      have h3 : ∫ t, (pol d (c - c₀)).eval t ^ 2 ∂gaussianReal 0 1 < ρ := hcU
      linarith
    have h2 := hrate n a q ha hq (h1.trans (by linarith)) k hk
    have h3 := htr n a ρ h q hρ.le r1 ha hreg (pol_degree d c₀) hm hq
    have h4 : K * ρ ^ 2 * usq h ≤ K * usq h * ρ := by
      have : K * usq h * (ρ * ρ) ≤ K * usq h * (ρ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1 hρ.le) (mul_nonneg hK hG)
      linarith
    have h5 := hdim n a q ha (fun i => (hreg i).trans r4) hq (h3.trans (by
      have : K * ρ ^ 2 * ∫ t, h.eval t ^ 2 ∂gaussianReal 0 1 ≤ K * usq h * ρ := h4
      linarith))
    have hN : 0 ≤ nSum h := Multiset.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
      exact gaussianPDFReal_nonneg 0 1 x
    have h6 : AS (threshold q) / (2 * √n) ≤ nSum h + e / 2 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (h5.trans (le_of_eq (by ring)))
    linarith

/-- One choice works for a whole compact set of polynomials. -/
theorem near_ridge_compact (d : ℕ) (hd : 1 ≤ d) (hone : OneDim d) (ξ β e : ℝ) (he : 0 < e)
    (hξ : ∀ h : Polynomial ℝ, h ≠ 0 → h.natDegree ≤ d →
      nSum h - ξ ≤ ∫ y, zSum (displaced h β y) ∂gaussianReal 0 1)
    (S : Set (Fin (d + 1) → ℝ)) (hS : IsCompact S) (h0 : ∀ c ∈ S, pol d c ≠ 0) :
    NearRidge d β (ξ + e) S := by
  refine hS.induction_on (p := NearRidge d β (ξ + e)) ?_ ?_ ?_ ?_
  · exact ⟨0, 1, one_pos, fun c hc => absurd hc (Set.notMem_empty c)⟩
  · rintro s t hst ⟨m, ρ, hρ, h⟩
    exact ⟨m, ρ, hρ, fun c hc => h c (hst hc)⟩
  · rintro s t ⟨m, ρ, hρ, h⟩ ⟨m', ρ', hρ', h'⟩
    refine ⟨max m m', min ρ ρ', lt_min hρ hρ', ?_⟩
    rintro c (hc | hc) n a q ha hreg hm hq hcl k hk
    · exact h c hc n a q ha (fun i => (hreg i).trans (min_le_left _ _)) hm hq
        (hcl.trans (min_le_left _ _)) k (le_of_max_le_left hk)
    · exact h' c hc n a q ha (fun i => (hreg i).trans (min_le_right _ _)) hm hq
        (hcl.trans (min_le_right _ _)) k (le_of_max_le_right hk)
  · intro c hc
    obtain ⟨U, hU, h⟩ := near_ridge_local d hd hone ξ β e he c (h0 c hc)
      (hξ _ (h0 c hc) (pol_degree d c))
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩

end
end Sharp
