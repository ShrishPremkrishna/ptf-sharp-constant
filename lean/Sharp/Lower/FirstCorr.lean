import Sharp.Lower.WindowCorr
import Sharp.Lower.SignAgree

/-! §3.5, second part: `Multiplicity.FirstCorrelation`. -/
namespace Sharp
open Finset Filter Polynomial Topology Multiplicity
open scoped BigOperators
noncomputable section

theorem abs_sgn (t : ℝ) : |sgn t| = 1 := by unfold sgn; split_ifs <;> simp

theorem window_correlation {t : ℕ} (b : Fin t → ℝ) (I : Set ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (U : Finset (Fin t)) (f e : Cube t → ℝ) : (window b I κ).correlation U f e =
      ∑ T, mask κ T / κ * 𝔼 x, gate b I T x * (f x * e x * ∑ i ∈ U ∩ T, coord x i) := by
  have hw : ∀ i x, (window b I κ).w i x = ∑ T, if i ∈ T then mask κ T / κ * gate b I T x else 0 := by
    intro i x; rw [window, dif_pos ⟨hκ, hκ1⟩]; rfl
  unfold EdgeWeight.correlation
  simp only [hw, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  have e1 : ∀ i ∈ U, (∑ T, if i ∈ T then mask κ T / κ * gate b I T x else 0) * coord x i =
      ∑ T, if i ∈ T then mask κ T / κ * gate b I T x * coord x i else 0 := fun i _ => by
    rw [sum_mul]; exact sum_congr rfl fun T _ => by split_ifs <;> simp
  rw [sum_congr rfl e1, sum_comm, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, ← mul_sum]
  ring

/-- The product of the two sign fields is `sgn(λ-r)` near `r` except on a small set. -/
theorem bad_small {h : ℝ[X]} (hh : h ≠ 0) (hh' : h.derivative ≠ 0) {r ρ : ℝ} (hr : h.eval r = 0)
    (h1 : Isolated h.derivative r ρ) (ε : ℝ) (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (n : ℕ) (b : Fin n → ℝ) (q p : Cube n → ℝ), ∑ i, b i ^ 2 = 1 → (∀ i, |b i| ≤ τ) →
      𝔼 x, (q x - h.eval (clin b x)) ^ 2 ≤ τ →
      𝔼 x, (p x - h.derivative.eval (clin b x)) ^ 2 ≤ τ →
      𝔼 x, (if |clin b x - r| < 2 * ρ ∧ signFn q x * signFn p x ≠ sgn (clin b x - r)
        then (1:ℝ) else 0) ≤ ε := by
  obtain ⟨τ₁, hτ₁, a1⟩ := sign_agree h hh (ε / 4) (by positivity)
  obtain ⟨τ₂, hτ₂, a2⟩ := sign_agree h.derivative hh' (ε / 4) (by positivity)
  obtain ⟨τ₃, hτ₃, a3⟩ := near_point (ε / 4) (by positivity)
  refine ⟨min τ₁ (min τ₂ τ₃), by positivity, fun n b q p hb hs hq hp => ?_⟩
  have t1 : min τ₁ (min τ₂ τ₃) ≤ τ₁ := min_le_left _ _
  have t2 : min τ₁ (min τ₂ τ₃) ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : min τ₁ (min τ₂ τ₃) ≤ τ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have b1 := a1 n b q hb (fun i => (hs i).trans t1) (hq.trans t1)
  have b2 := a2 n b p hb (fun i => (hs i).trans t2) (hp.trans t2)
  have b3 := a3 n b hb (fun i => (hs i).trans t3) r 0 le_rfl
  have hpt : ∀ x, (if |clin b x - r| < 2 * ρ ∧ signFn q x * signFn p x ≠ sgn (clin b x - r)
      then (1:ℝ) else 0) ≤ (if sgn (q x) ≠ sgn (h.eval (clin b x)) then (1:ℝ) else 0) +
        (if sgn (p x) ≠ sgn (h.derivative.eval (clin b x)) then (1:ℝ) else 0) +
        (if |clin b x - r| ≤ 0 then (1:ℝ) else 0) := fun x => by
    by_cases c1 : sgn (q x) ≠ sgn (h.eval (clin b x))
    · rw [if_pos c1]; split_ifs <;> norm_num
    by_cases c2 : sgn (p x) ≠ sgn (h.derivative.eval (clin b x))
    · rw [if_pos c2]; split_ifs <;> norm_num
    by_cases c3 : |clin b x - r| ≤ 0
    · rw [if_pos c3]; split_ifs <;> norm_num
    rw [if_neg, if_neg c1, if_neg c2, if_neg c3]; · norm_num
    rintro ⟨c4, c5⟩
    refine c5 ?_
    unfold signFn
    rw [not_not.1 c1, not_not.1 c2]
    exact sgn_near_root hr h1 c4 fun h0 => c3 (by rw [h0, sub_self, abs_zero])
  refine (expect_le_expect fun x _ => hpt x).trans ?_
  rw [expect_add_distrib, expect_add_distrib]
  linarith

theorem first_correlation : FirstCorrelation := by
  intro n d h b q hin r ρ hρ hr hh' h0 h1 p hp U
  rw [negligible_iff]
  intro ε hε
  have hk : ∀ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ ∧ κ ≤ 1 ∧ 4 * Real.sqrt κ / ρ ^ 2 ≤ ε / 2 := by
    have c1 : Tendsto (fun κ : ℝ => 4 * Real.sqrt κ / ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun κ : ℝ => 4 * Real.sqrt κ / ρ ^ 2 := by fun_prop
      have := hc.tendsto 0
      simp only [Real.sqrt_zero, mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, c1.eventually_le_const (by positivity : 0 < ε / 2),
      (eventually_le_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with κ k1 k2 k3
    exact ⟨k1, k3, k2⟩
  filter_upwards [hk] with κ ⟨hκ, hκ1, hκε⟩
  obtain ⟨τ, hτ, hcore⟩ := corr_core hρ hκ hκ1 (by positivity : 0 < ε / 2)
  obtain ⟨τ', hτ', hbad⟩ := bad_small hin.nonzero hh' hr h1 τ hτ
  filter_upwards [hin.small _ (lt_min hτ hτ'), hin.grows.eventually_ge_atTop 1,
    hin.approx.eventually_le_const hτ', hp.eventually_le_const hτ'] with v v1 v2 v3 v4
  have habs : ∀ i, |b v i| ≤ τ' := fun i => by
    rw [abs_of_nonneg (hin.nonneg v i)]; exact (v1 i).trans (min_le_right _ _)
  have hc := hcore (n v) (b v) (hin.nonneg v) (hin.unit v) (fun i => (v1 i).trans (min_le_left _ _))
    r (U v) (fun x => signFn (q v) x * signFn (p v) x)
    (fun x => by unfold signFn; rw [abs_mul, abs_sgn, abs_sgn, mul_one])
    (hbad (n v) (b v) (q v) (p v) (hin.unit v) habs v3 v4)
  have hn : 0 < Real.sqrt (n v) := Real.sqrt_pos.2 (by exact_mod_cast v2)
  set m := Real.sqrt (n v)
  have e1 : first (localized b (Set.Icc (r - ρ) (r + ρ))) U q p (κ, v) =
      m * ∑ T, mask κ T / κ * 𝔼 x, gate (b v) (Set.Icc (r - ρ) (r + ρ)) T x *
        (signFn (q v) x * signFn (p v) x * ((∑ i ∈ U v ∩ T, coord x i) / m)) := by
    unfold first localized
    dsimp only
    rw [window_correlation _ _ hκ hκ1, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have hm0 : m ≠ 0 := hn.ne'
    have e : 𝔼 x, gate (b v) (Set.Icc (r - ρ) (r + ρ)) T x *
        (signFn (q v) x * signFn (p v) x * ∑ i ∈ U v ∩ T, coord x i) =
        m * 𝔼 x, gate (b v) (Set.Icc (r - ρ) (r + ρ)) T x *
          (signFn (q v) x * signFn (p v) x * ((∑ i ∈ U v ∩ T, coord x i) / m)) := by
      rw [mul_expect]
      exact expect_congr rfl fun x _ => by field_simp
    rw [e]; ring
  have e2 : 2 * gphi r * weight b U v = m * (2 * phi r * ((∑ i ∈ U v, b v i) / m)) := by
    unfold weight
    rw [show gphi r = phi r from rfl]; field_simp
  rw [e1]
  show _ - 2 * gphi r * weight b U v ≤ _
  rw [e2, ← mul_sub, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by linarith) hn.le

#print axioms first_correlation
end
end Sharp
