import Sharp.Lower.FirstCorr
import Sharp.Lower.WindowAway

/-! §3.5 at a fixed retention probability `κ`, with the rates of the text. The bounds on the upper
limits are written with an additional `ε`, for all large `v`. -/
namespace Sharp
open Finset Filter Polynomial Topology Multiplicity
open scoped BigOperators
noncomputable section

/-- §3.5, part 1, at fixed `κ`. The constant depends on `d`, `h` and `ρ` only. It is
`2 √2` times the constant of `away_core`. -/
theorem away_fixed (d : ℕ) (hd : 1 ≤ d) (h : ℝ[X]) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d)
    (ρ : ℝ) (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ → ℕ} {b : Weights n} {q : Family n},
      Inputs d h b q → ∀ I : Set ℝ, (∀ x ∈ I, ∀ r : ℝ, h.eval r = 0 → ρ ≤ |x - r|) →
        ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ S : Subsets n, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop,
          charge (localized b I) S q (κ, v) ≤ (C * Real.sqrt κ + ε) * Real.sqrt (n v) := by
  obtain ⟨C, hC, hcore⟩ := away_core d hd h hh hdeg ρ hρ
  refine ⟨2 * Real.sqrt 2 * C, by positivity, ?_⟩
  intro n b q hin I hI κ hκ hκ1 S ε hε
  set A := coarseConstant d
  have hA : 0 ≤ A := by linarith [coarseConstant_ge_one hd]
  set D := 1 / κ * (C / (2 * κ) ^ d * Real.sqrt (2 * κ) + 2 * A / κ) + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ := ε / D with hδ
  have hδ0 : 0 < δ := by positivity
  have hinv : Tendsto (fun v => 1 / (n v : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp hin.grows
  filter_upwards [hin.small (min 1 δ) (lt_min one_pos hδ0), hin.grows.eventually_ge_atTop 1,
    hin.approx.eventually_le_const hδ0, hinv.eventually_le_const hδ0] with v v1 v2 v3 v4
  have h4 : ∑ i, (b v i ^ 2) ^ 2 ≤ δ := by
    calc ∑ i, (b v i ^ 2) ^ 2 ≤ ∑ i, δ * b v i ^ 2 := sum_le_sum fun i _ => by
          rw [pow_two (b v i ^ 2)]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have b0 := hin.nonneg v i
          have b1 := (v1 i).trans (min_le_left _ _)
          have b2 := (v1 i).trans (min_le_right _ _)
          nlinarith
      _ = δ := by rw [← mul_sum, hin.unit v, mul_one]
  have hc := hcore κ hκ hκ1 (n v) (b v) (q v) (S v) I δ v2 (hin.cap v) (hin.unit v) h4 v4 hI v3
  unfold Multiplicity.charge localized
  dsimp only
  rw [window_cost _ _ hκ hκ1]
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have e : 1 / κ * (C * (2 * κ + δ / (2 * κ) ^ d) * Real.sqrt (2 * κ) + A * (δ / κ + δ / κ)) =
      2 * C * Real.sqrt (2 * κ) + δ * (D - 1) := by rw [hD]; field_simp; ring
  rw [e]
  have h5 : δ * D = ε := by rw [hδ]; field_simp
  have h6 : Real.sqrt (2 * κ) = Real.sqrt 2 * Real.sqrt κ := Real.sqrt_mul (by norm_num) κ
  rw [h6]
  linarith

/-- §3.5, part 2, at fixed `κ`, with the constant `4`. It suffices that `h'` has no other real zero
near `r`, since then neither has `h`. -/
theorem correlation_fixed {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {b : Weights n} {q : Family n}
    (hin : Inputs d h b q) {r ρ : ℝ} (hρ : 0 < ρ) (hr : h.eval r = 0)
    (h1 : Isolated h.derivative r ρ) {p : Family n} (hp : approximates b p h.derivative)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (U : Subsets n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in atTop, first (localized b (Set.Icc (r - ρ) (r + ρ))) U q p (κ, v) -
      2 * gphi r * weight b U v ≤ (4 * Real.sqrt κ / ρ ^ 2 + ε) * Real.sqrt (n v) := by
  have hh' : h.derivative ≠ 0 := fun h0 => by
    have h2 := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h0)
    rw [h2, eval_C] at hr
    exact hin.nonzero (by rw [h2, hr, C_0])
  obtain ⟨τ, hτ, hcore⟩ := corr_core hρ hκ hκ1 hε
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
  rw [e2, ← mul_sub, mul_comm (4 * Real.sqrt κ / ρ ^ 2 + ε)]
  exact mul_le_mul_of_nonneg_left (by linarith) hn.le

#print axioms away_fixed
#print axioms correlation_fixed
end
end Sharp
