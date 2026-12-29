import Sharp.Lower.CostCore

/-! §3.3 averaged over restrictions, with explicit errors and no sequences.
`Ω` indexes the restrictions and `p` their weights, of total mass at most one. A conditioning
event is imposed by setting the weights outside it to zero. The dimensions `m ω` may vary. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section

/-- Weighted squared error of the approximation by `h(μ + W)`. -/
def sqErr {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) {m : Ω → ℕ} (q : ∀ ω, Cube (m ω) → ℝ)
    (h : Polynomial ℝ) (μ : Ω → ℝ) (c : ∀ ω, Fin (m ω) → ℝ) : ℝ :=
  ∑ ω, p ω * 𝔼 x, (q ω x - h.eval (μ ω + clin (c ω) x)) ^ 2

/-- Expected cost of the restrictions. -/
def avgCost {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) {m : Ω → ℕ} (q : ∀ ω, Cube (m ω) → ℝ) : ℝ :=
  ∑ ω, p ω * AS (signFn (q ω))

theorem exists_gap {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ s, 0 < f r → δ ≤ f r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, h0, h⟩ := ih
    by_cases ha : 0 < f a
    · refine ⟨min δ (f a), lt_min h0 ha, fun r hr hp => ?_⟩
      rcases mem_insert.1 hr with rfl | hr
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h r hr hp)
    · refine ⟨δ, h0, fun r hr hp => ?_⟩
      rcases mem_insert.1 hr with rfl | hr
      · exact absurd hp ha
      · exact h r hr hp

/-- Distance from the real roots gives distance from all complex roots. -/
theorem far_of_real (h : Polynomial ℝ) (hh : h ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ ∀ μ : ℝ, (∀ r ∈ h.roots, ρ ≤ |μ - r|) → Far h Δ μ := by
  classical
  obtain ⟨δ, h0, hδ⟩ := exists_gap (h.map (algebraMap ℝ ℂ)).roots.toFinset fun r => |r.im|
  refine ⟨min 1 (min ρ δ), lt_min one_pos (lt_min hρ h0), min_le_left _ _, fun μ hμ r hr => ?_⟩
  by_cases him : r.im = 0
  · have hrr : r = ((r.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    have hroot : r.re ∈ h.roots := by
      rw [Polynomial.mem_roots hh, Polynomial.IsRoot]
      have h1 := (Polynomial.mem_roots'.1 hr).2
      rw [Polynomial.IsRoot, hrr, Polynomial.eval_map_algebraMap] at h1
      have h2 : Polynomial.aeval ((r.re : ℝ) : ℂ) h = ((h.eval r.re : ℝ) : ℂ) :=
        Polynomial.aeval_algebraMap_apply ℂ r.re h
      rw [h2] at h1
      exact_mod_cast h1
    have h3 := hμ r.re hroot
    rw [hrr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans h3
  · have h1 := hδ r (Multiset.mem_toFinset.2 hr) (abs_pos.2 him)
    have h2 := Complex.abs_im_le_norm ((μ : ℂ) - r)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h2
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h1.trans h2)

/-- §3.3, first part. Restrictions whose fixed part stays `ρ` away from the real roots. -/
theorem away_cost (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d)
    (ρ : ℝ) (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (m : Ω → ℕ)
      (q : ∀ ω, Cube (m ω) → ℝ) (μ : Ω → ℝ) (c : ∀ ω, Fin (m ω) → ℝ) (w M : ℝ),
      0 < w → (∀ ω, 0 ≤ p ω) → ∑ ω, p ω ≤ 1 → (∀ ω, HasDegree d (q ω)) →
      (∀ ω, p ω ≠ 0 → (m ω : ℝ) ≤ M ∧ ∑ i, c ω i ^ 2 ≤ w ^ 2 ∧ ∀ r ∈ h.roots, ρ ≤ |μ ω - r|) →
      avgCost p q ≤ C * (w ^ 2 + sqErr p q h μ c / w ^ (2 * d)) * √M := by
  obtain ⟨Δ, h0, h1, hfar⟩ := far_of_real h hh hρ
  obtain ⟨C, hC, hcore⟩ := cost_core d hd h hh hdeg
  have hΔ : (1 : ℝ) ≤ 1 / Δ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ h0.le h1
  refine ⟨C / Δ ^ 2, by positivity, fun {Ω} _ p m q μ c w M hw hp hp1 hq hinp => ?_⟩
  have hpt : ∀ ω, p ω * AS (signFn (q ω)) ≤ C / Δ ^ 2 * √M *
      (p ω * w ^ 2 + p ω * (𝔼 x, (q ω x - h.eval (μ ω + clin (c ω) x)) ^ 2) / w ^ (2 * d)) := by
    intro ω
    by_cases h2 : p ω = 0
    · simp [h2]
    obtain ⟨hm, hc, hr⟩ := hinp ω h2
    set Z := 𝔼 x, (q ω x - h.eval (μ ω + clin (c ω) x)) ^ 2
    have hZ : 0 ≤ Z / w ^ (2 * d) := div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have k1 := hcore (m ω) (q ω) (c ω) (μ ω) w Δ (hq ω) hw h0 h1 (hfar _ hr) hc
    have k2 : (w / Δ) ^ 2 + Z / w ^ (2 * d) ≤ 1 / Δ ^ 2 * (w ^ 2 + Z / w ^ (2 * d)) := by
      have := mul_le_mul_of_nonneg_right hΔ hZ
      rw [div_pow, mul_add]
      linarith [show w ^ 2 / Δ ^ 2 = 1 / Δ ^ 2 * w ^ 2 by ring]
    have k3 : AS (signFn (q ω)) ≤ C * (1 / Δ ^ 2 * (w ^ 2 + Z / w ^ (2 * d))) * √M :=
      k1.trans (mul_le_mul (mul_le_mul_of_nonneg_left k2 hC.le) (Real.sqrt_le_sqrt hm)
        (Real.sqrt_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left k3 (hp ω)).trans (le_of_eq (by ring))
  unfold avgCost sqErr
  refine (sum_le_sum fun ω _ => hpt ω).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_div]
  have hs := Real.sqrt_nonneg M
  have k : (∑ ω, p ω) * w ^ 2 ≤ w ^ 2 := mul_le_of_le_one_left (by positivity) hp1
  have hC' : 0 ≤ C / Δ ^ 2 * √M := by positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add_left k _) hC').trans (le_of_eq (by ring))

/-- The fixed part is within `x` of the real part of a complex root. -/
def nearRe (h : Polynomial ℝ) (x μ : ℝ) : Prop :=
  ∃ r ∈ (h.map (algebraMap ℝ ℂ)).roots, |μ - r.re| ≤ x

theorem far_of_not_near {h : Polynomial ℝ} {x μ : ℝ} (hn : ¬ nearRe h x μ) : Far h x μ := by
  intro r hr
  unfold nearRe at hn
  push Not at hn
  have h2 := Complex.abs_re_le_norm ((μ : ℂ) - r)
  simp only [Complex.sub_re, Complex.ofReal_re] at h2
  exact (hn r hr).le.trans h2

open Classical in
/-- §3.3, second part. The fixed part has no concentration near the roots. -/
theorem spread_cost (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0)
    (hdeg : h.natDegree ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
      (m : Ω → ℕ) (q : ∀ ω, Cube (m ω) → ℝ) (μ : Ω → ℝ) (c : ∀ ω, Fin (m ω) → ℝ)
      (w M C₀ η : ℝ), 0 < w → 1 ≤ C₀ → 0 ≤ η → (∀ ω, 0 ≤ p ω) → ∑ ω, p ω ≤ 1 →
      (∀ ω, HasDegree d (q ω)) → (∀ ω, (m ω : ℝ) ≤ M) → (∀ ω, ∑ i, c ω i ^ 2 ≤ w ^ 2) →
      (∀ x : ℝ, 0 < x → x ≤ 1 → ∑ ω, (if nearRe h x (μ ω) then p ω else 0) ≤ C₀ * x + η) →
      avgCost p q ≤ C * (C₀ * w + η + sqErr p q h μ c / w ^ (2 * d)) * √M := by
  obtain ⟨C₁, hC₁, hcore⟩ := cost_core d hd h hh hdeg
  have hA := zero_le_one.trans (coarseConstant_ge_one hd)
  set C := C₁ + coarseConstant d
  have hC : 0 < C := by positivity
  refine ⟨8 * C, by positivity,
    fun {Ω} _ p m q μ c w M C₀ η hw hC₀ hη hp hp1 hq hm hc hnear => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / w)
  have hN' : 1 ≤ 2 ^ N * w := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [div_lt_iff₀ hw] at hN
    exact hN.le.trans (mul_le_mul_of_nonneg_right h1 hw.le)
  let g : ℕ → Ω → Prop := fun l ω => 1 ≤ 2 ^ l * w ∨ nearRe h (2 ^ l * w) (μ ω)
  let Z : Ω → ℝ := fun ω => (𝔼 x, (q ω x - h.eval (μ ω + clin (c ω) x)) ^ 2) / w ^ (2 * d)
  have hZ : ∀ ω, 0 ≤ Z ω := fun ω => div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hs := Real.sqrt_nonneg M
  -- one restriction, by the first dyadic scale that reaches a root
  have hpt : ∀ ω, AS (signFn (q ω)) ≤
      C * (∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l * (if g l ω then 1 else 0) + Z ω) * √M := by
    intro ω
    have hex : ∃ l, g l ω := ⟨N, Or.inl hN'⟩
    set l := Nat.find hex
    have hl : g l ω := Nat.find_spec hex
    have hlN : l ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' hex (Or.inl hN')))
    have k1 : 4 * (1 / 4 : ℝ) ^ l ≤
        ∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l * (if g l ω then 1 else 0) := by
      have := single_le_sum (f := fun l => 4 * (1 / 4 : ℝ) ^ l * (if g l ω then 1 else 0))
        (fun l _ => by positivity) hlN
      simpa only [if_pos hl, mul_one] using this
    have hmM := Real.sqrt_le_sqrt (hm ω)
    have k2 : AS (signFn (q ω)) ≤ C * (4 * (1 / 4 : ℝ) ^ l + Z ω) * √M := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · rw [h0, pow_zero, mul_one]
        refine ((hq ω).as_le hd).trans (mul_le_mul ?_ hmM (Real.sqrt_nonneg _)
          (mul_nonneg hC.le (by linarith [hZ ω])))
        have := mul_nonneg hC.le (hZ ω)
        simp only [C] at *; linarith
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have hno : ¬ g k ω := Nat.find_min hex (by omega)
        simp only [g, not_or, not_le] at hno
        have k3 := hcore (m ω) (q ω) (c ω) (μ ω) w (2 ^ k * w) (hq ω) hw (by positivity) hno.1.le
          (far_of_not_near hno.2) (hc ω)
        have e : (w / (2 ^ k * w)) ^ 2 = 4 * (1 / 4 : ℝ) ^ l := by
          have e1 : w / (2 ^ k * w) = (1 / 2) ^ k := by rw [one_div, inv_pow]; field_simp
          have e2 : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4) ^ k := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [e1, e2, hk, Nat.succ_eq_add_one, pow_succ (1 / 4 : ℝ) k]; ring
        rw [e] at k3
        refine k3.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by simp only [C]; linarith)
          (add_nonneg (by positivity) (hZ ω))) hmM (Real.sqrt_nonneg _)
          (mul_nonneg hC.le (add_nonneg (by positivity) (hZ ω))))
    exact k2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left k1 _) hC.le) hs)
  -- the probability of each scale
  have hprob : ∀ l, ∑ ω, p ω * (if g l ω then 1 else 0) ≤ C₀ * (2 ^ l * w) + η := by
    intro l
    have hx : 0 < 2 ^ l * w := by positivity
    rcases le_total 1 (2 ^ l * w) with h1 | h1
    · refine (sum_le_sum fun ω _ => mul_le_of_le_one_right (hp ω) (by split_ifs <;> norm_num)).trans
        (hp1.trans ?_)
      have := one_le_mul_of_one_le_of_one_le hC₀ h1
      linarith
    · rcases h1.eq_or_lt with h2 | h2
      · refine (sum_le_sum fun ω _ => mul_le_of_le_one_right (hp ω)
          (by split_ifs <;> norm_num)).trans (hp1.trans ?_)
        rw [h2]; linarith
      · refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (hnear _ hx h1)
        simp only [g, not_le.2 h2, false_or, mul_ite, mul_one, mul_zero]
  have hgeo : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → ∑ l ∈ range (N + 1), r ^ l ≤ 2 := by
    intro r h0 h1
    calc ∑ l ∈ range (N + 1), r ^ l ≤ ∑ l ∈ range (N + 1), (1 / 2 : ℝ) ^ l :=
          sum_le_sum fun l _ => pow_le_pow_left₀ h0 h1 l
      _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          have : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]; linarith
  have hsum : ∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l * (C₀ * (2 ^ l * w) + η) ≤
      8 * (C₀ * w + η) := by
    have e : ∀ l : ℕ, 4 * (1 / 4 : ℝ) ^ l * (C₀ * (2 ^ l * w) + η) =
        4 * C₀ * w * (1 / 2) ^ l + 4 * η * (1 / 4) ^ l := fun l => by
      have : (1 / 4 : ℝ) ^ l * 2 ^ l = (1 / 2) ^ l := by rw [← mul_pow]; norm_num
      rw [← this]; ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have k1 := mul_le_mul_of_nonneg_left (hgeo (1 / 2) (by norm_num) le_rfl)
      (by positivity : 0 ≤ 4 * C₀ * w)
    have k2 := mul_le_mul_of_nonneg_left (hgeo (1 / 4) (by norm_num) (by norm_num))
      (by positivity : 0 ≤ 4 * η)
    linarith
  have hfin : avgCost p q ≤ C * √M * (∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l *
      (∑ ω, p ω * (if g l ω then 1 else 0)) + ∑ ω, p ω * Z ω) := by
    unfold avgCost
    refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hp ω)).trans (le_of_eq ?_)
    have e : ∀ ω, p ω * (C * (∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l *
        (if g l ω then 1 else 0) + Z ω) * √M) = C * √M * (∑ l ∈ range (N + 1),
        4 * (1 / 4 : ℝ) ^ l * (p ω * (if g l ω then 1 else 0)) + p ω * Z ω) := fun ω => by
      have : ∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l * (p ω * (if g l ω then 1 else 0)) =
          p ω * ∑ l ∈ range (N + 1), 4 * (1 / 4 : ℝ) ^ l * (if g l ω then 1 else 0) := by
        rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
      rw [this]; ring
    simp_rw [e]
    rw [← mul_sum, sum_add_distrib, sum_comm]
    simp_rw [← mul_sum]
  have hZs : ∑ ω, p ω * Z ω = sqErr p q h μ c / w ^ (2 * d) := by
    unfold sqErr; rw [sum_div]
    exact sum_congr rfl fun ω _ => by simp only [Z]; ring
  have hE : 0 ≤ sqErr p q h μ c / w ^ (2 * d) := by
    rw [← hZs]; exact sum_nonneg fun ω _ => mul_nonneg (hp ω) (hZ ω)
  refine hfin.trans ?_
  rw [hZs]
  have k1 := (sum_le_sum fun l (_ : l ∈ range (N + 1)) => mul_le_mul_of_nonneg_left (hprob l)
    (by positivity : (0 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ l)).trans hsum
  have k2 := mul_le_mul_of_nonneg_left (add_le_add_left k1 (sqErr p q h μ c / w ^ (2 * d)))
    (by positivity : 0 ≤ C * √M)
  refine k2.trans ?_
  have : 0 ≤ C * √M * (7 * (sqErr p q h μ c / w ^ (2 * d))) := by positivity
  linarith

#print axioms away_cost
#print axioms spread_cost
end
end Sharp
