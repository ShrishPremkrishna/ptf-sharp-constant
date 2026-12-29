import Sharp.Lower.WindowMask
import Sharp.Lower.NearRoots
import Sharp.Lower.FreePart
import Sharp.Multiplicity.Window

/-! §3.5, first part: `Multiplicity.Away`. Windows away from the real roots of `h` cost little. -/
namespace Sharp
open Finset Filter Polynomial Topology Multiplicity
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Chebyshev for a sum of weights over a random mask. -/
theorem mask_tail {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hs : 0 < ∑ i, c i) :
    ∑ T : Finset (Fin n), mask κ T * (if 2 * κ * ∑ i, c i < ∑ i ∈ T, c i then 1 else 0) ≤
      (∑ i, c i ^ 2) / (κ * (∑ i, c i) ^ 2) := by
  set s := ∑ i, c i with hsdef
  have h1 := mask_square hκ.le c hc
  have h2 := mask_linear κ c
  have h3 := mask_total n κ
  rw [← hsdef] at h1 h2
  have hpt : ∀ T : Finset (Fin n), mask κ T * (if 2 * κ * s < ∑ i ∈ T, c i then (1:ℝ) else 0) ≤
      1 / (κ * s) ^ 2 * (mask κ T * (∑ i ∈ T, c i) ^ 2 - 2 * (κ * s) * (mask κ T * ∑ i ∈ T, c i) +
        (κ * s) ^ 2 * mask κ T) := fun T => by
    have hm := mask_nonneg hκ.le hκ1 T
    have e : mask κ T * (∑ i ∈ T, c i) ^ 2 - 2 * (κ * s) * (mask κ T * ∑ i ∈ T, c i) +
        (κ * s) ^ 2 * mask κ T = mask κ T * (∑ i ∈ T, c i - κ * s) ^ 2 := by ring
    rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hm
    split_ifs with h
    · rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · positivity
  refine (sum_le_sum fun T _ => hpt T).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h2, h3]
  have h4 : ∑ T : Finset (Fin n), mask κ T * (∑ i ∈ T, c i) ^ 2 - 2 * (κ * s) * (κ * s) +
      (κ * s) ^ 2 * 1 ≤ κ * ∑ i, c i ^ 2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem sum_freeInc (T : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ j, f (freeInc T j) = ∑ i ∈ T, f i := by
  rw [← sum_coe_sort T]
  exact Equiv.sum_comp T.equivFin.symm (fun i : T => f i)

theorem clin_fill_fixed (b : Fin n → ℝ) (T : Finset (Fin n)) (z : Cube n) (y : Cube T.card) :
    clin b (fill T z y) = fixedSum b T z + clin (fun j => b (freeInc T j)) y := by
  have h1 : clin (fun j => b (freeInc T j)) y = ∑ i ∈ T, b i * coord (fill T z y) i := by
    rw [← sum_freeInc]
    unfold clin lin
    refine sum_congr rfl fun j _ => ?_
    congr 1
    simp [coord, fill, freeInc]
  rw [h1]
  unfold clin lin fixedSum
  rw [← sum_compl_add_sum T]
  congr 1
  exact sum_congr rfl fun i hi => by simp [coord, fill, mem_compl.1 hi]

theorem expect_fill_cube (T : Finset (Fin n)) (F : Cube n → ℝ) :
    𝔼 z, 𝔼 y, F (fill T z y) = 𝔼 x, F x := by
  rw [← expect_splice T F]
  exact expect_congr rfl fun z _ => mean_restrict T z F

/-- The estimate before taking limits. -/
theorem away_core (d : ℕ) (hd : 1 ≤ d) (h : ℝ[X]) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d)
    (ρ : ℝ) (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ 1 → ∀ (n : ℕ) (b : Fin n → ℝ)
      (q : Cube n → ℝ) (S : Finset (Fin n)) (I : Set ℝ) (δ : ℝ), 0 < n → HasDegree d q →
      ∑ i, b i ^ 2 = 1 → ∑ i, (b i ^ 2) ^ 2 ≤ δ → 1 / (n : ℝ) ≤ δ →
      (∀ x ∈ I, ∀ r : ℝ, h.eval r = 0 → ρ ≤ |x - r|) →
      𝔼 x, (q x - h.eval (clin b x)) ^ 2 ≤ δ →
      ∑ T, mask κ T / κ * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ≤
        1 / κ * (C * (2 * κ + δ / (2 * κ) ^ d) * Real.sqrt (2 * κ) +
          coarseConstant d * (δ / κ + δ / κ)) * Real.sqrt n := by
  classical
  obtain ⟨C, hC, hmain⟩ := away_cost d hd h hh hdeg ρ hρ
  refine ⟨C, hC, fun κ hκ hκ1 n b q S I δ hn hq hb hb4 hδn hI herr => ?_⟩
  set A := coarseConstant d
  have hA : 0 ≤ A := by linarith [coarseConstant_ge_one hd]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm := mask_nonneg (n := n) hκ.le hκ1
  let typ : Finset (Fin n) → Prop := fun T => (T.card : ℝ) ≤ 2 * κ * n ∧ ∑ i ∈ T, b i ^ 2 ≤ 2 * κ
  set N : ℝ := (Fintype.card (Cube n) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let p : Finset (Fin n) × Cube n → ℝ := fun ω =>
    if typ ω.1 then mask κ ω.1 * gate b I ω.1 ω.2 / N else 0
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => by
    simp only [p]; split_ifs
    · exact div_nonneg (mul_nonneg (hm _) (gate_mem b I _ _).1) hN0.le
    · exact le_rfl
  have hple : ∀ ω, p ω ≤ mask κ ω.1 / N := fun ω => by
    simp only [p]; split_ifs
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hm _) (gate_mem b I _ _).2) hN0.le
    · exact div_nonneg (hm _) hN0.le
  have hexp : ∀ F : Finset (Fin n) → Cube n → ℝ,
      ∑ ω : Finset (Fin n) × Cube n, mask κ ω.1 / N * F ω.1 ω.2 = ∑ T, mask κ T * 𝔼 z, F T z := by
    intro F
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    rw [Fintype.expect_eq_sum_div_card, ← mul_sum]; ring
  have hp1 : ∑ ω, p ω ≤ 1 := by
    refine (sum_le_sum fun ω _ => hple ω).trans (le_of_eq ?_)
    have := hexp fun _ _ => 1
    simp only [mul_one, Fintype.expect_const, mask_total] at this
    exact this
  have hw : 0 < Real.sqrt (2 * κ) := Real.sqrt_pos.2 (by positivity)
  have hw2 : Real.sqrt (2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hav := hmain p (fun ω => ω.1.card) (fun ω => restrict ω.1 ω.2 q)
    (fun ω => fixedSum b ω.1 ω.2) (fun ω j => b (freeInc ω.1 j)) (Real.sqrt (2 * κ)) (2 * κ * n)
    hw hp0 hp1 (fun ω => hq.restrict ω.1 ω.2) fun ω hω => by
      have ht : typ ω.1 := by
        by_contra hc; exact hω (by simp only [p]; rw [if_neg hc])
      refine ⟨ht.1, ?_, fun r hr => ?_⟩
      · rw [hw2, sum_freeInc ω.1 fun i => b i ^ 2]; exact ht.2
      · refine hI _ ?_ r ((mem_roots hh).1 hr)
        by_contra hc
        refine hω ?_
        simp only [p]
        rw [if_pos ht, show gate b I ω.1 ω.2 = 0 from Set.indicator_of_notMem hc _]; simp
  have hsq : sqErr p (fun ω => restrict ω.1 ω.2 q) h (fun ω => fixedSum b ω.1 ω.2)
      (fun ω j => b (freeInc ω.1 j)) ≤ δ := by
    refine le_trans ?_ herr
    unfold sqErr
    calc _ ≤ ∑ ω : Finset (Fin n) × Cube n, mask κ ω.1 / N *
          𝔼 y, (q (fill ω.1 ω.2 y) - h.eval (clin b (fill ω.1 ω.2 y))) ^ 2 := by
          refine sum_le_sum fun ω _ => ?_
          refine mul_le_mul (hple ω) (le_of_eq ?_) (expect_nonneg fun _ _ => sq_nonneg _)
            (div_nonneg (hm _) hN0.le)
          exact expect_congr rfl fun y _ => by rw [clin_fill_fixed]; rfl
      _ = _ := by
          rw [hexp fun T z => 𝔼 y, (q (fill T z y) - h.eval (clin b (fill T z y))) ^ 2]
          have e : ∀ T : Finset (Fin n),
              𝔼 z, 𝔼 y, (q (fill T z y) - h.eval (clin b (fill T z y))) ^ 2 =
                𝔼 x, (q x - h.eval (clin b x)) ^ 2 := fun T =>
            expect_fill_cube T fun x => (q x - h.eval (clin b x)) ^ 2
          simp only [e]
          rw [← sum_mul, mask_total, one_mul]
  -- atypical masks
  have tail1 := mask_tail hκ hκ1 (fun _ : Fin n => (1:ℝ)) (fun _ => zero_le_one)
    (by simpa using hn)
  have tail2 := mask_tail hκ hκ1 (fun i => b i ^ 2) (fun i => sq_nonneg _) (by rw [hb]; norm_num)
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at tail1
  rw [hb] at tail2
  simp only [mul_one, one_pow] at tail2
  have tail1' : (n : ℝ) / (κ * (n : ℝ) ^ 2) ≤ δ / κ := by
    rw [show (n : ℝ) / (κ * (n : ℝ) ^ 2) = 1 / n / κ by field_simp]
    exact div_le_div_of_nonneg_right hδn hκ.le
  have tail2' : (∑ i, (b i ^ 2) ^ 2) / κ ≤ δ / κ := div_le_div_of_nonneg_right hb4 hκ.le
  -- each mask
  have hcost : ∀ T z, 0 ≤ gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ∧
      gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ≤
        gate b I T z * AS (signFn (restrict T z q)) := fun T z => by
    have g0 := (gate_mem b I T z).1
    refine ⟨mul_nonneg g0 (sum_nonneg fun i _ => influence_nonneg _ i),
      mul_le_mul_of_nonneg_left ?_ g0⟩
    have : AS (signFn (restrict T z q)) = AS (slice T z (signFn q)) := by rw [as_slice]; rfl
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => influence_nonneg _ i
  have hAS : ∀ T z, AS (signFn (restrict T z q)) ≤ A * Real.sqrt n := fun T z => by
    refine ((hq.restrict T z).as_le hd).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact Real.sqrt_le_sqrt (by exact_mod_cast (card_le_univ T).trans (by simp))
  have hT : ∀ T, mask κ T * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ≤
      ∑ z, p (T, z) * AS (signFn (restrict T z q)) + A * Real.sqrt n *
        (mask κ T * (if 2 * κ * n < T.card then 1 else 0) +
         mask κ T * (if 2 * κ < ∑ i ∈ T, b i ^ 2 then 1 else 0)) := fun T => by
    have hAn : 0 ≤ A * Real.sqrt n := by positivity
    have n1 : 0 ≤ mask κ T * (if 2 * κ * n < T.card then (1:ℝ) else 0) :=
      mul_nonneg (hm T) (by split_ifs <;> norm_num)
    have n2 : 0 ≤ mask κ T * (if 2 * κ < ∑ i ∈ T, b i ^ 2 then (1:ℝ) else 0) :=
      mul_nonneg (hm T) (by split_ifs <;> norm_num)
    by_cases ht : typ T
    · have : mask κ T * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ≤
          ∑ z, p (T, z) * AS (signFn (restrict T z q)) := by
        rw [Fintype.expect_eq_sum_div_card, ← hN, mul_div_assoc', mul_sum, sum_div]
        refine sum_le_sum fun z _ => ?_
        simp only [p]
        rw [if_pos ht]
        have := mul_le_mul_of_nonneg_left (hcost T z).2 (div_nonneg (hm T) hN0.le)
        calc _ = mask κ T / N * (gate b I T z * cost (S ∩ T) (slice T z (signFn q))) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have := mul_nonneg hAn (add_nonneg n1 n2)
      linarith
    · have h0 : ∑ z, p (T, z) * AS (signFn (restrict T z q)) = 0 :=
        sum_eq_zero fun z _ => by simp only [p]; rw [if_neg ht, zero_mul]
      rw [h0, zero_add]
      have h1 : mask κ T * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) ≤
          A * Real.sqrt n * mask κ T := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hm T)
        refine expect_le univ_nonempty fun z _ => (hcost T z).2.trans ?_
        exact (mul_le_of_le_one_left (as_nonneg _) (gate_mem b I T z).2).trans (hAS T z)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hAn)
      rcases not_and_or.1 ht with h2 | h2
      · rw [if_pos (not_le.1 h2)] at n1 ⊢; linarith
      · rw [if_pos (not_le.1 h2)] at n2 ⊢; linarith
  have hall := sum_le_sum fun T (_ : T ∈ (univ : Finset (Finset (Fin n)))) => hT T
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at hall
  have hfirst : ∑ T, ∑ z, p (T, z) * AS (signFn (restrict T z q)) ≤
      C * (2 * κ + δ / (2 * κ) ^ d) * (Real.sqrt (2 * κ) * Real.sqrt n) := by
    have e : ∑ T, ∑ z, p (T, z) * AS (signFn (restrict T z q)) =
        avgCost p (fun ω => restrict ω.1 ω.2 q) := by
      unfold avgCost; rw [Fintype.sum_prod_type]
    rw [e, ← Real.sqrt_mul (by positivity)]
    refine hav.trans ?_
    rw [hw2, pow_mul, hw2]
    gcongr
  have hsum : ∑ T, mask κ T / κ * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) =
      1 / κ * ∑ T, mask κ T * 𝔼 z, gate b I T z * cost (S ∩ T) (slice T z (signFn q)) := by
    rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
  rw [hsum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlast : A * Real.sqrt n * (∑ T : Finset (Fin n), mask κ T *
      (if 2 * κ * n < T.card then 1 else 0) + ∑ T : Finset (Fin n), mask κ T *
      (if 2 * κ < ∑ i ∈ T, b i ^ 2 then 1 else 0)) ≤ A * Real.sqrt n * (δ / κ + δ / κ) :=
    mul_le_mul_of_nonneg_left (add_le_add (tail1.trans tail1') (tail2.trans tail2')) (by positivity)
  linarith

theorem away : Away := by
  intro n d h b q hin I ρ hρ hI S
  rw [negligible_iff]
  intro ε hε
  obtain ⟨C, hC, hcore⟩ := away_core d hin.hd h hin.nonzero hin.degree ρ hρ
  set A := coarseConstant d
  have hA : 0 ≤ A := by linarith [coarseConstant_ge_one hin.hd]
  have hk : ∀ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ ∧ κ ≤ 1 ∧ 2 * C * Real.sqrt (2 * κ) ≤ ε / 2 := by
    have c1 : Tendsto (fun κ : ℝ => 2 * C * Real.sqrt (2 * κ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun κ : ℝ => 2 * C * Real.sqrt (2 * κ) := by fun_prop
      have := hc.tendsto 0
      simp only [mul_zero, Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, c1.eventually_le_const (by positivity : 0 < ε / 2),
      (eventually_le_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with κ k1 k2 k3
    exact ⟨k1, k3, k2⟩
  filter_upwards [hk] with κ ⟨hκ, hκ1, hκε⟩
  set D := 1 / κ * (C / (2 * κ) ^ d * Real.sqrt (2 * κ) + 2 * A / κ) + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ := ε / 2 / D with hδ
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
  show charge (localized b I) S q (κ, v) - 0 * weight b S v ≤ _
  rw [zero_mul, sub_zero]
  unfold Multiplicity.charge localized
  dsimp only
  rw [window_cost _ _ hκ hκ1]
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have e : 1 / κ * (C * (2 * κ + δ / (2 * κ) ^ d) * Real.sqrt (2 * κ) + A * (δ / κ + δ / κ)) =
      2 * C * Real.sqrt (2 * κ) + δ * (D - 1) := by rw [hD]; field_simp; ring
  rw [e]
  have : δ * D = ε / 2 := by rw [hδ]; field_simp
  nlinarith

#print axioms away
end
end Sharp
