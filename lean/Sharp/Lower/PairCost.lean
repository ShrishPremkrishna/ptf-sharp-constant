import Sharp.Lower.Pairing

/-! §3.4 for one matching: the expected number of matched pairs whose exchange changes the sign. -/
namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem coord_diff_sq (z : Cube n) (i j : Fin n) : ((coord z j - coord z i) / 2) ^ 2 ≤ 1 := by
  unfold coord; split_ifs <;> norm_num

theorem clin_low_fill (S : Finset (Fin n)) (c : Fin n → ℝ) (z : Cube n) (y : Cube S.card) :
    ∑ i ∈ S, c i * coord (fill S z y) i = clin (fun j => c (S.equivFin.symm j)) y := by
  unfold clin lin
  rw [← sum_coe_sort S]
  refine Fintype.sum_equiv S.equivFin _ _ fun i => ?_
  simp [coord, fill]

theorem expect_swp_fill {φ : Fin n → Fin n} (hφ : Involutive φ) (g : Cube n → ℝ) :
    𝔼 z, 𝔼 y, g (swp φ z (fill (lows φ) z y)) = 𝔼 x, g x := by
  have h : ∀ z, 𝔼 y, g (swp φ z (fill (lows φ) z y)) = 𝔼 y, g (swp φ z y) := by
    intro z
    have k := mean_restrict (lows φ) z fun y => g (swp φ z y)
    unfold mean at k
    simpa only [restrict, slice, swp_splice hφ] using k
  simp_rw [h]
  rw [expect_comm]
  simp_rw [expect_swp hφ _ g]
  simp

/-- One matching. Both `B` and the threshold are independent of the matching. -/
theorem pair_cost (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 0 < σ → σ < 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (n : ℕ) (a : Fin n → ℝ) (q : Cube n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ τ) →
        HasDegree d q → 𝔼 x, (q x - h.eval (clin a x)) ^ 2 ≤ τ →
        ∀ (C : Finset (Fin n)) (φ : Fin n → Fin n), Involutive φ → (∀ i, φ i ≠ i → i ∈ C) →
          (∀ i, |a i - a (φ i)| ≤ σ / √n) →
          ∑ i ∈ lows φ, 𝔼 x, exchangeCost q i (φ i) x ≤ (B * σ + ε) * √(C.card : ℝ) := by
  classical
  obtain ⟨C₁, hC, hsp⟩ := spread_cost d hd h hh hdeg
  refine ⟨C₁ * (2 * d + 1), by positivity, fun σ hσ hσ2 ε hε => ?_⟩
  set e := ε / (2 * C₁)
  have he : 0 < e := by positivity
  obtain ⟨τ₁, hτ₁, hnear⟩ := near_prob d h hdeg e he
  refine ⟨min τ₁ (e * σ ^ (2 * d)), lt_min hτ₁ (by positivity),
    fun n a q h1 hreg hq hclose C φ hφ hC' hgap => ?_⟩
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h2 | h2
    · subst h2; simp at h1
    · exact_mod_cast h2
  have hsub : lows φ ⊆ C := fun i hi => hC' i (mem_lows.1 hi).ne'
  have hm : ((lows φ).card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hsub
  have hln : ((lows φ).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (by simp)
  have hgap2 : ∀ i, (a i - a (φ i)) ^ 2 ≤ σ ^ 2 / n := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hgap i) 2
    rwa [sq_abs, div_pow, Real.sq_sqrt hn.le] at this
  have hsum : ∑ i, (a i - a (φ i)) ^ 2 ≤ σ ^ 2 := by
    refine (sum_le_card_nsmul univ _ _ fun i _ => hgap2 i).trans ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_fin, mul_div_cancel₀ _ hn.ne']
  have hsum0 : 0 ≤ ∑ i, (a i - a (φ i)) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hcoef : ∀ z : Cube n, ∑ j, pairCoef φ a z ((lows φ).equivFin.symm j) ^ 2 ≤ σ ^ 2 := by
    intro z
    rw [sum_sq_equiv (lows φ) (pairCoef φ a z)]
    refine (sum_le_card_nsmul _ _ (σ ^ 2 / n) fun i _ => ?_).trans ?_
    · rw [pairCoef, mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (coord_diff_sq z i (φ i))).trans (hgap2 i)
    · rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hn, mul_comm]
      exact mul_le_mul_of_nonneg_left hln (sq_nonneg σ)
  have hcard : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  have hmain := hsp (Ω := Cube n) (fun _ => 1 / (Fintype.card (Cube n) : ℝ))
    (fun _ => (lows φ).card) (fun z => restrict (lows φ) z fun y => q (swp φ z y))
    (fun z => clin (avgWeight φ a) z) (fun z j => pairCoef φ a z ((lows φ).equivFin.symm j))
    σ C.card (2 * d + 1) e hσ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) he.le
    (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact (mul_one_div_cancel hcard.ne').le)
    (fun z => (hq.swp φ z).restrict _ z) (fun _ => hm) hcoef
    (fun x hx _ => by
      have k := hnear n (avgWeight φ a) (by rw [avgWeight_sq hφ, h1]; nlinarith)
        (by rw [avgWeight_sq hφ, h1]; linarith) (fun i => by
          have k1 := abs_le.1 ((hreg i).trans (min_le_left _ _))
          have k2 := abs_le.1 ((hreg (φ i)).trans (min_le_left _ _))
          rw [avgWeight, abs_le]; constructor <;> linarith) x hx
      rw [← uniform_sum] at k
      simpa only [mul_ite, mul_one, mul_zero] using k)
  have hcost : avgCost (fun _ : Cube n => 1 / (Fintype.card (Cube n) : ℝ))
      (fun z => restrict (lows φ) z fun y => q (swp φ z y)) =
      ∑ i ∈ lows φ, 𝔼 x, exchangeCost q i (φ i) x := by
    unfold avgCost
    rw [uniform_sum, expect_pair_cost hφ]
  have herr : sqErr (fun _ : Cube n => 1 / (Fintype.card (Cube n) : ℝ))
      (fun z => restrict (lows φ) z fun y => q (swp φ z y)) h
      (fun z => clin (avgWeight φ a) z)
      (fun z j => pairCoef φ a z ((lows φ).equivFin.symm j)) =
      𝔼 x, (q x - h.eval (clin a x)) ^ 2 := by
    unfold sqErr
    rw [uniform_sum, ← expect_swp_fill hφ fun x => (q x - h.eval (clin a x)) ^ 2]
    refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => ?_
    rw [clin_swp hφ, clin_low_fill]; rfl
  rw [hcost, herr] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have k1 : (𝔼 x, (q x - h.eval (clin a x)) ^ 2) / σ ^ (2 * d) ≤ e := by
    rw [div_le_iff₀ (by positivity)]; exact hclose.trans (min_le_right _ _)
  have k2 : C₁ * (2 * e) = ε := by simp only [e]; field_simp
  have k3 := mul_le_mul_of_nonneg_left k1 hC.le
  linarith

#print axioms pair_cost
end
end Sharp
