import Sharp.Lower.TreeTools
import Sharp.DegreeOps
import Sharp.Fourth

/-! §2.3, one round. Fixing boundedly many coordinates makes a leaf good with a definite
probability. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

theorem expect_sq_le (f : Cube n → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  have h := variance_nonneg f
  rw [variance_eq] at h
  exact sub_nonneg.1 h

theorem HasDegree.fourth {q : Cube n → ℝ} (hq : HasDegree d q) :
    𝔼 x, q x ^ 4 ≤ 9 ^ d * (𝔼 x, q x ^ 2) ^ 2 := by
  obtain ⟨p, hp, he⟩ := hq
  simp_rw [he]; exact sign_fourth n d p hp

/-- Second moment of the influence of a random restriction. -/
theorem energy_slice_sq {q : Cube n → ℝ} (hq : HasDegree d q) {T : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ T) : 𝔼 z, energy (slice T z q) i ^ 2 ≤ 9 ^ d * energy q i ^ 2 := by
  have he : ∀ z, energy (slice T z q) i = 𝔼 x, slope q i (splice T z x) ^ 2 := fun z => by
    unfold energy
    refine expect_congr rfl fun x _ => ?_
    congr 1
    simp only [slope_eq, slice, splice_flip_of_mem hi]
    simp [coord, splice, hi]
  calc 𝔼 z, energy (slice T z q) i ^ 2 ≤ 𝔼 z, 𝔼 x, slope q i (splice T z x) ^ 4 := by
        refine expect_le_expect fun z _ => ?_
        rw [he]
        refine (expect_sq_le _).trans (le_of_eq ?_)
        exact expect_congr rfl fun x _ => by ring
    _ = 𝔼 x, slope q i x ^ 4 := expect_splice T fun x => slope q i x ^ 4
    _ ≤ _ := (hq.slope i).fourth

theorem energy_slice_out (q : Cube n → ℝ) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T)
    (z : Cube n) : energy (slice T z q) i = 0 := by
  unfold energy
  refine (expect_congr rfl fun x _ => ?_).trans (by simp : 𝔼 _x : Cube n, (0 : ℝ) = 0)
  rw [slope_eq]
  simp [slice, splice_flip_of_notMem hi]

/-- Second moment of the total influence of a random restriction. -/
theorem total_energy_sq {q : Cube n → ℝ} (hq : HasDegree d q) (T : Finset (Fin n)) :
    𝔼 z, (∑ i ∈ T, energy (slice T z q) i) ^ 2 ≤ 9 ^ d * (∑ i ∈ T, energy q i) ^ 2 := by
  have hz : ∀ i ∈ T, energy q i = 0 → ∀ z, energy (slice T z q) i = 0 := by
    intro i hi h0 z
    have h := expect_energy_slice T q hi
    rw [h0] at h
    exact (expect_eq_zero_iff_of_nonneg (fun z _ => energy_nonneg _ i)).1 h z (mem_univ z)
  have hpt : ∀ z, (∑ i ∈ T, energy (slice T z q) i) ^ 2 ≤
      (∑ i ∈ T, energy q i) * ∑ i ∈ T, energy (slice T z q) i ^ 2 / energy q i := by
    intro z
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun i _ => energy_nonneg q i)
      (fun i _ => div_nonneg (sq_nonneg _) (energy_nonneg q i)) fun i hi => ?_
    by_cases h0 : energy q i = 0
    · rw [hz i hi h0 z, h0]; simp
    · field_simp; exact le_rfl
  have h1 := expect_le_expect (s := (univ : Finset (Cube n))) fun z _ => hpt z
  refine h1.trans ?_
  rw [← mul_expect, expect_sum_comm, pow_two (∑ i ∈ T, energy q i), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ => energy_nonneg q i)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← expect_div]
  by_cases h0 : energy q i = 0
  · rw [h0]; simp
  · rw [div_le_iff₀ (lt_of_le_of_ne (energy_nonneg q i) (Ne.symm h0)), mul_assoc, ← pow_two]
    exact energy_slice_sq hq hi

/-- The case of small remaining influences. -/
theorem round_flat (hd : 1 ≤ d) {q : Cube n → ℝ} (hq : HasDegree d q) {K τ b : ℝ} (hτ : 0 < τ)
    (hb : b = τ ^ 2 / (128 * d ^ 2 * 81 ^ d)) (T : Finset (Fin n))
    (h : ∀ i ∈ T, energy q i ≤ b * ∑ j ∈ T, energy q j) :
    1 / (32 * 9 ^ d) ≤ cprob fun z => Good K τ (slice T z q) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h81 : (81 : ℝ) ^ d = 9 ^ d * 9 ^ d := by rw [← mul_pow]; norm_num
  have h9 : (0 : ℝ) < 9 ^ d := by positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  set E := ∑ j ∈ T, energy q j
  have hE : 0 ≤ E := sum_nonneg fun i _ => energy_nonneg q i
  set X : Cube n → ℝ := fun z => ∑ i ∈ T, energy (slice T z q) i
  have hX : 𝔼 z, X z = E := by
    simp only [X, expect_sum_comm]
    exact sum_congr rfl fun i hi => expect_energy_slice T q hi
  have htot : ∀ z, X z = ∑ i, energy (slice T z q) i := fun z =>
    sum_subset (subset_univ T) fun i _ hi => energy_slice_out q hi z
  have hvar : ∀ z, X z ≤ d * variance (slice T z q) := fun z => by
    rw [htot]; exact (hq.slice T z).sum_energy_le
  rcases hE.eq_or_lt with h0 | hE
  · -- all restrictions are constant
    have hall : ∀ z, Good K τ (slice T z q) := by
      intro z
      refine Or.inr fun i => ?_
      have hz : X z = 0 := (expect_eq_zero_iff_of_nonneg (s := univ) (f := X)
        (fun z _ => sum_nonneg fun i _ => energy_nonneg _ i)).1 (hX.trans h0.symm) z (mem_univ z)
      rw [htot] at hz
      rw [(sum_eq_zero_iff_of_nonneg fun i _ => energy_nonneg _ i).1 hz i (mem_univ i)]
      exact mul_nonneg hτ.le (variance_nonneg _)
    have : cprob (fun z => Good K τ (slice T z q)) = 1 := by simp [cprob, hall]
    rw [this, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    linarith
  have h1 := pr_tail X hE h9 hX.ge (total_energy_sq hq T)
  set Y : Cube n → ℝ := fun z => ∑ i ∈ T, energy (slice T z q) i ^ 2
  have hY : 𝔼 z, Y z ≤ 9 ^ d * (b * E ^ 2) := by
    simp only [Y, expect_sum_comm]
    calc ∑ i ∈ T, 𝔼 z, energy (slice T z q) i ^ 2 ≤ ∑ i ∈ T, 9 ^ d * (b * E * energy q i) := by
          refine sum_le_sum fun i hi => (energy_slice_sq hq hi).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ h9.le
          rw [pow_two]; exact mul_le_mul_of_nonneg_right (h i hi) (energy_nonneg q i)
      _ = _ := by rw [← mul_sum, ← mul_sum]; ring
  have h2 := pr_markov Y (fun z => sum_nonneg fun i _ => sq_nonneg _)
    (t := (τ * E / (2 * d)) ^ 2) (by positivity) hY
  have h3 : 9 ^ d * (b * E ^ 2) / (τ * E / (2 * d)) ^ 2 = 1 / (32 * 9 ^ d) := by
    rw [hb, h81]; field_simp; norm_num
  rw [h3] at h2
  have h4 := pr_combine (fun z => E / 2 ≤ X z) (fun z => (τ * E / (2 * d)) ^ 2 < Y z)
    (fun z => Good K τ (slice T z q)) fun z ha hb => by
      refine Or.inr fun i => ?_
      by_cases hi : i ∈ T
      · have k1 : energy (slice T z q) i ^ 2 ≤ Y z :=
          single_le_sum (f := fun i => energy (slice T z q) i ^ 2) (fun j _ => sq_nonneg _) hi
        have k2 := abs_le_of_sq_le_sq (k1.trans (not_lt.1 hb)) (by positivity)
        have k3 := (le_abs_self _).trans k2
        refine k3.trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hτ.le
        rw [div_le_iff₀ (by positivity)]
        have := hvar z
        linarith
      · rw [energy_slice_out q hi]; exact mul_nonneg hτ.le (variance_nonneg _)
  have h5 : (1 : ℝ) / (4 * 9 ^ d) = 8 * (1 / (32 * 9 ^ d)) := by field_simp; norm_num
  have h6 : (0 : ℝ) < 1 / (32 * 9 ^ d) := by positivity
  linarith

/-- The case of a small remaining total. -/
theorem round_small {q : Cube n → ℝ} (hq : HasDegree d q) {K τ : ℝ} (hK : 1 ≤ K)
    (T : Finset (Fin n))
    (h : ∑ i ∈ T, energy q i ≤ 1 / (128 * K ^ 2 * 9 ^ d) * variance q) :
    1 / (32 * 9 ^ d) ≤ cprob fun z => Good K τ (slice T z q) := by
  classical
  have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
  have hV := variance_nonneg q
  have hvs : 𝔼 z, variance (slice T z q) ≤ ∑ i ∈ T, energy q i := by
    calc 𝔼 z, variance (slice T z q) ≤ 𝔼 z, ∑ i ∈ T, energy (slice T z q) i := by
          refine expect_le_expect fun z _ => (variance_le_sum_energy _).trans (le_of_eq ?_)
          exact (sum_subset (subset_univ T) fun i _ hi => energy_slice_out q hi z).symm
      _ = _ := by
          rw [expect_sum_comm]
          exact sum_congr rfl fun i hi => expect_energy_slice T q hi
  set W := 𝔼 x, q x ^ 2
  have hWV : variance q ≤ W := by rw [variance_eq]; linarith [sq_nonneg (mean q)]
  rcases hV.eq_or_lt with h0 | hVp
  · have hall : ∀ z, Good K τ (slice T z q) := by
      intro z
      refine Or.inl ?_
      have h1 : 𝔼 z, variance (slice T z q) = 0 := le_antisymm
        (hvs.trans (h.trans (by rw [← h0]; simp))) (expect_nonneg fun z _ => variance_nonneg _)
      rw [(expect_eq_zero_iff_of_nonneg fun z _ => variance_nonneg _).1 h1 z (mem_univ z), mul_zero]
      exact sq_nonneg _
    have : cprob (fun z => Good K τ (slice T z q)) = 1 := by simp [cprob, hall]
    rw [this, div_le_one (by positivity)]; linarith
  have hW : 0 < W := hVp.trans_le hWV
  have hs : 𝔼 z, variance (slice T z q) ≤ 1 / (128 * K ^ 2 * 9 ^ d) * W :=
    hvs.trans (h.trans (mul_le_mul_of_nonneg_left hWV (by positivity)))
  have hκ : 1 / (128 * K ^ 2 * 9 ^ d) * W ≤ W / 2 := by
    rw [div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_left hW.le (by norm_num) ?_
    have := one_le_mul_of_one_le_of_one_le hK2 h9
    linarith
  set X : Cube n → ℝ := fun z => mean (slice T z q) ^ 2
  have hsq : ∀ z, 𝔼 y, slice T z q y ^ 2 = variance (slice T z q) + X z := fun z => by
    rw [variance_eq]; simp only [X]; ring
  have hX : W / 2 ≤ 𝔼 z, X z := by
    have h1 : W = 𝔼 z, 𝔼 y, slice T z q y ^ 2 := (expect_splice T fun x => q x ^ 2).symm
    simp_rw [hsq] at h1
    rw [expect_add_distrib] at h1
    linarith
  have hX2 : 𝔼 z, X z ^ 2 ≤ 4 * 9 ^ d * (W / 2) ^ 2 := by
    calc 𝔼 z, X z ^ 2 ≤ 𝔼 z, 𝔼 y, slice T z q y ^ 4 := by
          refine expect_le_expect fun z _ => ?_
          have a1 : X z ≤ 𝔼 y, slice T z q y ^ 2 := expect_sq_le _
          have a2 := pow_le_pow_left₀ (sq_nonneg _ : 0 ≤ X z) a1 2
          refine a2.trans ((expect_sq_le _).trans (le_of_eq ?_))
          exact expect_congr rfl fun y _ => by ring
      _ = 𝔼 x, q x ^ 4 := expect_splice T fun x => q x ^ 4
      _ ≤ 9 ^ d * W ^ 2 := hq.fourth
      _ = _ := by ring
  have h1 := pr_tail X (by positivity : 0 < W / 2) (by positivity) hX hX2
  have h2 := pr_markov (fun z => variance (slice T z q)) (fun z => variance_nonneg _)
    (t := W / (4 * K ^ 2)) (by positivity) hs
  have h3 : 1 / (128 * K ^ 2 * 9 ^ d) * W / (W / (4 * K ^ 2)) = 1 / (32 * 9 ^ d) := by
    have : K ≠ 0 := by linarith
    field_simp; norm_num
  rw [h3] at h2
  have h4 := pr_combine (fun z => W / 2 / 2 ≤ X z) (fun z => W / (4 * K ^ 2) < variance (slice T z q))
    (fun z => Good K τ (slice T z q)) fun z ha hb => by
      refine Or.inl ?_
      have k1 := (le_div_iff₀ (by positivity)).1 (not_lt.1 hb)
      have k2 : W / 2 / 2 ≤ mean (slice T z q) ^ 2 := ha
      linarith
  have h5 : (1 : ℝ) / (4 * (4 * 9 ^ d)) = 2 * (1 / (32 * 9 ^ d)) := by field_simp; norm_num
  linarith

/-- One round. -/
theorem tree_round (d : ℕ) (hd : 1 ≤ d) (K τ : ℝ) (hK : 1 ≤ K) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ L : ℕ, ∀ {n : ℕ} (q : Cube n → ℝ), HasDegree d q → ∃ S : Finset (Fin n), S.card ≤ L ∧
      1 / (32 * 9 ^ d) ≤ cprob fun z => Good K τ (slice Sᶜ z q) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set b := τ ^ 2 / (128 * d ^ 2 * 81 ^ d)
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [div_le_one (by positivity)]
    have a1 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1.le
    have a2 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd'
    have a3 : (1 : ℝ) ≤ 81 ^ d := one_le_pow₀ (by norm_num)
    have := one_le_mul_of_one_le_of_one_le a2 a3
    linarith
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (128 * K ^ 2 * 9 ^ d) / (d : ℝ) by positivity) (show 1 - b < 1 by linarith)
  refine ⟨L, fun {n} q hq => ?_⟩
  obtain ⟨S, hS, h | h⟩ := greedy (energy q) hb1 L
  · exact ⟨S, hS, round_flat hd hq hτ rfl Sᶜ h⟩
  · refine ⟨S, hS, round_small hq hK Sᶜ (h.trans ?_)⟩
    have h1 := mul_le_mul_of_nonneg_left hq.sum_energy_le (pow_nonneg (by linarith : 0 ≤ 1 - b) L)
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hL.le) (variance_nonneg q)

end
end Sharp
