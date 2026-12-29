import Sharp.Lower.Discard
import Sharp.Lower.FreePart

/-! §8.1, first half. The normalized cost of a polynomial is at most the average normalized cost of
its slices over `√η`, up to a factor tending to one. -/
namespace Sharp
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem bavg_add (η : ℝ) (P : MvPolynomial (Fin n) ℝ) (F G : MvPolynomial (Fin n) ℝ → ℝ) :
    bavg η P (fun q => F q + G q) = bavg η P F + bavg η P G := by
  unfold bavg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun T _ => by rw [expect_add_distrib, mul_add]

theorem bavg_const_mul (η : ℝ) (P : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (F : MvPolynomial (Fin n) ℝ → ℝ) : bavg η P (fun q => c * F q) = c * bavg η P F := by
  unfold bavg
  rw [mul_sum]
  exact sum_congr rfl fun T _ => by rw [← mul_expect]; ring

theorem bavg_const (η : ℝ) (P : MvPolynomial (Fin n) ℝ) (c : ℝ) : bavg η P (fun _ => c) = c := by
  unfold bavg
  simp only [Fintype.expect_const]
  rw [← sum_mul, mask_total, one_mul]

theorem bavg_sum {α : Type*} (η : ℝ) (P : MvPolynomial (Fin n) ℝ) (S : Finset α)
    (F : α → MvPolynomial (Fin n) ℝ → ℝ) :
    bavg η P (fun q => ∑ j ∈ S, F j q) = ∑ j ∈ S, bavg η P (F j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bavg_const η P 0
  | insert a S ha ih => simp only [sum_insert ha, bavg_add, ih]

theorem bavg_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : MvPolynomial (Fin n) ℝ)
    {F : MvPolynomial (Fin n) ℝ → ℝ} (h : ∀ q, 0 ≤ F q) : 0 ≤ bavg η P F :=
  (bavg_const η P 0).symm.le.trans (bavg_mono h0 h1 P h)

/-- Average normalized cost of a slice. -/
def costAvg (η : ℝ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ T, mask η T * 𝔼 z, AS (threshold (rslice T z P)) / Real.sqrt T.card

theorem costAvg_eq (η : ℝ) (P : MvPolynomial (Fin n) ℝ) : costAvg η P =
    η * AS (threshold P) * binAvg (n - 1) η (fun k => 1 / Real.sqrt (k + 1 : ℕ)) := by
  rw [← normalized_slicing]
  unfold costAvg
  simp only [as_slice_threshold]

/-- A pointwise bound on slices bounds the average. -/
theorem costAvg_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : MvPolynomial (Fin n) ℝ)
    {F : MvPolynomial (Fin n) ℝ → ℝ} (h : ∀ T z, AS (threshold (rslice T z P)) /
      Real.sqrt T.card ≤ F (bslice T z P)) : costAvg η P ≤ bavg η P F :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ => h _ _)
    (mask_nonneg h0 h1 T)

theorem binAvg_eq_mask (m : ℕ) (η : ℝ) (f : ℕ → ℝ) :
    binAvg m η f = ∑ T : Finset (Fin m), mask η T * f T.card := by
  have h := subset_sizes (univ : Finset (Fin m)) (fun k => η ^ k * (1 - η) ^ (m - k) * f k)
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  unfold binAvg mask
  rw [h]
  exact sum_congr rfl fun k _ => by ring

theorem binAvg_id (m : ℕ) (η : ℝ) : binAvg m η (fun k => (k : ℝ)) = m * η := by
  rw [binAvg_eq_mask]
  have e : ∀ T : Finset (Fin m), mask η T * (T.card : ℝ) = ∑ i, if i ∈ T then mask η T else 0 := by
    intro T
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [e]
  rw [sum_comm]
  simp only [mask_marginal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Tangent line of `y^(-1/2)`. -/
theorem tangent_inv_sqrt {y y0 : ℝ} (hy : 0 < y) (h0 : 0 < y0) :
    1 / Real.sqrt y0 * (3 / 2 - y / (2 * y0)) ≤ 1 / Real.sqrt y := by
  have hs := Real.sqrt_pos.2 hy
  have hs0 := Real.sqrt_pos.2 h0
  have e1 := Real.sq_sqrt hy.le
  have e0 := Real.sq_sqrt h0.le
  set s := Real.sqrt y
  set t := Real.sqrt y0
  rw [← e1, ← e0]
  have h : 1 / s - 1 / t * (3 / 2 - s ^ 2 / (2 * t ^ 2)) =
      (s - t) ^ 2 * (s + 2 * t) / (2 * s * t ^ 3) := by
    field_simp; ring
  have h2 : 0 ≤ (s - t) ^ 2 * (s + 2 * t) / (2 * s * t ^ 3) := by positivity
  linarith

theorem binAvg_lower (m : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    1 / Real.sqrt (1 + m * η) ≤ binAvg m η (fun k => 1 / Real.sqrt (k + 1 : ℕ)) := by
  have hy : 0 < 1 + (m : ℝ) * η := by positivity
  set y0 := 1 + (m : ℝ) * η with hy0
  have h := binAvg_id m η
  have ho := binAvg_one m η
  rw [binAvg_eq_mask] at h ho ⊢
  have h2 : ∑ T : Finset (Fin m), mask η T * (1 / Real.sqrt y0 *
      (3 / 2 - ((T.card : ℝ) + 1) / (2 * y0))) ≤
      ∑ T : Finset (Fin m), mask η T * (1 / Real.sqrt (T.card + 1 : ℕ)) := by
    refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (mask_nonneg h0 h1 T)
    have := tangent_inv_sqrt (y := (T.card : ℝ) + 1) (by positivity) hy
    push_cast; exact this
  refine le_trans (le_of_eq ?_) h2
  have e : ∀ T : Finset (Fin m), mask η T * (1 / Real.sqrt y0 *
      (3 / 2 - ((T.card : ℝ) + 1) / (2 * y0))) =
      1 / Real.sqrt y0 * (3 / 2 - 1 / (2 * y0)) * (mask η T * 1) -
        1 / Real.sqrt y0 * (1 / (2 * y0)) * (mask η T * (T.card : ℝ)) := fun T => by ring
  simp only [e]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h, ho]
  have e2 : (m : ℝ) * η = y0 - 1 := by rw [hy0]; ring
  rw [e2]
  field_simp
  ring

/-- Normalized cost from the average over slices. -/
theorem cost_from_avg {η η₀ e B : ℝ} (hη0 : 0 < η₀) (hη : η₀ ≤ η) (h1 : η ≤ 1) (he : 0 < e)
    (hB : 0 ≤ B) (hn : 1 / e ^ 2 ≤ n * η₀) (P : MvPolynomial (Fin n) ℝ)
    (h : costAvg η P ≤ Real.sqrt η * B) :
    AS (threshold P) ≤ (1 + e) * B * Real.sqrt n := by
  have hp : 0 < η := hη0.trans_le hη
  have hA := as_nonneg (threshold P)
  have hx : 1 / e ^ 2 ≤ n * η := hn.trans (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg n))
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hp
  set r := Real.sqrt (1 + n * η) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hb : 1 / r ≤ binAvg (n - 1) η (fun k => 1 / Real.sqrt (k + 1 : ℕ)) := by
    refine le_trans ?_ (binAvg_lower (n - 1) hp.le h1)
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have := mul_le_mul_of_nonneg_right this hp.le
    linarith
  rw [costAvg_eq] at h
  have h2 : η * AS (threshold P) * (1 / r) ≤ Real.sqrt η * B :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans h
  have h3 : η * AS (threshold P) ≤ Real.sqrt η * B * r := by
    rwa [mul_one_div, div_le_iff₀ hr0] at h2
  have hr1 : r ≤ (1 + e) * (Real.sqrt n * Real.sqrt η) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    set x := (n : ℝ) * η
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have h4 : 1 / e ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_div_pow]; exact hx
    have h5 : 1 ≤ e * Real.sqrt x := by
      rw [div_le_iff₀ he] at h4; linarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 := Real.sq_sqrt hx0.le
    have h7 := Real.sqrt_nonneg x
    nlinarith
  have h8 : η * AS (threshold P) ≤ η * ((1 + e) * B * Real.sqrt n) := by
    refine h3.trans ((mul_le_mul_of_nonneg_left hr1 (by positivity)).trans (le_of_eq ?_))
    have := Real.mul_self_sqrt hp.le
    calc Real.sqrt η * B * ((1 + e) * (Real.sqrt n * Real.sqrt η)) =
        (Real.sqrt η * Real.sqrt η) * ((1 + e) * B * Real.sqrt n) := by ring
      _ = _ := by rw [this]
  exact le_of_mul_le_mul_left h8 hp

end
end Sharp
