import Sharp.Transfer.Cube
import Sharp.Fourth
import Sharp.Lower.GradPair

/-! Second assertion of the comparison step of §7.3. Every mask separately obeys the fourth-moment
bound, so no independence of its coordinates is needed for this estimate. -/
namespace Sharp
open Finset MvPolynomial Transfer
open scoped BigOperators
noncomputable section

lemma restriction_sq_mean_le {n : ℕ} (T : Finset (Fin n)) (q : Cube n → ℝ) :
    (𝔼 z, (𝔼 y, (slice T z q y)^2)^2) ≤ 𝔼 x, q x ^ 4 := by
  rw [← expect_splice T (fun x => q x ^ 4)]
  refine expect_le_expect fun z _ => ?_
  have h := variance_nonneg (fun y => (slice T z q y)^2)
  rw [variance_eq] at h
  simpa only [mean, slice, ← pow_mul, show 2 * 2 = 4 by rfl] using sub_nonneg.mp h

lemma slice_fourth {n d : ℕ} {P : MvPolynomial (Fin n) ℝ} (hp : Multi P)
    (hd : P.totalDegree ≤ d) (T : Finset (Fin n)) :
    (𝔼 z, gsq (bslice T z P)^2) ≤ 9^d * (gsq P)^2 := by
  simp only [← second_eq (bslice_multi hp T _), onCube_bslice, ← second_eq hp]
  exact (restriction_sq_mean_le _ _).trans (sign_fourth _ _ P hd)

lemma restricted_influences {n d : ℕ} {τ : ℝ} {P : MvPolynomial (Fin n) ℝ}
    (hp : RegularInput d τ P) (ht : 0 < τ) (T : Finset (Fin n)) :
    (𝔼 z, ∑ i, gsq (pderiv i (bslice T z P))^2) ≤ 9^d * d * τ := by
  have hsum : ∑ i, gsq (pderiv i P) ≤ (d:ℝ) := by
    have hd : HasDegree d (onCube P) := ⟨P, hp.degree, fun _ => rfl⟩
    simpa only [energy_eq hp.multi, variance_eq_gvar hp.multi, hp.var, mul_one] using hd.sum_energy_le
  have hn (i : Fin n) : 0 ≤ gsq (pderiv i P) := by
    rw [← energy_eq hp.multi]
    exact energy_nonneg _ _
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ i, (9^d * τ) * gsq (pderiv i P) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ T
      · simp only [bslice_partial, if_pos hi]
        apply (slice_fourth (derivative_multi hp.multi i)
          ((pderiv_degree _ _).trans hp.degree) T).trans
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp.inf i) (by positivity)) (hn i)
      · simp only [bslice_partial, if_neg hi, gsq, map_zero, zero_pow (by decide : 2 ≠ 0),
          MeasureTheory.integral_zero, expect_const_zero]
        exact mul_nonneg (by positivity) (by simpa only [gsq] using hn i)
    _ ≤ _ := by
      rw [← mul_sum, mul_right_comm (9^d:ℝ) (d:ℝ)]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem slice_influences : SliceInfluences := by
  intro d hd
  refine ⟨9^d * d, by positivity, fun P τ η hp ht _ hη hη' => ?_⟩
  unfold bavg
  refine (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (restricted_influences hp ht T) (mask_nonneg hη.le hη'.le T)).trans ?_
  rw [← sum_mul, mask_total, one_mul]

#print axioms slice_influences
end
end Sharp
