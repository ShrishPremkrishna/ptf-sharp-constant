import Sharp.Transfer.Hybrid
import Sharp.Transfer.Influences

/-! First assertion of the comparison step of §7.3. -/
namespace Sharp
open Finset MvPolynomial MeasureTheory Transfer
open scoped BigOperators
noncomputable section
variable {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}

lemma stage_empty (F : SliceTest) (η : ℝ) : stage (@F) η ∅ P = bavg η P (@F (Fin n) _) := by
  have : IsProbabilityMeasure (gauss (Fin n)) := by unfold gauss; infer_instance
  unfold stage bavg
  refine sum_congr rfl fun T _ => ?_
  congr 1
  refine expect_congr rfl fun z _ => ?_
  have h1 (g) : hA √(1-η) ∅ T z g = outside T z := by funext i; simp [hA]
  have h2 : hB √η ∅ T = keeping T := by funext i; simp [hB]
  simp only [h1, h2, ← bslice_eq, integral_const, probReal_univ, one_smul]

lemma stage_univ (F : SliceTest) (η : ℝ) :
    stage (@F) η univ P = ∫ z, F (gslice η z P) ∂gauss (Fin n) := by
  have h (T : Finset (Fin n)) (z g) :
      affine (hA √(1-η) univ T z g) (hB √η univ T) P = gslice η g P := by
    unfold affine gslice
    change aeval _ P = aeval _ P
    congr 2
    funext i
    simp [hA, hB, smul_eq_C_mul]
  unfold stage
  simp only [h, Fintype.expect_const, ← sum_mul, mask_total, one_mul]

lemma influence_total {τ : ℝ} (hp : RegularInput d τ P) : ∑ i, gsq (pderiv i P) ≤ (d:ℝ) := by
  have hd : HasDegree d (onCube P) := ⟨P, hp.degree, fun _ => rfl⟩
  simpa only [energy_eq hp.multi, variance_eq_gvar hp.multi, hp.var, mul_one] using hd.sum_energy_le

theorem smooth_transfer : SmoothTransfer := by
  intro d hd F hF
  obtain ⟨L, hL, line⟩ := hF.line
  refine ⟨39 * L * ((1 + 9^d*9^d)/2) * d + 1, by positivity, fun {n} P τ η hp ht _ h0 h1 => ?_⟩
  have hs : 0 < √τ := Real.sqrt_pos.mpr ht
  have hs2 : √τ * √τ = τ := Real.mul_self_sqrt ht.le
  have hn (i : Fin n) : 0 ≤ gsq (pderiv i P) := by
    rw [← energy_eq hp.multi]; exact energy_nonneg _ _
  have hone (i : Fin n) : 39 * L * ((√τ * gsq (pderiv i P) +
      9^d * 9^d * gsq (pderiv i P)^2 / √τ) / 2) ≤
      39 * L * ((1 + 9^d*9^d)/2) * √τ * gsq (pderiv i P) := by
    have h : gsq (pderiv i P)^2 / √τ ≤ √τ * gsq (pderiv i P) := by
      rw [div_le_iff₀ hs, pow_two]
      calc _ ≤ τ * gsq (pderiv i P) := mul_le_mul_of_nonneg_right (hp.inf i) (hn i)
        _ = _ := by linear_combination (-gsq (pderiv i P)) * hs2
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 9^d*9^d)
    have h2 : (√τ * gsq (pderiv i P) + 9^d * 9^d * gsq (pderiv i P)^2 / √τ) / 2 ≤
        (1 + 9^d*9^d)/2 * √τ * gsq (pderiv i P) := by
      rw [mul_div_assoc]; linarith
    calc _ ≤ 39 * L * ((1 + 9^d*9^d)/2 * √τ * gsq (pderiv i P)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have tel (S : Finset (Fin n)) : |stage (@F) η ∅ P - stage (@F) η S P| ≤
      ∑ i ∈ S, 39 * L * ((1 + 9^d*9^d)/2) * √τ * gsq (pderiv i P) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [sum_insert hi, add_comm]
      exact (abs_sub_le _ (stage (@F) η S P) _).trans (add_le_add ih
        ((stage_step hF hL line hp.multi hp.degree h0.le h1.le hs hi).trans (hone i)))
  have h := tel univ
  rw [stage_empty, stage_univ, ← mul_sum] at h
  refine h.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (influence_total hp)
    (by positivity : 0 ≤ 39 * L * ((1 + 9^d*9^d)/2) * √τ)
  linarith

#print axioms smooth_transfer
end
end Sharp
