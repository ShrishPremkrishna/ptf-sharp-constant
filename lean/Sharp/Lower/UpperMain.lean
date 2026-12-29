import Sharp.Lower.UpperSpec
import Sharp.Lower.FreePart
import Sharp.Lower.TreeStatements
import Sharp.Lower.Ridge
import Sharp.Finish

/-! §8.2. The upper bound for all inputs, from §2.3 and §8.1. -/
namespace Sharp
open Finset MeasureTheory Filter
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

theorem sgn_pos_mul {c : ℝ} (hc : 0 < c) (x : ℝ) : sgn (c * x) = sgn x := by
  unfold sgn; simp only [mul_nonneg_iff_of_pos_left hc]

theorem multi_smul {ι : Type} {P : MvPolynomial ι ℝ} (h : Multi P) (c : ℝ) : Multi (c • P) :=
  fun k hk => h k (MvPolynomial.support_smul hk)

theorem gvar_smul {ι : Type} [Fintype ι] (c : ℝ) (P : MvPolynomial ι ℝ) :
    gvar (c • P) = c ^ 2 * gvar P := by
  classical
  unfold gvar; rw [gsq_smul, gmean_eq_ip, ip_smul, ← gmean_eq_ip]; ring

/-- A regular leaf, rescaled to variance one. -/
theorem regular_leaf {τ : ℝ} {r : Cube n → ℝ} (hr : HasDegree d r) (hv : 0 < variance r)
    (h : ∀ i, energy r i ≤ τ * variance r) : ∃ P : MvPolynomial (Fin n) ℝ, RegularInput d τ P ∧
      threshold P = signFn r := by
  set c := (Real.sqrt (variance r))⁻¹ with hc
  have hs := Real.sqrt_pos.2 hv
  have hc0 : 0 < c := inv_pos.2 hs
  have hc2 : c ^ 2 * variance r = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hv.le]; exact inv_mul_cancel₀ hv.ne'
  have hvar : gvar (mrep r) = variance r := by
    rw [← variance_cubeFn (multi_mrep r), cubeFn_mrep]
  refine ⟨c • mrep r, ⟨(MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_mrep hr),
    multi_smul (multi_mrep r) c, by rw [gvar_smul, hvar, hc2], fun i => ?_⟩, ?_⟩
  · rw [Derivation.map_smul, gsq_smul, energy_mrep]
    calc c ^ 2 * energy r i ≤ c ^ 2 * (τ * variance r) :=
          mul_le_mul_of_nonneg_left (h i) (sq_nonneg c)
      _ = τ * (c ^ 2 * variance r) := by ring
      _ = τ := by rw [hc2, mul_one]
  · funext x
    have h1 := congrFun (cubeFn_mrep r) x
    unfold cubeFn at h1
    unfold threshold signFn
    rw [MvPolynomial.smul_eval, h1, sgn_pos_mul hc0]

theorem upper_of_regular (hd : 1 ≤ d) (hT : TreeBound) (hR : RegularUpper d) : UpperBound d := by
  intro ε hε
  obtain ⟨C, hC, hR⟩ := hR
  set A := coarseConstant d
  set B := largeConstant d
  have hA : 0 ≤ A := by linarith [coarseConstant_ge_one hd]
  have hB : 0 ≤ B := largeConstant_nonneg hd
  set G₀ : ℝ := d * Real.sqrt (2 / Real.pi) with hG₀
  have hG : 0 ≤ G₀ := by positivity
  set e := min (1 / 8) (ε / (C + B + A + 1)) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he8 : e ≤ 1 / 8 := min_le_left _ _
  have heε : (C + B + A + 1) * e ≤ ε := by
    have : e ≤ ε / (C + B + A + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨τ, n₀, hτ, hτ1, hreg⟩ := hR e he0 (by linarith)
  have hK : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨L, p, hp, hp1, htree⟩ := hT d (1 / e) τ hd hK hτ hτ1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he0 (by linarith : 1 - p < 1)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((N * L / e : ℝ) ^ 2)
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop n₁] with n hn hn' P hP
  set w := Real.sqrt n with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hNL : (N : ℝ) * L ≤ e * w := by
    have h1 : (N * L / e : ℝ) ≤ w :=
      Real.le_sqrt_of_sq_le (hn₁.trans (by exact_mod_cast hn'))
    rw [div_le_iff₀ he0] at h1; linarith
  have hgood : ∀ r : Cube n → ℝ, HasDegree d r → Good (1 / e) τ r →
      AS (signFn r) ≤ (G₀ + C * e + B * e ^ 2) * w := by
    intro r hr hg
    have n1 : 0 ≤ (G₀ + C * e) * w := by positivity
    have n2 : 0 ≤ B * e ^ 2 * w := by positivity
    rcases hg with hg | hg
    · have h1 := large_mean_bound hd hr (by positivity : 0 < 1 / e) hg
      have h2 : B * w / (1 / e) ^ 2 = B * e ^ 2 * w := by field_simp
      rw [h2] at h1; linarith
    · rcases (variance_nonneg r).eq_or_lt with hv | hv
      · rw [as_eq_zero_of_variance_zero hv.symm]; linarith
      · obtain ⟨Q, hQ, hQr⟩ := regular_leaf hr hv hg
        have h1 := hreg n hn Q hQ
        rw [hQr] at h1; linarith
  have h := htree (cubeFn P) (hasDegree_cubeFn hP) ((G₀ + C * e + B * e ^ 2) * w) (A * w)
    (by positivity) hgood (fun r hr => hr.as_le hd) N
  rw [threshold_eq]
  refine h.trans ?_
  have h1 : (1 - p) ^ N * (A * w) ≤ e * (A * w) :=
    mul_le_mul_of_nonneg_right hN.le (by positivity)
  have h2 : B * e ^ 2 * w ≤ B * e * w := by
    have : B * e ^ 2 ≤ B * e := by
      rw [pow_two]; nlinarith [mul_nonneg hB he0.le]
    exact mul_le_mul_of_nonneg_right this hw0
  have h3 := mul_le_mul_of_nonneg_right heε hw0
  linarith

#print axioms upper_of_regular
end
end Sharp
