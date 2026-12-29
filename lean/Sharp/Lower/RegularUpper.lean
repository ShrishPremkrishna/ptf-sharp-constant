import Sharp.Lower.SliceCases
import Sharp.Mesh.ScaleSpec
import Sharp.Arc.Displace
import Sharp.Arc.Crossing

/-! §8.1. Regular inputs, from §§4.6, 6.2 and 7.3. -/
namespace Sharp
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

theorem sum_half_pow (J : ℕ) : ∑ j ∈ range J, (1 / (2 : ℝ) ^ j) ≤ 2 := by
  have h : ∑ j ∈ range J, (1 / (2 : ℝ) ^ j) = 2 - 2 / 2 ^ J := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [h]
  have : 0 ≤ (2 : ℝ) / 2 ^ J := by positivity
  linarith

/-- The arithmetic of §8.1. Here `s = √η`, `x` is the budget of each absolute error and `G` is
`2dφ₀`. -/
theorem budget {A B C₂ G e K s x ξ α η₀ R : ℝ} {J : ℕ} {p₁ p₃ p₄ p₅ p₆ : ℝ} {p₂ m : ℕ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₂) (hG : 0 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hK : K = 1 / e) (hξ : ξ = e ^ 2) (hs : 0 ≤ s) (hx : x ≤ e * s) (hx0 : 0 ≤ x)
    (hα : α ≤ 1 + e) (hη0 : 0 < η₀) (hη : η₀ ^ 2 ≤ e * s) (hJ : 1 / η₀ ≤ 2 ^ J * K)
    (hm : ∑ j ∈ range J, m j ≤ x) (hm0 : ∀ j, 0 ≤ m j)
    (h1 : p₁ ≤ x + x) (h2 : ∀ j, p₂ j ≤ C₂ * (2 * (2 ^ j * K)) * s + m j)
    (h3 : p₃ ≤ e * s + x) (h4 : p₄ ≤ x) (h5 : p₅ ≤ α * (G / 2) * s + x)
    (h6 : p₆ ≤ C₂ * K * s + x)
    (hR : R = A * p₁ + ∑ j ∈ range J, B / (2 ^ j * K) ^ 2 * p₂ j + B / (2 ^ J * K) ^ 2 +
      A * p₃ + A * p₄ + 2 * p₅ + 4 * ξ * p₆) :
    R ≤ s * (G + (5 * A + 4 * B * C₂ + 2 * B + G + 6 + 4 * C₂) * e) := by
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ he]; linarith
  have hKe : 1 / K = e := by rw [hK]; field_simp
  have t2 : ∑ j ∈ range J, B / (2 ^ j * K) ^ 2 * p₂ j ≤ 4 * B * C₂ * (e * s) + B * (e * s) := by
    have hj : ∀ j ∈ range J, B / (2 ^ j * K) ^ 2 * p₂ j ≤
        2 * B * C₂ * (e * s) * (1 / 2 ^ j) + B * m j := by
      intro j _
      have hk : 1 ≤ 2 ^ j * K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK1
      have hk0 : 0 < 2 ^ j * K := by linarith
      refine (mul_le_mul_of_nonneg_left (h2 j) (by positivity)).trans ?_
      rw [mul_add]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right ?_ (hm0 j))
      · rw [← hKe]; field_simp
      · exact div_le_self hB (one_le_pow₀ hk)
    refine (sum_le_sum hj).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have q1 := mul_le_mul_of_nonneg_left (sum_half_pow J)
      (by positivity : 0 ≤ 2 * B * C₂ * (e * s))
    have q2 := mul_le_mul_of_nonneg_left (hm.trans hx) hB
    linarith
  have t3 : B / (2 ^ J * K) ^ 2 ≤ B * (e * s) := by
    have hk0 : 0 < 2 ^ J * K := lt_of_lt_of_le (by positivity) hJ
    have h7 : 1 / (2 ^ J * K) ≤ η₀ := by
      rw [div_le_iff₀ hk0]
      rw [div_le_iff₀ hη0] at hJ; linarith
    have h8 := pow_le_pow_left₀ (by positivity) h7 2
    have : B / (2 ^ J * K) ^ 2 = B * (1 / (2 ^ J * K)) ^ 2 := by rw [one_div_pow]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (h8.trans hη) hB
  have t1 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hx hx)) hA
  have t4 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl hx)) hA
  have t5 := mul_le_mul_of_nonneg_left (h4.trans hx) hA
  have t6 : α * (G / 2) * s ≤ (1 + e) * (G / 2) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα (by linarith)) hs
  have t7 : 4 * ξ * p₆ ≤ 4 * C₂ * (e * s) + 4 * (e * s) := by
    have h7 := mul_le_mul_of_nonneg_left h6 (by rw [hξ]; positivity : 0 ≤ 4 * ξ)
    refine h7.trans ?_
    have h8 : 4 * ξ * (C₂ * K * s + x) = 4 * C₂ * (e * s) + 4 * e ^ 2 * x := by
      rw [hξ, hK]; field_simp
    rw [h8]
    have h9 : e ^ 2 * x ≤ 1 * x := mul_le_mul_of_nonneg_right (pow_le_one₀ he.le he1) hx0
    linarith
  rw [hR]
  linarith

theorem self_le_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem sqrt_one_add_sq_le {β e : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ e) : Real.sqrt (1 + β ^ 2) ≤ 1 + e :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem last_step {G C e : ℝ} (_hG : 0 ≤ G) (hC : 0 ≤ C) (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    (1 + e) * (G + C * e) ≤ G + (G + 2 * C) * e := by
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC h0)
  linarith

set_option maxHeartbeats 1600000 in
theorem regular_upper_of {d : ℕ} (hd : 1 ≤ d) (hS : Mesh.ScaleSelection) (hT : SmoothTransfer)
    (hI : SliceInfluences) (hP : PlanarUniform d) : RegularUpper d := by
  obtain ⟨C₁, hC₁, h1⟩ := small_norm_of hT d hd
  obtain ⟨C₂, hC₂, h2⟩ := small_ratio_of hT d hd
  obtain ⟨C₄, hC₄, h4⟩ := large_influence_of hI d hd
  have h3 := not_planar_of hT d hd
  have h5 := score_bound_of hT d hd
  obtain ⟨D, hD, hdis⟩ := displacement d
  set A := coarseConstant d
  set B := largeConstant d
  have hA : 0 ≤ A := by linarith [coarseConstant_ge_one hd]
  have hB : 0 ≤ B := largeConstant_nonneg hd
  set G : ℝ := d * Real.sqrt (2 / Real.pi) with hG
  have hG0 : 0 ≤ G := by positivity
  have hGφ : G / 2 = d * gphi 0 := by
    have : Real.sqrt (2 / Real.pi) = 2 * gphi 0 := cstar_eq
    rw [hG, this]; ring
  set C' := 5 * A + 4 * B * C₂ + 2 * B + G + 6 + 4 * C₂ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨G + 2 * C', by positivity, fun e he he4 => ?_⟩
  have he1 : e ≤ 1 := by linarith
  set K := 1 / e with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ he]; linarith
  have hK0 : 0 < K := by linarith
  set ξ := e ^ 2 with hξ
  have hξ0 : 0 < ξ := by positivity
  set β := min e ((ξ / D) ^ 2) with hβ
  have hβ0 : 0 < β := lt_min he (by positivity)
  have hβe : β ≤ e := min_le_left _ _
  have hβ1 : β ≤ 1 := hβe.trans he1
  have hsβ : D * Real.sqrt β ≤ ξ := by
    have : Real.sqrt β ≤ ξ / D := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ξ / D)]; exact Real.sqrt_le_sqrt (min_le_right _ _)
    rw [le_div_iff₀ hD] at this; linarith
  obtain ⟨θ, ℓ, δ, τ', hθ, hθ1, hℓ, hδ, hδ1, hτ', hτ'1, hpl⟩ := hP ξ β hξ0 hβ0 hβ1
    fun h hh hhd => by have := (hdis h hh hhd β hβ0 hβ1).2; linarith
  obtain ⟨η₀, hη₀, hsc⟩ := hS d hd (δ / 2) e (by positivity) (by linarith) he (by linarith)
  set x := e * Real.sqrt η₀ with hx
  have hs0 : 0 < Real.sqrt η₀ := Real.sqrt_pos.2 hη₀
  have hx0 : 0 < x := by positivity
  set a := (x / C₁) ^ (4 * d) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : C₁ * a ^ (1 / (4 * d : ℝ)) = x := by
    have h : a ^ (1 / (4 * d : ℝ)) = x / C₁ := by
      have := Real.pow_rpow_inv_natCast (x := x / C₁) (n := 4 * d) (by positivity) (by omega)
      rw [one_div]; push_cast at this; exact this
    rw [h]; field_simp
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / η₀) (by norm_num : (1 : ℝ) < 2)
  have hJ' : 1 / η₀ ≤ 2 ^ J * K := hJ.le.trans (le_mul_of_one_le_right (by positivity) hK1)
  have hk (j : ℕ) : 1 ≤ 2 * (2 ^ j * K) := by
    have : 1 ≤ 2 ^ j * K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hK1
    linarith
  obtain ⟨K₁, hK₁, b1⟩ := h1 a ha0
  have h2' := fun j => h2 a (2 * (2 ^ j * K)) ha0 (hk j)
  choose K₂ hK₂ b2 using h2'
  obtain ⟨K₃, hK₃, b3⟩ := h3 a K δ ha0 hK0 hδ
  obtain ⟨K₅, hK₅, b5⟩ := h5 a β θ ℓ ha0 hθ hθ1 hℓ
  obtain ⟨K₆, hK₆, b6⟩ := h2 a K ha0 hK1
  have hS2 : 0 ≤ ∑ j ∈ range J, K₂ j := sum_nonneg fun j _ => (hK₂ j).le
  set Kt := K₁ + (∑ j ∈ range J, K₂ j) + K₃ + K₅ + K₆ with hKt
  have hKt0 : 0 < Kt := by positivity
  set τ := min (1 / 2) (min ((x / Kt) ^ 2) (x * (τ' * a) ^ 2 / C₄)) with hτ
  have hτ0 : 0 < τ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsτ : Kt * Real.sqrt τ ≤ x := by
    have : Real.sqrt τ ≤ x / Kt := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ x / Kt)]
      exact Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hKt0] at this; linarith
  have hτ4 : C₄ * τ / (τ' * a) ^ 2 ≤ x := by
    have : τ ≤ x * (τ' * a) ^ 2 / C₄ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hC₄] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hr0 := Real.sqrt_nonneg τ
  have part : ∀ k, 0 ≤ k → k ≤ Kt → k * Real.sqrt τ ≤ x := fun k _ hk =>
    (mul_le_mul_of_nonneg_right hk hr0).trans hsτ
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 / e ^ 2 / η₀)
  refine ⟨τ, n₀, hτ0, hτ1, fun n hn P hreg => ?_⟩
  obtain ⟨η, hη, hηe, hnp⟩ := hsc n P hreg.degree
  have hη0 : 0 < η := hη₀.trans_le hη
  have hη1 : η < 1 := by linarith
  set s := Real.sqrt η with hs
  have hss : Real.sqrt η₀ ≤ s := Real.sqrt_le_sqrt hη
  have hs' : 0 ≤ s := Real.sqrt_nonneg _
  have hxs : x ≤ e * s := mul_le_mul_of_nonneg_left hss he.le
  have hη2 : η₀ ^ 2 ≤ e * s := by
    have e3 : η₀ ≤ Real.sqrt η₀ := self_le_sqrt hη₀.le (hη.trans hη1.le)
    calc η₀ ^ 2 = η₀ * η₀ := pow_two _
      _ ≤ e * s := mul_le_mul (hη.trans hηe) (e3.trans hss) hη₀.le he.le
  let c : Par := ⟨A, B, K, a, δ, τ', β, θ, ℓ, ξ, J⟩
  have hmain : costAvg η P ≤ bavg η P (fun q => charge c q) := by
    refine costAvg_le hη0.le hη1.le P fun T z => ?_
    rw [← rename_rslice]
    refine le_trans ?_ (charge_rename c hA (freeInc_injective T) _)
    exact cost_le_charge hd c rfl rfl hK0 hθ hξ0.le _ (multi_rslice T z hreg.multi)
      ((totalDegree_rslice T z P).trans hreg.degree) fun hpr hir =>
      hpl T.card _ (multi_rslice T z hreg.multi) ((totalDegree_rslice T z P).trans hreg.degree)
        hpr hir
  have hα : Real.sqrt (1 + β ^ 2) ≤ 1 + e := sqrt_one_add_sq_le hβ0.le hβe
  have hb := budget (A := A) (B := B) (C₂ := C₂) (G := G) (J := J) (m := fun j => K₂ j * Real.sqrt τ)
    hA hB hC₂.le hG0 he he1 hK hξ hs' hxs hx0.le hα hη₀ hη2 hJ'
    (by rw [← sum_mul]; exact part _ hS2 (by rw [hKt]; linarith))
    (fun j => mul_nonneg (hK₂ j).le hr0)
    ((b1 P τ η hreg hτ0 hτ1.le hη0 hη1).trans
      (add_le_add ha1.le (part _ hK₁.le (by rw [hKt]; linarith))))
    (fun j => b2 j P τ η hreg hτ0 hτ1.le hη0 hη1)
    ((b3 P τ η hreg hτ0 hτ1.le hη0 hη1).trans
      (add_le_add hnp (part _ hK₃.le (by rw [hKt]; linarith))))
    ((h4 P a τ' τ η ha0 hτ' hreg hτ0 hτ1.le hη0 hη1).trans hτ4)
    (((b5 P τ η hreg hτ0 hτ1.le hη0 hη1).trans
      (add_le_add le_rfl (part _ hK₅.le (by rw [hKt]; linarith)))).trans
        (le_of_eq (by rw [hGφ]; ring)))
    ((b6 P τ η hreg hτ0 hτ1.le hη0 hη1).trans
      (add_le_add le_rfl (part _ hK₆.le (by rw [hKt]; linarith))))
    (charge_avg c η P)
  have hnη : 1 / e ^ 2 ≤ n * η₀ := by
    rw [div_le_iff₀ hη₀] at hn₀
    exact hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hη₀.le)
  have hB' : 0 ≤ G + C' * e := by positivity
  refine (cost_from_avg hη₀ hη hη1.le he hB' hnη P (hmain.trans hb)).trans ?_
  exact mul_le_mul_of_nonneg_right (last_step hG0 hC'0 he.le he1) (Real.sqrt_nonneg _)

#print axioms regular_upper_of
end
end Sharp
