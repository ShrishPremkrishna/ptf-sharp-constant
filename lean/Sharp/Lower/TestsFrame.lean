import Sharp.Lower.TestsScalar
import Sharp.Arc.TestsSpec
import Sharp.Arc.Small

/-! Tests in §7.3, reduction of a line of polynomials to one orthonormal frame. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {ι : Type} [Fintype ι]

theorem ip_comb (u v : ℝ) (E G R : MvPolynomial ι ℝ) :
    ip (u • E + v • G) R = u * ip E R + v * ip G R := by
  classical rw [ip_add, ip_smul, ip_smul]

theorem ip_comb' (u v : ℝ) (E G R : MvPolynomial ι ℝ) :
    ip R (u • E + v • G) = u * ip R E + v * ip R G := by
  classical rw [ip_comm, ip_comb, ip_comm E, ip_comm G]

theorem gsq_comb (u v : ℝ) (E G : MvPolynomial ι ℝ) :
    gsq (u • E + v • G) = u ^ 2 * gsq E + 2 * (u * v) * ip E G + v ^ 2 * gsq G := by
  classical
  rw [gsq_eq, ip_comb, ip_comb', ip_comb', gsq_eq, gsq_eq, ip_comm G E]; ring

theorem gsq_nonneg (P : MvPolynomial ι ℝ) : 0 ≤ gsq P := integral_nonneg fun _ => sq_nonneg _

theorem gnorm_sq_gsq (P : MvPolynomial ι ℝ) : gnorm P ^ 2 = gsq P := gnorm_sq P

theorem gmean_eq_ip (P : MvPolynomial ι ℝ) : gmean P = ip P 1 := by
  unfold gmean ip; simp

theorem gmean_comb (u v : ℝ) (E G : MvPolynomial ι ℝ) :
    gmean (u • E + v • G) = u * gmean E + v * gmean G := by
  rw [gmean_eq_ip, ip_comb, ← gmean_eq_ip, ← gmean_eq_ip]

theorem gmean_sq_le (P : MvPolynomial ι ℝ) : gmean P ^ 2 ≤ gsq P := by
  classical
  have h := gvar_nonneg P
  unfold gvar at h; linarith

/-- It is enough to treat lines `A•E + τ•G` with `G` a unit vector orthogonal to `E`. -/
theorem line_of_frame {d : ℕ} {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (F : ∀ {ι : Type} [Fintype ι], MvPolynomial ι ℝ → ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (E G : MvPolynomial ι ℝ) (A : ℝ), E.totalDegree ≤ d →
      G.totalDegree ≤ d → 0 < A → a ≤ A ^ 2 → gsq E = 1 - a / A ^ 2 → gsq G = 1 → ip E G = 0 →
      Test (fun τ => F (A • E + τ • G)) L) : TestsSpec.LineTest d F := by
  refine ⟨L, hL, fun {ι} _ P H hP hH => ?_⟩
  classical
  by_cases h0 : H = 0
  · subst h0
    simp only [smul_zero, add_zero]
    exact (test_const _).mono (mul_nonneg hL (pow_nonneg (gnorm_nonneg _) 3))
  have hN := gnorm_pos h0
  set N := gnorm H with hNdef
  have hN2 : N ^ 2 = gsq H := gnorm_sq H
  set G : MvPolynomial ι ℝ := N⁻¹ • H with hG
  have gG : gsq G = 1 := by
    rw [gsq_eq, hG, ip_smul, ip_comm, ip_smul, ← gsq_eq, ← hN2]; field_simp
  set c₀ := ip P G with hc₀
  set P0 : MvPolynomial ι ℝ := P - c₀ • G with hP0
  have hdG : G.totalDegree ≤ d := (MvPolynomial.totalDegree_smul_le _ _).trans hH
  have hdP0 : P0.totalDegree ≤ d := (MvPolynomial.totalDegree_sub _ _).trans
    (max_le hP ((MvPolynomial.totalDegree_smul_le _ _).trans hdG))
  have hort : ip P0 G = 0 := by
    have : P0 = (1 : ℝ) • P + (-c₀) • G := by rw [hP0, one_smul, neg_smul, sub_eq_add_neg]
    rw [this, ip_comb, ← gsq_eq, gG, ← hc₀]; ring
  set A := Real.sqrt (gsq P0 + a) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by linarith [gsq_nonneg P0])
  have hA2 : A ^ 2 = gsq P0 + a := Real.sq_sqrt (by linarith [gsq_nonneg P0])
  have ht := (h (A⁻¹ • P0) G A ((MvPolynomial.totalDegree_smul_le _ _).trans hdP0) hdG hA0
    (by linarith [gsq_nonneg P0]) (by
      rw [gsq_eq, ip_smul, ip_comm, ip_smul, ← gsq_eq]
      have : gsq P0 = A ^ 2 - a := by linarith
      rw [this]; field_simp) gG (by rw [ip_smul, hort, mul_zero])).affine hN.le c₀
  have e : (fun t : ℝ => F (P + t • H)) = fun t => F (A • (A⁻¹ • P0) + (N * t + c₀) • G) := by
    funext t
    congr 1
    rw [smul_smul, mul_inv_cancel₀ hA0.ne', one_smul, add_smul, hP0, mul_comm N t, hG,
      smul_smul (t * N), mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]
    abel
  rw [e]; exact ht

theorem qf_div (k : Fin 5 → ℝ) {A : ℝ} (hA : 0 < A) (τ : ℝ) :
    qf k A τ / (A ^ 2 + τ ^ 2) ^ 2 = qf k (fc A τ) (fs A τ) := by
  have h := fr_pos hA τ
  have h2 := fr_sq hA τ
  have e : (A ^ 2 + τ ^ 2) ^ 2 = Real.sqrt (A ^ 2 + τ ^ 2) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
  rw [e]
  unfold qf fc fs
  field_simp

/-- Tests given by the cutoff of a quartic form over `(‖P‖²+a)²`. -/
theorem quartic_line {d : ℕ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (F : ∀ {ι : Type} [Fintype ι], MvPolynomial ι ℝ → ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (E G : MvPolynomial ι ℝ) (A : ℝ), E.totalDegree ≤ d →
      G.totalDegree ≤ d → 0 < A → a ≤ A ^ 2 → gsq E = 1 - a / A ^ 2 → gsq G = 1 → ip E G = 0 →
      ∃ k : Fin 5 → ℝ, (∀ i, |k i| ≤ M) ∧
        ∀ τ, F (A • E + τ • G) = cut (qf k A τ / (A ^ 2 + τ ^ 2) ^ 2)) :
    TestsSpec.LineTest d F := by
  obtain ⟨N, hN, hq⟩ := gr_quartic
  obtain ⟨B, hB, hc⟩ := cut_derivs
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  refine line_of_frame (L := 6 * B * ((N * M + 1) * (1 / Real.sqrt a)) ^ 3) ha (by positivity) F
    fun {ι} _ E G A hE hG hA haA gE gG hEG => ?_
  obtain ⟨k, hk, hF⟩ := h E G A hE hG hA haA gE gG hEG
  have hAX : 1 / A ≤ 1 / Real.sqrt a :=
    one_div_le_one_div_of_le hs ((Real.sqrt_le_left hA.le).2 haA)
  have e : (fun τ => F (A • E + τ • G)) = fun τ => cut (qf k (fc A τ) (fs A τ)) :=
    funext fun τ => by rw [hF, qf_div k hA]
  rw [e]
  exact ((hq A _ M k hA hAX hM hk).comp contDiff_cut hc (by positivity) (by positivity)).test

/-- The norm along a frame line. -/
theorem gsq_line {E G : MvPolynomial ι ℝ} {a A : ℝ} (hA : 0 < A) (gE : gsq E = 1 - a / A ^ 2)
    (gG : gsq G = 1) (h : ip E G = 0) (τ : ℝ) : gsq (A • E + τ • G) + a = A ^ 2 + τ ^ 2 := by
  rw [gsq_comb, gE, gG, h]; field_simp; ring

end
end Sharp
