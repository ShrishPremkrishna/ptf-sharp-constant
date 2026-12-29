import Sharp.Lower.TestsFrame

/-! Tests in §7.3, cubic remainders of the norm, ratio and planarity tests along lines. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section
variable {ι : Type} [Fintype ι]

theorem frame_kappa {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (h : a ≤ A ^ 2) :
    0 ≤ a / A ^ 2 ∧ a / A ^ 2 ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 h⟩

theorem testNorm_line : TestsSpec.NormLine := by
  intro d a ha
  refine quartic_line (M := 8) ha (by norm_num) (fun P => testNorm a P)
    fun {ι} _ E G A hE hG hA haA gE gG hEG => ?_
  obtain ⟨h0, h1⟩ := frame_kappa ha hA haA
  set κ := a / A ^ 2 with hκ
  have haκ : a = κ * A ^ 2 := by rw [hκ]; field_simp
  refine ⟨![-2 + 6 * κ, 0, -4 + 6 * κ, 0, -2], fun i => ?_, fun τ => ?_⟩
  · fin_cases i <;> simp <;> (try rw [abs_le]) <;> (try constructor) <;> linarith
  · have hw := gsq_line hA gE gG hEG τ
    have hw0 : 0 < A ^ 2 + τ ^ 2 := by positivity
    show testNorm a (A • E + τ • G) = _
    unfold testNorm
    rw [one_sub_cut, hw, show gsq (A • E + τ • G) = A ^ 2 + τ ^ 2 - a by linarith]
    congr 1
    have e : qf ![-2 + 6 * κ, 0, -4 + 6 * κ, 0, -2] A τ =
        -2 * (A ^ 2 + τ ^ 2) ^ 2 + 6 * a * (A ^ 2 + τ ^ 2) := by
      rw [haκ]; simp [qf]; ring
    rw [e]
    field_simp
    ring

theorem testRatio_line : TestsSpec.RatioLine := by
  intro d a k ha hk
  set K₀ := 2 * (1 + k ^ 2) / (3 * k ^ 2) with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  refine quartic_line (M := K₀ * (8 * (1 + 4 * k ^ 2))) ha (by positivity) (fun P => testRatio a k P)
    fun {ι} _ E G A hE hG hA haA gE gG hEG => ?_
  obtain ⟨h0, h1⟩ := frame_kappa ha hA haA
  have m1 := gmean_sq_le E
  have m2 := gmean_sq_le G
  rw [gE] at m1
  rw [gG] at m2
  set κ := a / A ^ 2 with hκ
  have haκ : a = κ * A ^ 2 := by rw [hκ]; field_simp
  set x := gmean E
  set y := gmean G
  have hk2 : 0 < k ^ 2 := by positivity
  set q0 := 4 * k ^ 2 * (1 - κ) - (1 + 4 * k ^ 2) * x ^ 2 with hq0
  set q1 := -(2 * (1 + 4 * k ^ 2) * (x * y)) with hq1
  set q2 := 4 * k ^ 2 - (1 + 4 * k ^ 2) * y ^ 2 with hq2
  have b0 : |q0| ≤ 1 + 4 * k ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hk2.le h0, sq_nonneg x,
      mul_nonneg hk2.le (sq_nonneg x), mul_nonneg hk2.le (sub_nonneg.2 m1)]
  have b2 : |q2| ≤ 1 + 4 * k ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg y,
      mul_nonneg hk2.le (sq_nonneg y), mul_nonneg hk2.le (sub_nonneg.2 m2)]
  have b1 : |q1| ≤ 2 * (1 + 4 * k ^ 2) := by
    have : |x * y| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
    rw [hq1, abs_neg, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  refine ⟨fun i => K₀ * ![q0, q1, q0 + q2, q1, q2] i, fun i => ?_, fun τ => ?_⟩
  · rw [abs_mul, abs_of_nonneg hK0]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have b3 := abs_add_le q0 q2
    fin_cases i <;> simp <;> linarith
  · have hw := gsq_line hA gE gG hEG τ
    have hw0 : 0 < A ^ 2 + τ ^ 2 := by positivity
    show testRatio a k (A • E + τ • G) = _
    unfold testRatio
    rw [hw, ← hK₀, gvar, gmean_comb, show gsq (A • E + τ • G) = A ^ 2 + τ ^ 2 - a by linarith]
    congr 1
    have e : qf (fun i => K₀ * ![q0, q1, q0 + q2, q1, q2] i) A τ =
        K₀ * ((1 + 4 * k ^ 2) * (A ^ 2 + τ ^ 2 - a - (A * x + τ * y) ^ 2) - (A ^ 2 + τ ^ 2 - a)) *
          (A ^ 2 + τ ^ 2) := by
      rw [haκ, hq0, hq1, hq2]; simp [qf]; ring
    rw [e]
    field_simp
    rfl

/-! ### Gradient energies -/

theorem ip_sq_le (P Q : MvPolynomial ι ℝ) : ip P Q ^ 2 ≤ gsq P * gsq Q := by
  have h := discrim_le_zero (a := gsq Q) (b := 2 * ip P Q) (c := gsq P) fun t => by
    have h1 := gsq_nonneg ((1 : ℝ) • P + t • Q)
    rw [gsq_comb] at h1; nlinarith
  unfold discrim at h; nlinarith

theorem gram_comm (P : MvPolynomial ι ℝ) (i j : ι) : gram P i j = gram P j i := by
  classical exact ip_comm _ _

theorem gram_diag (P : MvPolynomial ι ℝ) (i : ι) : gram P i i = gsq (MvPolynomial.pderiv i P) := by
  classical exact (gsq_eq _).symm

theorem gramSq_eq (P : MvPolynomial ι ℝ) : gramSq P = ∑ i, ∑ j, gram P i j ^ 2 := by
  unfold gramSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [gram_comm P j i, pow_two]

theorem genergy_nonneg (P : MvPolynomial ι ℝ) : 0 ≤ genergy P := by
  unfold genergy Matrix.trace
  exact sum_nonneg fun i _ => by rw [Matrix.diag_apply, gram_diag]; exact gsq_nonneg _

theorem gramSq_nonneg (P : MvPolynomial ι ℝ) : 0 ≤ gramSq P := by
  rw [gramSq_eq]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

theorem gramSq_le (P : MvPolynomial ι ℝ) : gramSq P ≤ genergy P ^ 2 := by
  rw [gramSq_eq]
  unfold genergy Matrix.trace
  rw [pow_two, sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, gram_diag, gram_diag]
  exact ip_sq_le _ _

theorem genergy_le {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.totalDegree ≤ d) :
    genergy P ≤ d * gsq P := by
  classical
  refine (trace_bounds d P hP).2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  unfold gvar; linarith [sq_nonneg (gmean P)]

/-- The numerator of the planarity test. -/
def planarN (δ : ℝ) (P : MvPolynomial ι ℝ) : ℝ := (1 - δ / 2) * genergy P ^ 2 - gramSq P

theorem planarN_abs {d : ℕ} (δ : ℝ) {P : MvPolynomial ι ℝ} (hP : P.totalDegree ≤ d) :
    |planarN δ P| ≤ (|1 - δ / 2| + 1) * (d * gsq P) ^ 2 := by
  have h1 := pow_le_pow_left₀ (genergy_nonneg P) (genergy_le hP) 2
  have h2 := gramSq_nonneg P
  have h3 := gramSq_le P
  unfold planarN
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (genergy P)), abs_of_nonneg h2, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h3.trans h1)

/-- The numerator is a quartic form on each plane. -/
theorem planarN_form (δ : ℝ) (E G : MvPolynomial ι ℝ) :
    ∃ k : Fin 5 → ℝ, ∀ u v : ℝ, planarN δ (u • E + v • G) = qf k u v := by
  let a : ι → ι → ℝ := fun i j => gram E i j
  let g : ι → ι → ℝ := fun i j => gram G i j
  let x : ι → ι → ℝ := fun i j => ip (MvPolynomial.pderiv i E) (MvPolynomial.pderiv j G) +
    ip (MvPolynomial.pderiv i G) (MvPolynomial.pderiv j E)
  have hg : ∀ (u v : ℝ) (i j : ι), gram (u • E + v • G) i j =
      u ^ 2 * a i j + u * v * x i j + v ^ 2 * g i j := by
    intro u v i j
    show ip (MvPolynomial.pderiv i (u • E + v • G)) (MvPolynomial.pderiv j (u • E + v • G)) = _
    simp only [map_add, Derivation.map_smul]
    rw [ip_comb, ip_comb', ip_comb']
    show _ = u ^ 2 * ip (MvPolynomial.pderiv i E) (MvPolynomial.pderiv j E) + u * v * (_ + _) +
      v ^ 2 * ip (MvPolynomial.pderiv i G) (MvPolynomial.pderiv j G)
    ring
  have hT : ∀ u v : ℝ, genergy (u • E + v • G) =
      u ^ 2 * (∑ i, a i i) + u * v * (∑ i, x i i) + v ^ 2 * ∑ i, g i i := by
    intro u v
    unfold genergy Matrix.trace
    simp only [Matrix.diag_apply, hg, sum_add_distrib, mul_sum]
  have hS : ∀ u v : ℝ, gramSq (u • E + v • G) =
      u ^ 4 * (∑ i, ∑ j, a i j ^ 2) + u ^ 3 * v * (∑ i, ∑ j, 2 * (a i j * x i j)) +
      u ^ 2 * v ^ 2 * (∑ i, ∑ j, (x i j ^ 2 + 2 * (a i j * g i j))) +
      u * v ^ 3 * (∑ i, ∑ j, 2 * (x i j * g i j)) + v ^ 4 * ∑ i, ∑ j, g i j ^ 2 := by
    intro u v
    rw [gramSq_eq]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hg]; ring
  set s := 1 - δ / 2 with hs
  set A0 := ∑ i, a i i
  set X0 := ∑ i, x i i
  set G0 := ∑ i, g i i
  refine ⟨![s * A0 ^ 2 - ∑ i, ∑ j, a i j ^ 2, s * (2 * A0 * X0) - ∑ i, ∑ j, 2 * (a i j * x i j),
    s * (X0 ^ 2 + 2 * A0 * G0) - ∑ i, ∑ j, (x i j ^ 2 + 2 * (a i j * g i j)),
    s * (2 * X0 * G0) - ∑ i, ∑ j, 2 * (x i j * g i j), s * G0 ^ 2 - ∑ i, ∑ j, g i j ^ 2],
    fun u v => ?_⟩
  unfold planarN
  rw [hT, hS]
  simp only [qf, Matrix.cons_val]
  ring

/-- Coefficients of a bounded quartic form are bounded. -/
theorem qf_coef {k : Fin 5 → ℝ} {M : ℝ} (h : ∀ u v : ℝ, |qf k u v| ≤ M * (u ^ 2 + v ^ 2) ^ 2) :
    ∀ i, |k i| ≤ 40 * M := by
  have h1 := abs_le.1 (h 1 0)
  have h2 := abs_le.1 (h 0 1)
  have h3 := abs_le.1 (h 1 1)
  have h4 := abs_le.1 (h 1 (-1))
  have h5 := abs_le.1 (h 2 1)
  unfold qf at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  intro i
  rw [abs_le]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith

theorem testPlanar_line : TestsSpec.PlanarLine := by
  intro d a K δ ha hK hδ
  set K₀ := 8 * (1 + K ^ 2) ^ 2 / δ with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  set M₀ := (|1 - δ / 2| + 1) * (d : ℝ) ^ 2 with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  refine quartic_line (M := K₀ * (40 * M₀)) ha (by positivity) (fun P => testPlanar a K δ P)
    fun {ι} _ E G A hE hG hA haA gE gG hEG => ?_
  obtain ⟨k, hk⟩ := planarN_form δ E G
  have hb : ∀ u v : ℝ, |qf k u v| ≤ M₀ * (u ^ 2 + v ^ 2) ^ 2 := by
    intro u v
    have hd : (u • E + v • G).totalDegree ≤ d := (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_smul_le _ _).trans hE)
        ((MvPolynomial.totalDegree_smul_le _ _).trans hG))
    have h1 := planarN_abs δ hd
    have h2 : gsq (u • E + v • G) ≤ u ^ 2 + v ^ 2 := by
      rw [gsq_comb, gE, gG, hEG]
      nlinarith [mul_nonneg (sq_nonneg u) (frame_kappa ha hA haA).1]
    rw [← hk]
    refine h1.trans ?_
    rw [hM₀, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gsq_nonneg _) h2 2) (by positivity)
  refine ⟨fun i => K₀ * k i, fun i => ?_, fun τ => ?_⟩
  · rw [abs_mul, abs_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_left (qf_coef hb i) hK0
  · show testPlanar a K δ (A • E + τ • G) = _
    unfold testPlanar
    rw [gsq_line hA gE gG hEG τ, ← hK₀]
    congr 1
    have h := hk A τ
    unfold planarN at h
    rw [h, ← mul_div_assoc]
    congr 1
    unfold qf; ring

end
end Sharp
