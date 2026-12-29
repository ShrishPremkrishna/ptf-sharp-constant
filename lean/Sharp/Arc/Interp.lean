import Sharp.Arc.Trig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lemma 1.3: interpolation on an arc, and large values on a subset of an arc. -/
namespace Sharp
open Polynomial MeasureTheory Set
noncomputable section

/-- Lagrange interpolation in the form needed here. -/
theorem eval_eq_lagrange {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) (z : Fin (n + 1) → ℂ)
    (hz : Function.Injective z) (w : ℂ) :
    p.eval w = ∑ j, p.eval (z j) * ∏ k ∈ Finset.univ.erase j, ((w - z k) / (z j - z k)) := by
  classical
  let q : ℂ[X] := p - ∑ j, C (p.eval (z j)) *
    ∏ k ∈ Finset.univ.erase j, (C ((z j - z k)⁻¹) * (X - C (z k)))
  have hev (x : ℂ) : q.eval x = p.eval x -
      ∑ j, p.eval (z j) * ∏ k ∈ Finset.univ.erase j, ((x - z k) / (z j - z k)) := by
    simp only [q, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_X]
    simp only [div_eq_inv_mul]
  have hq : q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hz (fun i => ?_) ?_
    · rw [hev, Finset.sum_eq_single i, Finset.prod_eq_one, mul_one, sub_self]
      · intro k hk
        exact div_self (sub_ne_zero.2 fun h => (Finset.mem_erase.1 hk).1 (hz h).symm)
      · intro j _ hj
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩), mul_zero]
        simp
      · simp
    · rw [Fintype.card_fin]
      refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le hp ?_))
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans ?_
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      · simp
  have := hev w
  rw [hq, eval_zero] at this
  exact (sub_eq_zero.1 this.symm)

theorem norm_circle_sub (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ = |2 * Real.sin ((a - b) / 2)| := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_circle, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

/-- Interpolation with arbitrary bounds for the chord lengths. -/
theorem IsTrig.interp {m : ℕ} {f : ℝ → ℝ} (hf : IsTrig m f) (v : Fin (2 * m + 1) → ℝ)
    {lo hi M u : ℝ} (hlo : 0 < lo) (hM : ∀ j, |f (v j)| ≤ M)
    (hsep : ∀ i j, i ≠ j → lo ≤ |2 * Real.sin ((v i - v j) / 2)|)
    (hu : ∀ k, |2 * Real.sin ((u - v k) / 2)| ≤ hi) :
    |f u| ≤ (2 * m + 1) * (hi / lo) ^ (2 * m) * M := by
  classical
  obtain ⟨p, hp, he⟩ := hf
  have hn (x : ℝ) : ‖p.eval (Complex.exp (Complex.I * x))‖ = |f x| := by
    rw [← he, norm_mul, norm_pow, norm_circle, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hz : Function.Injective fun j => Complex.exp (Complex.I * v j) := by
    intro i j hij
    by_contra hne
    have h1 := hsep i j hne
    rw [← norm_circle_sub, sub_eq_zero.2 hij, norm_zero] at h1
    exact hlo.not_ge h1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hhi : 0 ≤ hi := (abs_nonneg _).trans (hu 0)
  rw [← hn, eval_eq_lagrange p hp _ hz]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (2 * m + 1))),
      ‖p.eval (Complex.exp (Complex.I * v j)) * ∏ k ∈ Finset.univ.erase j,
        ((Complex.exp (Complex.I * u) - Complex.exp (Complex.I * v k)) /
          (Complex.exp (Complex.I * v j) - Complex.exp (Complex.I * v k)))‖ ≤
        M * (hi / lo) ^ (2 * m) := by
    intro j _
    rw [norm_mul, hn, norm_prod]
    refine mul_le_mul (hM j) ?_ (by positivity) hM0
    have hc : (Finset.univ.erase j).card = 2 * m := by simp
    have hpow : (hi / lo) ^ (2 * m) = ∏ _k ∈ Finset.univ.erase j, hi / lo := by
      rw [Finset.prod_const, hc]
    rw [hpow]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => ?_
    rw [norm_div, norm_circle_sub, norm_circle_sub]
    exact div_le_div₀ hhi (hu k) hlo (hsep j k (Finset.mem_erase.1 hk).1.symm)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Vector form, through norming functionals. -/
theorem IsTrigV.interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : ℝ → E} (hf : IsTrigV m f) (v : Fin (2 * m + 1) → ℝ)
    {lo hi M u : ℝ} (hlo : 0 < lo) (hM : ∀ j, ‖f (v j)‖ ≤ M)
    (hsep : ∀ i j, i ≠ j → lo ≤ |2 * Real.sin ((v i - v j) / 2)|)
    (hu : ∀ k, |2 * Real.sin ((u - v k) / 2)| ≤ hi) :
    ‖f u‖ ≤ (2 * m + 1) * (hi / lo) ^ (2 * m) * M := by
  obtain ⟨L, hL, hLu⟩ := exists_dual_vector'' ℝ (f u)
  have h := IsTrig.interp (hf L) v (M := M) hlo (fun j => ?_) hsep hu
  · rw [hLu] at h
    simpa using h
  · have := (L.le_opNorm (f (v j))).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    rw [one_mul] at this
    exact this.trans (hM j)

theorem abs_two_sin_half_le (x : ℝ) : |2 * Real.sin (x / 2)| ≤ |x| := by
  rw [abs_mul, abs_two]
  have := Real.abs_sin_le_abs (x := x / 2)
  rw [abs_div, abs_two] at this
  linarith

theorem le_abs_two_sin_half {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 / Real.pi * |x| ≤ |2 * Real.sin (x / 2)| := by
  have h0 : 0 ≤ |x| / 2 := by positivity
  have h := Real.mul_le_sin h0 (by linarith)
  have h1 : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · rw [h, neg_div, Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  rw [abs_mul, abs_two, h1]
  linarith

theorem abs_sub_le_of_mem_arc {a t x y : ℝ} (hx : x ∈ Icc a (a + t)) (hy : y ∈ Icc a (a + t)) :
    |x - y| ≤ t := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- First estimate of Lemma 1.3. -/
theorem arc_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℝ → E) (hf : IsTrigV m f) (a t s M : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 < s) (v : Fin (2 * m + 1) → ℝ) (hv : ∀ j, v j ∈ Icc a (a + t))
    (hsep : ∀ i j, i ≠ j → s * t ≤ |v i - v j|) (hM : ∀ j, ‖f (v j)‖ ≤ M)
    (u : ℝ) (hu : u ∈ Icc a (a + t)) :
    ‖f u‖ ≤ (2 * m + 1) * (Real.pi / (2 * s)) ^ (2 * m) * M := by
  have hpi := Real.pi_pos
  have h := hf.interp v (lo := 2 / Real.pi * (s * t)) (hi := t) (u := u) (by positivity) hM
    (fun i j hij => ?_) fun k => (abs_two_sin_half_le _).trans (abs_sub_le_of_mem_arc hu (hv k))
  · convert h using 3
    field_simp
  · refine le_trans ?_ (le_abs_two_sin_half ?_)
    · exact mul_le_mul_of_nonneg_left (hsep i j hij) (by positivity)
    · linarith [abs_sub_le_of_mem_arc (hv i) (hv j), Real.two_le_pi]

/-- Greedy choice of separated points in a set of large outer measure. -/
theorem exists_separated (A : Set ℝ) (N : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (h : ENNReal.ofReal (2 * N * r) < volume A) :
    ∃ v : Fin N → ℝ, (∀ j, v j ∈ A) ∧ ∀ i j, i ≠ j → r < |v i - v j| := by
  induction N with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ N ih =>
    obtain ⟨v, hv, hsep⟩ := ih (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by
      push_cast; nlinarith)) h)
    have hx : ∃ x ∈ A, ∀ j, r < |x - v j| := by
      by_contra hno
      push Not at hno
      have hsub : A ⊆ ⋃ j, Metric.closedBall (v j) r := fun x hx => by
        obtain ⟨j, hj⟩ := hno x hx
        exact mem_iUnion.2 ⟨j, by rwa [Metric.mem_closedBall, Real.dist_eq]⟩
      refine h.not_ge ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
      rw [tsum_fintype]
      simp only [Real.volume_closedBall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith
    obtain ⟨x, hxA, hx⟩ := hx
    refine ⟨Fin.cons x v, fun j => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hxA
      · simpa using hv j
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro _
        simpa using hx j
      · intro _
        rw [abs_sub_comm]
        simpa using hx i
      · intro hij
        simpa using hsep i j fun h => hij (by rw [h])

/-- Second estimate of Lemma 1.3. -/
theorem exists_large_on_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℝ → E) (hf : IsTrigV m f) (a t p : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p)
    (A : Set ℝ) (hA : A ⊆ Icc a (a + t)) (hvol : ENNReal.ofReal (p * t) ≤ volume A) :
    ∃ v ∈ A, ∀ u ∈ Icc a (a + t),
      ‖f u‖ ≤ (2 * m + 1) * (3 * Real.pi * (2 * m + 1) / (2 * p)) ^ (2 * m) * ‖f v‖ := by
  have hN : (0 : ℝ) < 2 * m + 1 := by positivity
  obtain ⟨v, hvA, hsep⟩ := exists_separated A (2 * m + 1) (p / (3 * (2 * m + 1)) * t)
    (by positivity) (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by
      push_cast
      have h3 : 2 * (2 * (m : ℝ) + 1) * (p / (3 * (2 * m + 1)) * t) = 2 / 3 * (p * t) := by
        field_simp
      rw [h3]
      nlinarith [mul_pos hp ht])) hvol)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f (v j)‖)
    Finset.univ_nonempty
  refine ⟨v j, hvA j, fun u hu => ?_⟩
  have h := arc_interp m f hf a t (p / (3 * (2 * m + 1))) ‖f (v j)‖ ht ht1 (by positivity) v
    (fun j => hA (hvA j)) (fun i j hij => (hsep i j hij).le)
    (fun i => hj i (Finset.mem_univ i)) u hu
  convert h using 3
  field_simp

end
end Sharp
