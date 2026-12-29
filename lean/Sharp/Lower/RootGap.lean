import Sharp.Lower.TreeStatements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! §3.3, first step. A real polynomial near a point at distance at least `Δ` from all its
complex roots. -/
namespace Sharp
open Polynomial Finset
noncomputable section

/-- All complex roots of `h` are at distance at least `Δ` from `μ`. -/
def Far (h : ℝ[X]) (Δ μ : ℝ) : Prop :=
  ∀ r ∈ (h.map (algebraMap ℝ ℂ)).roots, Δ ≤ ‖(μ : ℂ) - r‖

theorem cRoots_card (h : ℝ[X]) : (h.map (algebraMap ℝ ℂ)).roots.card = h.natDegree := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective h]
  exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm

/-- Factorization over the complex numbers, at a real point. -/
theorem abs_eval_eq (h : ℝ[X]) (x : ℝ) : ((h.eval x : ℝ) : ℂ) = (h.leadingCoeff : ℂ) *
    ((h.map (algebraMap ℝ ℂ)).roots.map fun r => (x : ℂ) - r).prod := by
  have h1 := (IsAlgClosed.splits (h.map (algebraMap ℝ ℂ))).eq_prod_roots
  have h2 : (h.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((h.eval x : ℝ) : ℂ) :=
    eval_map_algebraMap h (x : ℂ) |>.trans (aeval_algebraMap_apply ℂ x h)
  rw [← h2]
  conv_lhs => rw [h1]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map,
    leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
  simp

theorem prod_lower (s : Multiset ℂ) (μ : ℂ) {Δ : ℝ} (h0 : 0 ≤ Δ) (h : ∀ r ∈ s, Δ ≤ ‖μ - r‖) :
    Δ ^ s.card ≤ ‖(s.map fun r => μ - r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)

theorem prod_shift (s : Multiset ℂ) (μ e : ℂ) {Δ : ℝ} (h0 : 0 < Δ) (h : ∀ r ∈ s, Δ ≤ ‖μ - r‖) :
    ‖(s.map fun r => μ + e - r).prod - (s.map fun r => μ - r).prod‖ ≤
      ‖(s.map fun r => μ - r).prod‖ * ((1 + ‖e‖ / Δ) ^ s.card - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    have ha := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set P := (s.map fun r => μ - r).prod
    set P' := (s.map fun r => μ + e - r).prod
    set t := ‖e‖ / Δ
    have ht : 0 ≤ t := by positivity
    have he : ‖e‖ ≤ ‖μ - a‖ * t := by
      have : ‖e‖ = Δ * t := by simp only [t]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right ha ht
    have h1 : ‖μ + e - a‖ ≤ ‖μ - a‖ * (1 + t) := by
      have : μ + e - a = (μ - a) + e := by ring
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h2 : (μ + e - a) * P' - (μ - a) * P = (μ + e - a) * (P' - P) + e * P := by ring
    rw [h2, norm_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul h1 ih (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right he (norm_nonneg P)
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    rw [pow_succ]; ring

theorem eval_lower {d : ℕ} {h : ℝ[X]} (hd : h.natDegree ≤ d) {Δ μ : ℝ}
    (h0 : 0 < Δ) (h1 : Δ ≤ 1) (hf : Far h Δ μ) : |h.leadingCoeff| * Δ ^ d ≤ |h.eval μ| := by
  have h2 := congrArg norm (abs_eval_eq h μ)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ (prod_lower _ _ h0.le hf)
  rw [cRoots_card]
  exact pow_le_pow_of_le_one h0.le h1 hd

theorem one_add_pow_le (k : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1 + u) ^ k ≤ 1 + (2 ^ k - 1) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + u)
    have h4 : (2 ^ k - 1) * u * u ≤ (2 ^ k - 1) * u * 1 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) h0)
    rw [pow_succ, pow_succ]
    linarith

theorem shift_sq_le {k d : ℕ} (hk : k ≤ d) {u : ℝ} (h0 : 0 ≤ u) :
    ((1 + u) ^ k - 1) ^ 2 ≤ 4 ^ d * (u ^ 2 + u ^ (2 * d)) := by
  have h2 : (1 : ℝ) ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 + u) ^ k ≤ (1 + u) ^ d := pow_le_pow_right₀ (by linarith) hk
  have e4 : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rcases le_total u 1 with h1 | h1
  · have h4 := one_add_pow_le d h0 h1
    have h5 : (1 + u) ^ k - 1 ≤ 2 ^ d * u := by linarith
    have h6 := pow_le_pow_left₀ (by linarith) h5 2
    rw [mul_pow, ← e4] at h6
    have : (0 : ℝ) ≤ 4 ^ d * u ^ (2 * d) := by positivity
    linarith
  · have h5 : (1 + u) ^ k - 1 ≤ (2 * u) ^ d := by
      have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + u ≤ 2 * u) d
      linarith
    have h6 := pow_le_pow_left₀ (by linarith) h5 2
    rw [mul_pow, mul_pow, ← e4, ← pow_mul, mul_comm d 2] at h6
    have : (0 : ℝ) ≤ 4 ^ d * u ^ 2 := by positivity
    linarith

/-- Relative change of `h` after a shift by `s`. -/
theorem eval_shift {d : ℕ} {h : ℝ[X]} (hd : h.natDegree ≤ d) {Δ μ : ℝ} (h0 : 0 < Δ)
    (hf : Far h Δ μ) (s : ℝ) : (h.eval (μ + s) - h.eval μ) ^ 2 ≤
      h.eval μ ^ 2 * (4 ^ d * ((|s| / Δ) ^ 2 + (|s| / Δ) ^ (2 * d))) := by
  have h1 := prod_shift _ (μ : ℂ) (s : ℂ) h0 hf
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (h.leadingCoeff : ℂ))
  rw [← norm_mul, mul_sub, ← mul_assoc, ← norm_mul, ← abs_eval_eq h μ,
    ← Complex.ofReal_add, ← abs_eval_eq h (μ + s), ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    cRoots_card] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs, mul_pow, sq_abs] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (shift_sq_le hd (by positivity)) (sq_nonneg _))

end
end Sharp
