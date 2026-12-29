import Sharp.Arc.Zeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The argument of a real polynomial along a horizontal line at height `s > 0`.
It is built factor by factor, with an integer-valued step function that approximates it
in units of `π` away from the real parts of the roots. -/
namespace Sharp
open Polynomial Set
noncomputable section

theorem abs_arctan_add_le (a b : ℝ) : |Real.arctan a + Real.arctan b| ≤ |a + b| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.deriv_arctan, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), NNReal.coe_one, div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have := h.dist_le_mul a (-b)
  simpa [Real.dist_eq, Real.arctan_neg] using this

/-- The argument of `x + i c`. -/
def ang (x c : ℝ) : ℝ := Complex.arg (x + c * Complex.I)

theorem continuous_ang {c : ℝ} (hc : c ≠ 0) (v : ℝ) : Continuous fun u => ang (u - v) c := by
  rw [continuous_iff_continuousAt]
  intro u
  refine ContinuousAt.comp (f := fun u : ℝ => (((u - v : ℝ) : ℂ) + c * Complex.I))
    (Complex.continuousAt_arg ?_) (by fun_prop)
  right
  simpa using hc

theorem polar (x c : ℝ) : ((x : ℂ) + c * Complex.I) =
    (‖(x : ℂ) + c * Complex.I‖ : ℝ) * Complex.exp (Complex.I * ang x c) := by
  rw [mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

theorem norm_pos_of_im {c : ℝ} (hc : c ≠ 0) (x : ℝ) : 0 < ‖(x : ℂ) + c * Complex.I‖ := by
  refine norm_pos_iff.2 fun h => hc ?_
  simpa using congrArg Complex.im h

theorem ang_aux (r θ : ℝ) (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    ang (r * Real.cos θ) (r * Real.sin θ) = θ := by
  refine Eq.trans ?_ (Complex.arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩)
  rw [ang]
  congr 1
  push_cast
  ring

theorem ang_of_pos {x : ℝ} (hx : 0 < x) (c : ℝ) : ang x c = Real.arctan (c / x) := by
  have hs : 0 < Real.sqrt (1 + (c / x) ^ 2) := by positivity
  have h := ang_aux (x * Real.sqrt (1 + (c / x) ^ 2)) (Real.arctan (c / x)) (by positivity)
    (by linarith [Real.neg_pi_div_two_lt_arctan (c / x), Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two (c / x), Real.pi_pos])
  rw [Real.cos_arctan, Real.sin_arctan] at h
  rwa [show x * Real.sqrt (1 + (c / x) ^ 2) * (1 / Real.sqrt (1 + (c / x) ^ 2)) = x by
    field_simp, show x * Real.sqrt (1 + (c / x) ^ 2) * (c / x / Real.sqrt (1 + (c / x) ^ 2)) = c by
    field_simp] at h

theorem ang_of_neg_of_pos {x c : ℝ} (hx : x < 0) (hc : 0 < c) :
    ang x c = Real.arctan (c / x) + Real.pi := by
  have hs : 0 < Real.sqrt (1 + (c / x) ^ 2) := by positivity
  have h := ang_aux (-x * Real.sqrt (1 + (c / x) ^ 2)) (Real.arctan (c / x) + Real.pi)
    (mul_pos (neg_pos.2 hx) hs)
    (by linarith [Real.neg_pi_div_two_lt_arctan (c / x), Real.pi_pos])
    (by linarith [Real.arctan_le_zero.2 (div_neg_of_pos_of_neg hc hx).le])
  rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan] at h
  have hx' := hx.ne
  rwa [show -x * Real.sqrt (1 + (c / x) ^ 2) * -(1 / Real.sqrt (1 + (c / x) ^ 2)) = x by
    field_simp, show -x * Real.sqrt (1 + (c / x) ^ 2) *
      -(c / x / Real.sqrt (1 + (c / x) ^ 2)) = c by field_simp] at h

theorem ang_of_neg_of_neg {x c : ℝ} (hx : x < 0) (hc : c < 0) :
    ang x c = Real.arctan (c / x) - Real.pi := by
  have hs : 0 < Real.sqrt (1 + (c / x) ^ 2) := by positivity
  have h := ang_aux (-x * Real.sqrt (1 + (c / x) ^ 2)) (Real.arctan (c / x) - Real.pi)
    (mul_pos (neg_pos.2 hx) hs)
    (by linarith [Real.arctan_pos.2 (div_pos_of_neg_of_neg hc hx)])
    (by linarith [Real.arctan_lt_pi_div_two (c / x), Real.pi_pos])
  rw [Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_arctan, Real.sin_arctan] at h
  have hx' := hx.ne
  rwa [show -x * Real.sqrt (1 + (c / x) ^ 2) * -(1 / Real.sqrt (1 + (c / x) ^ 2)) = x by
    field_simp, show -x * Real.sqrt (1 + (c / x) ^ 2) *
      -(c / x / Real.sqrt (1 + (c / x) ^ 2)) = c by field_simp] at h

/-- Evaluation at `u + i s`. -/
def lineEval (h : ℝ[X]) (s u : ℝ) : ℂ := (h.map (algebraMap ℝ ℂ)).eval (u + s * Complex.I)

/-- `A` is a continuous argument of `h(u + i s)`, `n` counts it in units of `π` away from
the centres `K`, and `n` drops by at least the number of real roots passed. -/
def Phase (h : ℝ[X]) (s : ℝ) (K : Finset ℝ) : Prop :=
  ∃ (A ρ : ℝ → ℝ) (c : ℝ) (n : ℝ → ℤ), Continuous A ∧ (∀ u, 0 < ρ u) ∧ c ≠ 0 ∧
    (∀ u, lineEval h s u = (c * ρ u : ℝ) * Complex.exp (Complex.I * A u)) ∧
    (∀ R : ℝ, 0 < R → ∀ u, (∀ k ∈ K, R ≤ |u - k|) →
      |A u - n u * Real.pi| ≤ h.natDegree * (s / R)) ∧
    ∀ a b, a < b → (Multiset.card (h.roots.filter fun r => a < r ∧ r < b) : ℤ) ≤ n a - n b

theorem Phase.mul {f g : ℝ[X]} {s : ℝ} {K L : Finset ℝ} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : Phase f s K) (hg : Phase g s L) : Phase (f * g) s (K ∪ L) := by
  obtain ⟨A, ρ, c, n, hA, hρ, hc, he, hn, hr⟩ := hf
  obtain ⟨A', ρ', c', n', hA', hρ', hc', he', hn', hr'⟩ := hg
  refine ⟨fun u => A u + A' u, fun u => ρ u * ρ' u, c * c', fun u => n u + n' u, hA.add hA',
    fun u => mul_pos (hρ u) (hρ' u), mul_ne_zero hc hc', fun u => ?_, fun R hR u hu => ?_,
    fun a b hab => ?_⟩
  · have h1 := he u
    have h2 := he' u
    unfold lineEval at h1 h2 ⊢
    rw [Polynomial.map_mul, eval_mul, h1, h2]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  · have h1 := hn R hR u fun k hk => hu k (Finset.mem_union_left _ hk)
    have h2 := hn' R hR u fun k hk => hu k (Finset.mem_union_right _ hk)
    rw [natDegree_mul hf0 hg0]
    push_cast
    calc |A u + A' u - (n u + n' u) * Real.pi|
        = |(A u - n u * Real.pi) + (A' u - n' u * Real.pi)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · have h1 := hr a b hab
    have h2 := hr' a b hab
    rw [roots_mul (mul_ne_zero hf0 hg0), Multiset.filter_add, Multiset.card_add]
    push_cast
    linarith

theorem phase_const {c : ℝ} (hc : c ≠ 0) (s : ℝ) : Phase (C c) s ∅ :=
  ⟨fun _ => 0, fun _ => 1, c, fun _ => 0, continuous_const, fun _ => one_pos, hc,
    fun u => by simp [lineEval], fun R hR u _ => by simp, fun a b _ => by simp⟩

theorem phase_linear (r : ℝ) {s : ℝ} (hs : 0 < s) : Phase (X - C r) s {r} := by
  refine ⟨fun u => ang (u - r) s, fun u => ‖((u - r : ℝ) : ℂ) + s * Complex.I‖, 1,
    fun u => if u < r then 1 else 0, continuous_ang hs.ne' r, fun u => norm_pos_of_im hs.ne' _,
    one_ne_zero, fun u => ?_, fun R hR u hu => ?_, fun a b hab => ?_⟩
  · rw [one_mul, ← polar]
    simp only [lineEval, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]
    push_cast [Complex.coe_algebraMap]
    ring
  · have hu' := hu r (Finset.mem_singleton_self r)
    have key : |Real.arctan (s / (u - r))| ≤ s / R := by
      have h := abs_arctan_add_le (s / (u - r)) 0
      rw [Real.arctan_zero, add_zero, add_zero, abs_div, abs_of_pos hs] at h
      exact h.trans (div_le_div_of_nonneg_left hs.le hR hu')
    rw [natDegree_X_sub_C, Nat.cast_one, one_mul]
    beta_reduce
    split_ifs with h
    · rw [ang_of_neg_of_pos (sub_neg.2 h) hs]
      simpa using key
    · have hne : u - r ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu'; linarith
      rw [ang_of_pos (lt_of_le_of_ne (sub_nonneg.2 (not_lt.1 h)) hne.symm)]
      simpa using key
  · rw [roots_X_sub_C, Multiset.filter_singleton]
    beta_reduce
    by_cases h1 : a < r <;> by_cases h2 : b < r <;> by_cases h3 : r < b <;>
      simp [h1, h2, h3] <;> linarith

theorem phase_quadratic (z : ℂ) (hz : z.im ≠ 0) {s : ℝ} (hs : 0 < s) (hsz : s ≠ |z.im|) :
    Phase (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) s {z.re} := by
  have hw : 0 < |z.im| := abs_pos.2 hz
  set w := |z.im|
  have h1 : s - w ≠ 0 := sub_ne_zero.2 hsz
  have h2 : s + w ≠ 0 := by positivity
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + w ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
  have hdeg : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by
    compute_degree!
  have hq0 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg; omega
  have hroots : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots hq0, IsRoot] at hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg (x - z.re), pow_pos hw 2]
  refine ⟨fun u => ang (u - z.re) (s - w) + ang (u - z.re) (s + w),
    fun u => ‖((u - z.re : ℝ) : ℂ) + (s - w : ℝ) * Complex.I‖ *
      ‖((u - z.re : ℝ) : ℂ) + (s + w : ℝ) * Complex.I‖, 1,
    fun u => if u < z.re ∧ w < s then 2 else 0,
    (continuous_ang h1 _).add (continuous_ang h2 _),
    fun u => mul_pos (norm_pos_of_im h1 _) (norm_pos_of_im h2 _), one_ne_zero,
    fun u => ?_, fun R hR u hu => ?_, fun a b hab => ?_⟩
  · have e1 := polar (u - z.re) (s - w)
    have e2 := polar (u - z.re) (s + w)
    have e3 : ((1 * (‖((u - z.re : ℝ) : ℂ) + (s - w : ℝ) * Complex.I‖ *
        ‖((u - z.re : ℝ) : ℂ) + (s + w : ℝ) * Complex.I‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ang (u - z.re) (s - w) + ang (u - z.re) (s + w) : ℝ) : ℂ)) =
        (((u - z.re : ℝ) : ℂ) + (s - w : ℝ) * Complex.I) *
          (((u - z.re : ℝ) : ℂ) + (s + w : ℝ) * Complex.I) := by
      conv_rhs => rw [e1, e2]
      rw [Complex.ofReal_add (ang _ _), mul_add, Complex.exp_add]
      push_cast
      ring
    rw [e3]
    simp only [lineEval, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      hsq]
    push_cast [Complex.coe_algebraMap]
    linear_combination ((w : ℂ) ^ 2) * Complex.I_sq
  · have hu' := hu z.re (Finset.mem_singleton_self _)
    have hne : u - z.re ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu'; linarith
    have key : |Real.arctan ((s - w) / (u - z.re)) + Real.arctan ((s + w) / (u - z.re))| ≤
        2 * (s / R) := by
      refine (abs_arctan_add_le _ _).trans ?_
      rw [← add_div, show s - w + (s + w) = 2 * s by ring, abs_div, abs_of_pos (by positivity),
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hR hu'
    rw [hdeg, Nat.cast_two]
    refine le_trans (le_of_eq ?_) key
    congr 1
    beta_reduce
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ang_of_neg_of_pos h (by positivity : 0 < s + w)]
      rcases lt_or_gt_of_ne h1 with h' | h'
      · rw [ang_of_neg_of_neg h h', if_neg (by rintro ⟨-, h3⟩; linarith)]
        push_cast; ring
      · rw [ang_of_neg_of_pos h h', if_pos ⟨by linarith, by linarith⟩]
        push_cast; ring
    · rw [ang_of_pos h, ang_of_pos h, if_neg (by rintro ⟨h3, -⟩; linarith)]
      simp
  · rw [hroots]
    simp only [Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero]
    split_ifs with h3 h4 h4 <;> first | omega | exact absurd ⟨hab.trans h4.1, h4.2⟩ h3

/-- Every nonzero real polynomial has a phase at all but finitely many heights. -/
theorem exists_phase (h : ℝ[X]) (hh : h ≠ 0) : ∃ K B : Finset ℝ, K.card ≤ h.natDegree ∧
    (∀ r ∈ h.roots, r ∈ K) ∧ ∀ s, 0 < s → s ∉ B → Phase h s K := by
  classical
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
    have hc : c ≠ 0 := by rintro rfl; simp at hh
    exact ⟨∅, ∅, by simp, by simp, fun s _ _ => phase_const hc s⟩
  obtain ⟨z, hz⟩ := Complex.exists_root (f := h.map (algebraMap ℝ ℂ)) (by
    rw [degree_map, ← natDegree_pos_iff_degree_pos]; omega)
  have hz' : aeval z h = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
  by_cases him : z.im = 0
  · have hzr : h.IsRoot z.re := by
      have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [this, ← Complex.coe_algebraMap, aeval_algebraMap_apply] at hz'
      have h1 := (algebraMap ℝ ℂ).injective (hz'.trans (map_zero _).symm)
      simpa [IsRoot] using h1
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 hzr
    have hg0 : g ≠ 0 := by rintro rfl; exact hh (by rw [hg, mul_zero])
    have hd : n = 1 + g.natDegree := by
      rw [← hn, hg, natDegree_mul (X_sub_C_ne_zero _) hg0, natDegree_X_sub_C]
    obtain ⟨K, B, hK, hr, hB⟩ := ih g.natDegree (by omega) g hg0 rfl
    refine ⟨{z.re} ∪ K, B, (Finset.card_union_le _ _).trans (by simp; omega), fun r hr' => ?_,
      fun s hs hsB => ?_⟩
    · rw [hg, roots_mul (hg ▸ hh), roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton] at hr'
      rw [Finset.mem_union, Finset.mem_singleton]
      exact hr'.imp_right (hr r)
    · rw [hg]
      exact (phase_linear _ hs).mul (X_sub_C_ne_zero _) hg0 (hB s hs hsB)
  · obtain ⟨g, hg⟩ := h.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz' him
    set q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    have hq0 : q ≠ 0 := by rintro h1; exact hh (by rw [hg, h1, zero_mul])
    have hg0 : g ≠ 0 := by rintro rfl; exact hh (by rw [hg, mul_zero])
    have hdeg : q.natDegree = 2 := by simp only [q]; compute_degree!
    have hd : n = 2 + g.natDegree := by rw [← hn, hg, natDegree_mul hq0 hg0, hdeg]
    obtain ⟨K, B, hK, hr, hB⟩ := ih g.natDegree (by omega) g hg0 rfl
    refine ⟨{z.re} ∪ K, {|z.im|} ∪ B, (Finset.card_union_le _ _).trans (by simp; omega),
      fun r hr' => ?_, fun s hs hsB => ?_⟩
    · rw [Finset.mem_union]
      right
      apply hr
      rw [hg, roots_mul (hg ▸ hh), Multiset.mem_add] at hr'
      refine hr'.resolve_left fun h1 => ?_
      rw [mem_roots hq0, IsRoot] at h1
      simp only [q, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h1
      have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h3 : 0 < z.im ^ 2 := by positivity
      nlinarith [sq_nonneg (r - z.re)]
    · rw [Finset.mem_union, Finset.mem_singleton, not_or] at hsB
      rw [hg]
      exact (phase_quadratic z him hs hsB.1).mul hq0 hg0 (hB s hs hsB.2)

end
end Sharp
