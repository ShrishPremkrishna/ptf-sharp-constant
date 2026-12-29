import Sharp.Lower.Interval
import Sharp.Lower.WindowMask
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! §3.5, the signs of `q` and `h(λ)` agree except on a small fraction of the cube, and near a root
the signs of `h` and `h'` multiply to the sign of `x - r`. -/
namespace Sharp
open Finset Filter Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem gauss_Icc_le {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    (gaussianReal 0 1).real (Set.Icc (r - s) (r + s)) ≤ 2 * s := by
  have h : gaussianReal 0 1 (Set.Icc (r - s) (r + s)) ≤ ENNReal.ofReal (2 * s) := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc ∫⁻ x in Set.Icc (r - s) (r + s), gaussianPDF 0 1 x
        ≤ ∫⁻ _ in Set.Icc (r - s) (r + s), 1 := by
          refine lintegral_mono fun x => ?_
          unfold gaussianPDF
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold gaussianPDFReal
          have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) :=
            Real.one_le_sqrt.2 (by have := Real.two_le_pi; push_cast; linarith)
          have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.2 (sq_nonneg _)) (by positivity))
          exact mul_le_one₀ (inv_le_one_of_one_le₀ h1) (Real.exp_nonneg _) h2
      _ = ENNReal.ofReal (2 * s) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- A regular linear form is rarely close to a given point. -/
theorem near_point (ε : ℝ) (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (b : Fin n → ℝ),
    ∑ i, b i ^ 2 = 1 → (∀ i, |b i| ≤ τ) → ∀ r s : ℝ, 0 ≤ s →
      𝔼 x, (if |clin b x - r| ≤ s then (1:ℝ) else 0) ≤ 2 * s + ε := by
  obtain ⟨τ, hτ, h⟩ := interval_limit ε hε
  refine ⟨τ, hτ, fun n b h1 hb r s hs => ?_⟩
  have h2 := (abs_le.1 (h n b (by rw [h1]; norm_num) h1.le hb (Set.Icc (r - s) (r + s))
    Set.ordConnected_Icc)).2
  rw [h1, Real.toNNReal_one] at h2
  have e : ∀ x, (if |clin b x - r| ≤ s then (1:ℝ) else 0) =
      (Set.Icc (r - s) (r + s)).indicator 1 (clin b x) := fun x => by
    have : clin b x ∈ Set.Icc (r - s) (r + s) ↔ |clin b x - r| ≤ s := by
      rw [abs_le, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases hx : |clin b x - r| ≤ s
    · rw [if_pos hx, Set.indicator_of_mem (this.2 hx)]; rfl
    · rw [if_neg hx, Set.indicator_of_notMem (fun h => hx (this.1 h))]
  simp only [e]
  linarith [gauss_Icc_le hs r]

theorem sgn_ne_dist {s t : ℝ} (h : sgn s ≠ sgn t) : |t| ≤ |s - t| := by
  unfold sgn at h
  split_ifs at h with h1 h2 h2
  · exact absurd rfl h
  · rw [abs_of_neg (not_le.1 h2), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg h2, abs_of_neg (by linarith)]; linarith
  · exact absurd rfl h

/-- `sgn q = sgn h(λ)` with probability close to one. -/
theorem sign_agree (h : ℝ[X]) (hh : h ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧
    ∀ (n : ℕ) (b : Fin n → ℝ) (q : Cube n → ℝ), ∑ i, b i ^ 2 = 1 → (∀ i, |b i| ≤ τ) →
      𝔼 x, (q x - h.eval (clin b x)) ^ 2 ≤ τ →
      𝔼 x, (if sgn (q x) ≠ sgn (h.eval (clin b x)) then (1:ℝ) else 0) ≤ ε := by
  classical
  set Z := h.roots.toFinset with hZ
  set k : ℝ := (Z.card : ℝ) with hk
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  set s := ε / (8 * (k + 1)) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨τ₁, hτ₁, hnear⟩ := near_point (ε / (4 * (k + 1))) (by positivity)
  set R := max 1 (4 / ε) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR4 : 4 / ε ≤ R := le_max_right _ _
  -- a lower bound for `|h|` on a compact set away from the roots
  set S : Set ℝ := Set.Icc (-R) R ∩ {x | ∀ r ∈ Z, s ≤ |x - r|} with hSdef
  have hSc : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    have : {x : ℝ | ∀ r ∈ Z, s ≤ |x - r|} = ⋂ r ∈ Z, {x | s ≤ |x - r|} := by ext x; simp
    rw [this]
    exact isClosed_biInter fun r _ => isClosed_le continuous_const (by fun_prop)
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ |h.eval x| := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨y, hy, hmin⟩ := hSc.exists_isMinOn hne
        (f := fun x => |h.eval x|) (h.continuous.abs.continuousOn)
      refine ⟨|h.eval y|, abs_pos.2 fun h0 => ?_, fun x hx => hmin hx⟩
      have : y ∈ Z := by rw [hZ, Multiset.mem_toFinset, mem_roots hh]; exact h0
      have h2 := hy.2 y this
      rw [sub_self, abs_zero] at h2; linarith
  refine ⟨min τ₁ (ε / 4 * m ^ 2), by positivity, fun n b q h1 hb hq => ?_⟩
  have hpt : ∀ x, (if sgn (q x) ≠ sgn (h.eval (clin b x)) then (1:ℝ) else 0) ≤
      ∑ r ∈ Z, (if |clin b x - r| ≤ s then (1:ℝ) else 0) + clin b x ^ 2 / R ^ 2 +
        (q x - h.eval (clin b x)) ^ 2 / m ^ 2 := fun x => by
    have p1 : 0 ≤ ∑ r ∈ Z, (if |clin b x - r| ≤ s then (1:ℝ) else 0) :=
      sum_nonneg fun r _ => by split_ifs <;> norm_num
    have p2 : 0 ≤ clin b x ^ 2 / R ^ 2 := by positivity
    have p3 : 0 ≤ (q x - h.eval (clin b x)) ^ 2 / m ^ 2 := by positivity
    split_ifs with hne
    · by_cases c1 : ∃ r ∈ Z, |clin b x - r| ≤ s
      · obtain ⟨r, hr, hrs⟩ := c1
        have := single_le_sum (f := fun r => if |clin b x - r| ≤ s then (1:ℝ) else 0)
          (fun r _ => by split_ifs <;> norm_num) hr
        rw [if_pos hrs] at this; linarith
      · by_cases c2 : clin b x ∈ Set.Icc (-R) R
        · have h3 := hmS _ ⟨c2, fun r hr => (not_le.1 fun h => c1 ⟨r, hr, h⟩).le⟩
          have h4 := h3.trans (sgn_ne_dist hne)
          have h5 : 1 ≤ (q x - h.eval (clin b x)) ^ 2 / m ^ 2 := by
            rw [one_le_div (by positivity), ← sq_abs (q x - _)]
            exact pow_le_pow_left₀ hm.le h4 2
          linarith
        · have h3 : R ≤ |clin b x| := by
            by_contra hc
            exact c2 (abs_le.1 (not_le.1 hc).le)
          have h5 : 1 ≤ clin b x ^ 2 / R ^ 2 := by
            rw [one_le_div (by positivity), ← sq_abs (clin b x)]
            exact pow_le_pow_left₀ (by linarith) h3 2
          linarith
    · positivity
  refine (expect_le_expect fun x _ => hpt x).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_sum_comm]
  have e1 : ∑ r ∈ Z, 𝔼 x, (if |clin b x - r| ≤ s then (1:ℝ) else 0) ≤ ε / 2 := by
    refine (sum_le_sum fun r _ => hnear n b h1 (fun i => (hb i).trans (min_le_left _ _)) r s
      hs0.le).trans ?_
    rw [sum_const, nsmul_eq_mul, ← hk]
    have : k * (2 * s + ε / (4 * (k + 1))) = ε / 2 * (k / (k + 1)) := by
      rw [hs]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have e2 : 𝔼 x, clin b x ^ 2 / R ^ 2 ≤ ε / 4 := by
    simp only [div_eq_mul_inv]
    rw [← expect_mul]
    have h3 := clin_moment_two b
    rw [h1] at h3
    have h4 : (R ^ 2)⁻¹ ≤ ε / 4 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      nlinarith
    calc _ ≤ 1 * (R ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ _ := by rw [one_mul]; simpa [div_eq_mul_inv] using h4
  have e3 : 𝔼 x, (q x - h.eval (clin b x)) ^ 2 / m ^ 2 ≤ ε / 4 := by
    simp only [div_eq_mul_inv]
    rw [← expect_mul]
    have h3 := hq.trans (min_le_right _ _)
    calc _ ≤ ε / 4 * m ^ 2 * (m ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by field_simp
  linarith

theorem mem_uIoo' {a b x : ℝ} : x ∈ Set.uIoo a b ↔ (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  unfold Set.uIoo
  rcases le_total a b with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h, Set.mem_Ioo]
    exact ⟨Or.inl, fun h1 => h1.elim id fun h2 => absurd (h2.1.trans h2.2) (not_lt.2 h)⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, Set.mem_Ioo]
    exact ⟨Or.inr, fun h1 => h1.elim (fun h2 => absurd (h2.1.trans h2.2) (not_lt.2 h)) id⟩

/-- Near an isolated root, `sgn h · sgn h' = sgn (x - r)`. -/
theorem sgn_near_root {h : ℝ[X]} {r ρ : ℝ} (hr : h.eval r = 0)
    (h1 : ∀ x ∈ Set.Icc (r - 3 * ρ) (r + 3 * ρ), h.derivative.eval x = 0 → x = r) {x : ℝ}
    (hx : |x - r| < 2 * ρ) (hne : x ≠ r) :
    sgn (h.eval x) * sgn (h.derivative.eval x) = sgn (x - r) := by
  have hρ : 0 < ρ := by linarith [abs_nonneg (x - r)]
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hc : Continuous fun y => h.derivative.eval y := h.derivative.continuous
  -- the derivative keeps its sign on each side of `r`
  have key : ∀ y : ℝ, y ∈ Set.uIoo r x → 0 < h.derivative.eval y * h.derivative.eval x := by
    intro y hy
    by_contra hcon
    have hy' : y ∈ Set.uIcc r x ∧ y ≠ r := by
      rcases mem_uIoo'.1 hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact ⟨Set.mem_uIcc.2 (Or.inl ⟨a1.le, a2.le⟩), a1.ne'⟩
      · exact ⟨Set.mem_uIcc.2 (Or.inr ⟨a1.le, a2.le⟩), a2.ne⟩
    have h0 : (0:ℝ) ∈ Set.uIcc (h.derivative.eval y) (h.derivative.eval x) := by
      rw [Set.mem_uIcc]
      rcases mul_nonpos_iff.1 (not_lt.1 hcon) with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact Or.inl ⟨a, b⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (hc.continuousOn (s := Set.uIcc y x)) h0
    have hwr : w ≠ r := by
      rcases mem_uIoo'.1 hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [Set.uIcc_of_le a2.le] at hw; exact (a1.trans_le hw.1).ne'
      · rw [Set.uIcc_of_ge a1.le] at hw; exact (hw.2.trans_lt a2).ne
    refine hwr (h1 w ?_ hw0)
    rcases mem_uIoo'.1 hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [Set.uIcc_of_le a2.le] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [Set.uIcc_of_ge a1.le] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_slope (fun y => h.eval y) hlt
      h.continuous.continuousOn h.differentiable.differentiableOn
    rw [Polynomial.deriv, hr, eq_div_iff (sub_pos.2 hlt).ne'] at hc2
    have hk := key c (mem_uIoo'.2 (Or.inr ⟨hc1.1, hc1.2⟩))
    have h3 : h.eval x * h.derivative.eval x < 0 := by
      have e := mul_pos hk (sub_pos.2 hlt)
      have e2 : h.eval x = -(h.derivative.eval c * (r - x)) := by linarith
      rw [e2]; linarith
    rw [show sgn (x - r) = -1 by unfold sgn; rw [if_neg (not_le.2 (sub_neg.2 hlt))]]
    unfold sgn
    rcases mul_neg_iff.1 h3 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a.le, if_neg (not_le.2 b)]; norm_num
    · rw [if_neg (not_le.2 a), if_pos b.le]; norm_num
  · obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_slope (fun y => h.eval y) hgt
      h.continuous.continuousOn h.differentiable.differentiableOn
    rw [Polynomial.deriv, hr, eq_div_iff (sub_pos.2 hgt).ne'] at hc2
    have hk := key c (mem_uIoo'.2 (Or.inl ⟨hc1.1, hc1.2⟩))
    have h3 : 0 < h.eval x * h.derivative.eval x := by
      have e := mul_pos hk (sub_pos.2 hgt)
      have e2 : h.eval x = h.derivative.eval c * (x - r) := by linarith
      rw [e2]; linarith
    rw [show sgn (x - r) = 1 by unfold sgn; rw [if_pos (sub_pos.2 hgt).le]]
    unfold sgn
    rcases mul_pos_iff.1 h3 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a.le, if_pos b.le]; norm_num
    · rw [if_neg (not_le.2 a), if_neg (not_le.2 b)]; norm_num

end
end Sharp
