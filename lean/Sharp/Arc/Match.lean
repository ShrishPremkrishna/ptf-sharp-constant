import Sharp.Arc.Zeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Matching roots to sign changes across clusters, and many sign changes from a phase. -/
namespace Sharp
open Polynomial Set MeasureTheory
noncomputable section

/-- A phase dropping by `m` half turns forces `m` sign-changing zeros. -/
theorem exists_many (H : ℝ[X]) (A σ : ℝ → ℝ) (c : ℝ) (hA : Continuous A) (hσ : ∀ x, 0 < σ x)
    (hc : c ≠ 0) (hH : ∀ x, H.eval x = c * σ x * Real.cos (A x)) (m : ℕ) :
    ∀ (a b : ℝ) (k : ℤ), a < b → |A a - k * Real.pi| < Real.pi / 2 →
      |A b - (k - m : ℤ) * Real.pi| < Real.pi / 2 →
      ∃ S ⊆ changeZeros H, S.card = m ∧ ∀ t ∈ S, a < t ∧ t < b := by
  classical
  have hpi := Real.pi_pos
  -- one step
  have step (a b : ℝ) (k : ℤ) (hab : a < b) (h1 : |A a - k * Real.pi| < Real.pi / 2)
      (h2 : |A b - (k - 1 : ℤ) * Real.pi| < Real.pi / 2) :
      ∃ t ∈ changeZeros H, a < t ∧ t < b := by
    refine exists_changeZero H hab ?_
    have c1 := Real.cos_pos_of_mem_Ioo (abs_lt.1 h1 |>.imp (by intro h; linarith) id)
    have c2 := Real.cos_pos_of_mem_Ioo (abs_lt.1 h2 |>.imp (by intro h; linarith) id)
    rw [Real.cos_sub_int_mul_pi] at c1 c2
    rw [zpow_sub_one₀ (by norm_num)] at c2
    have h3 := mul_pos c1 c2
    have h4 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨k, rfl⟩]
    have h5 : Real.cos (A a) * Real.cos (A b) < 0 := by
      have : (-1 : ℝ) ^ k * Real.cos (A a) * ((-1) ^ k * (-1)⁻¹ * Real.cos (A b)) =
          -(Real.cos (A a) * Real.cos (A b)) := by
        rw [inv_neg_one]
        linear_combination (-(Real.cos (A a) * Real.cos (A b))) * h4
      linarith
    have h6 : 0 < c * c * (σ a * σ b) := mul_pos (mul_self_pos.2 hc) (mul_pos (hσ a) (hσ b))
    have h7 := mul_neg_of_pos_of_neg h6 h5
    rw [hH, hH]
    linarith
  induction m with
  | zero => exact fun a b k _ _ _ => ⟨∅, by simp, rfl, by simp⟩
  | succ m ih =>
    intro a b k hab h1 h2
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨t, ht, h⟩ := step a b k hab h1 (by simpa using h2)
      exact ⟨{t}, by simpa using ht, by simp, by simpa using h⟩
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1' := abs_lt.1 h1
      have h2' := abs_lt.1 h2
      push_cast at h2'
      obtain ⟨t, ⟨hat, htb⟩, ht⟩ := intermediate_value_Icc' hab.le hA.continuousOn
        (show ((k - 1 : ℤ) : ℝ) * Real.pi ∈ Icc (A b) (A a) by
          push_cast
          constructor <;> nlinarith)
      have hat' : a < t := lt_of_le_of_ne hat (by
        rintro rfl; rw [ht] at h1'; push_cast at h1'; nlinarith)
      have htb' : t < b := lt_of_le_of_ne htb (by
        rintro rfl; rw [ht] at h2'; push_cast at h2'; nlinarith)
      have ht0 : |A t - (k - 1 : ℤ) * Real.pi| < Real.pi / 2 := by
        rw [ht, sub_self, abs_zero]; positivity
      obtain ⟨z, hz, h3, h4⟩ := step a t k hat' h1 ht0
      obtain ⟨S, hS, hcard, hSt⟩ := ih t b (k - 1) htb' ht0 (by
        convert h2 using 4
        push_cast
        ring)
      refine ⟨insert z S, Finset.insert_subset hz hS, ?_, fun x hx => ?_⟩
      · rw [Finset.card_insert_of_notMem fun h => (hSt z h).1.not_gt h4, hcard]
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨h3, h4.trans htb'⟩
        · exact ⟨hat'.trans (hSt x hx).1, (hSt x hx).2⟩

/-- Points at distance at least `R` from all centres. -/
def good (K : Finset ℝ) (R : ℝ) : Set ℝ := {u | ∀ k ∈ K, R ≤ |u - k|}

theorem isClosed_good (K : Finset ℝ) (R : ℝ) : IsClosed (good K R) := by
  have : good K R = ⋂ k ∈ K, {u | R ≤ |u - k|} := by ext; simp [good]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_le continuous_const (by fun_prop)

/-- The good points nearest to a centre are close to one another. -/
theorem exists_cluster (K : Finset ℝ) {R r x : ℝ} (hR : 0 < R) (hr : r ∈ K) (hrx : r < x)
    (hx : x ∈ good K R) : ∃ b e, b ∈ good K R ∧ e ∈ good K R ∧ b < r ∧ r < e ∧ e ≤ x ∧
      e - b ≤ 2 * R * K.card := by
  have hrg : r ∉ good K R := fun h => by
    have := h r hr; rw [sub_self, abs_zero] at this; linarith
  obtain ⟨e, ⟨he, hre, hex⟩, hemin⟩ := (isCompact_Icc.inter_left (isClosed_good K R)).exists_isLeast
    ⟨x, hx, hrx.le, le_rfl⟩
  let b₀ := K.min' ⟨r, hr⟩ - R
  have hb₀ : b₀ ∈ good K R := fun k hk => by
    have := K.min'_le k hk
    rw [abs_sub_comm, abs_of_nonneg] <;> simp only [b₀] <;> linarith
  have hb₀r : b₀ ≤ r := by
    have := K.min'_le r hr
    simp only [b₀]; linarith
  obtain ⟨b, ⟨hb, hb0b, hbr⟩, hbmax⟩ :=
    (isCompact_Icc.inter_left (isClosed_good K R)).exists_isGreatest ⟨b₀, hb₀, le_rfl, hb₀r⟩
  have hbr' : b < r := lt_of_le_of_ne hbr (by rintro rfl; exact hrg hb)
  have hre' : r < e := lt_of_le_of_ne hre (by rintro rfl; exact hrg he)
  refine ⟨b, e, hb, he, hbr', hre', hex, ?_⟩
  have hcov : Ioo b e ⊆ ⋃ k ∈ K, Metric.ball k R := by
    intro u hu
    have hug : u ∉ good K R := fun hug => by
      rcases le_total u r with h | h
      · exact hu.1.not_ge (hbmax ⟨hug, hb0b.trans hu.1.le, h⟩)
      · exact hu.2.not_ge (hemin ⟨hug, h, hu.2.le.trans hex⟩)
    simp only [good, mem_ofPred_eq, not_forall, not_le] at hug
    obtain ⟨k, hk, h⟩ := hug
    exact mem_iUnion₂.2 ⟨k, hk, by rwa [Metric.mem_ball, Real.dist_eq]⟩
  have h := (measure_mono (μ := volume) hcov).trans (measure_biUnion_finset_le _ _)
  simp only [Real.volume_Ioo, Real.volume_ball, Finset.sum_const, nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-- Matching with errors, cluster by cluster. `g` is the position of a sign change. -/
theorem sum_le_of_clusters (P : Multiset ℝ) (K : Finset ℝ) (hPK : ∀ r ∈ P, r ∈ K) {R L ε : ℝ}
    (hR : 0 < R) (hL : 2 * R * K.card ≤ L) (S : Finset ℝ) (g φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hcount : ∀ a ∈ good K R, ∀ b ∈ good K R, a < b →
      Multiset.card (P.filter fun r => a < r ∧ r < b) ≤ (S.filter fun t => a < g t ∧ g t < b).card)
    (hclose : ∀ r t, |r - g t| ≤ L → φ r ≤ φ t + ε) :
    (P.map φ).sum ≤ ∑ t ∈ S, φ t + Multiset.card P * ε := by
  classical
  have main : ∀ N : ℕ, ∀ x ∈ good K R, Multiset.card (P.filter (· < x)) = N →
      ((P.filter (· < x)).map φ).sum ≤ ∑ t ∈ S.filter (fun t => g t < x), φ t + N * ε := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro x hx hN
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · rw [Multiset.card_eq_zero.1 hN]
      simpa using Finset.sum_nonneg fun t _ => hφ t
    -- the largest root below `x`
    obtain ⟨r, hrm, hrmax⟩ := (P.filter (· < x)).toFinset.exists_max_image id (by
      rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hN]; exact hNpos)
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hrm
    obtain ⟨b, e, hb, he, hbr, hre, hex, hlen⟩ := exists_cluster K hR (hPK r hrm.1) hrm.2 hx
    have hsplit : P.filter (· < x) =
        P.filter (· < b) + P.filter (fun t => b < t ∧ t < e) := by
      rw [← Multiset.filter_add_not (· < b) (P.filter (· < x)), Multiset.filter_filter,
        Multiset.filter_filter]
      congr 1 <;> refine Multiset.filter_congr fun t ht => ?_
      · exact ⟨fun h => h.1, fun h => ⟨h, h.trans (hbr.trans hrm.2)⟩⟩
      · constructor
        · rintro ⟨h1, h2⟩
          have h3 : t ≤ r := hrmax t (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨ht, h2⟩))
          refine ⟨lt_of_le_of_ne (not_lt.1 h1) ?_, h3.trans_lt hre⟩
          rintro rfl
          have := hb b (hPK b ht)
          rw [sub_self, abs_zero] at this
          linarith
        · exact fun h => ⟨h.1.not_gt, h.2.trans_le hex⟩
    have hcard := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hN] at hcard
    have hpos : 0 < Multiset.card (P.filter fun t => b < t ∧ t < e) :=
      Multiset.card_pos_iff_exists_mem.2 ⟨r, Multiset.mem_filter.2 ⟨hrm.1, hbr, hre⟩⟩
    have h1 := ih (Multiset.card (P.filter (· < b))) (by omega) b hb rfl
    set j := Multiset.card (P.filter fun t => b < t ∧ t < e)
    set T := S.filter fun t => b < g t ∧ g t < e
    have hjT : j ≤ T.card := hcount b hb e he (hbr.trans hre)
    have h2 : ((P.filter fun t => b < t ∧ t < e).map φ).sum ≤ ∑ t ∈ T, φ t + j * ε := by
      obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image φ (Finset.card_pos.1 (hpos.trans_le hjT))
      have hT0 := (Finset.mem_filter.1 ht₀).2
      have h3 : ((P.filter fun t => b < t ∧ t < e).map φ).sum ≤ j • (φ t₀ + ε) := by
        have := Multiset.sum_le_card_nsmul ((P.filter fun t => b < t ∧ t < e).map φ) (φ t₀ + ε)
          (fun y hy => by
            obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
            have ht' := (Multiset.mem_filter.1 ht).2
            exact hclose t t₀ (abs_le.2 ⟨by linarith [ht'.1, hT0.2], by linarith [ht'.2, hT0.1]⟩))
        rwa [Multiset.card_map] at this
      have h4 : (T.card : ℝ) * φ t₀ ≤ ∑ t ∈ T, φ t := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ hmin
      have h5 : (j : ℝ) * φ t₀ ≤ T.card * φ t₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjT) (hφ _)
      rw [nsmul_eq_mul, mul_add] at h3
      linarith
    have h6 : ∑ t ∈ S.filter (fun t => g t < b), φ t + ∑ t ∈ T, φ t ≤
        ∑ t ∈ S.filter (fun t => g t < x), φ t := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun t _ h h' => h.not_gt h'.1)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hφ t
      rcases Finset.mem_union.1 ht with h | h <;> rw [Finset.mem_filter] at h ⊢
      · exact ⟨h.1, h.2.trans (hbr.trans hrm.2)⟩
      · exact ⟨h.1, h.2.2.trans_le hex⟩
    rw [hsplit, Multiset.map_add, Multiset.sum_add, hcard]
    push_cast
    linarith
  -- a good point beyond everything
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ K, k ≤ M := by
    obtain ⟨M, hM⟩ := K.bddAbove
    exact ⟨M, fun k hk => hM hk⟩
  have hx : M + R ∈ good K R := fun k hk => by
    rw [abs_of_nonneg] <;> linarith [hM k hk]
  have hall : P.filter (· < M + R) = P :=
    Multiset.filter_eq_self.2 fun r hr => by linarith [hM r (hPK r hr)]
  have h := main _ (M + R) hx rfl
  rw [hall] at h
  refine h.trans (add_le_add_left ?_ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => hφ t

theorem gphi_eq (x : ℝ) : gphi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gphi, ProbabilityTheory.gaussianPDFReal]

theorem gphi_const_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
  linarith [Real.two_le_pi]

theorem gphi_le_one (x : ℝ) : gphi x ≤ 1 := by
  rw [gphi_eq]
  exact mul_le_one₀ gphi_const_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))

theorem gphi_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : gphi y ≤ gphi x := by
  rw [gphi_eq, gphi_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith [sq_le_sq.2 h]

theorem gphi_lipschitz : LipschitzWith 1 gphi := by
  have hd (x : ℝ) : HasDerivAt gphi
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-x))) x := by
    rw [show gphi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from
      funext gphi_eq]
    refine (HasDerivAt.exp ?_).const_mul _
    exact ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by push_cast; ring)
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, abs_mul,
    abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
  refine mul_le_one₀ gphi_const_le_one (by positivity) ?_
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  have h1 := Real.add_one_le_exp (x ^ 2 / 2)
  have h2 : |x| ≤ x ^ 2 / 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  linarith

end
end Sharp
