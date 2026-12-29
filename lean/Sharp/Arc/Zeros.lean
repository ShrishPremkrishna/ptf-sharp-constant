import Sharp.Arc.Defs
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Sign-changing zeros of a real polynomial, and lower semicontinuity of `zSum`. -/
namespace Sharp
open Polynomial Set
noncomputable section

theorem mem_changeZeros {H : ℝ[X]} (hH : H ≠ 0) {r : ℝ} :
    r ∈ changeZeros H ↔ Odd (H.rootMultiplicity r) := by
  rw [changeZeros, Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
  intro h
  rw [mem_roots hH, ← rootMultiplicity_pos hH]
  exact h.pos

theorem exists_factor {H : ℝ[X]} (hH : H ≠ 0) (r : ℝ) :
    ∃ g : ℝ[X], g ≠ 0 ∧ g.eval r ≠ 0 ∧ H = (X - C r) ^ H.rootMultiplicity r * g := by
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH r
  refine ⟨g, ?_, fun h => hnd (dvd_iff_isRoot.2 h), hg⟩
  rintro rfl
  exact hnd (dvd_zero _)

/-- A sign change of values gives a zero of odd multiplicity strictly between. -/
theorem exists_changeZero (H : ℝ[X]) {p q : ℝ} (hpq : p < q) (h : H.eval p * H.eval q < 0) :
    ∃ t ∈ changeZeros H, p < t ∧ t < q := by
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  have hH : H ≠ 0 := by rintro rfl; simp at h
  by_cases hr : ∃ t, p < t ∧ t < q ∧ H.eval t = 0
  · obtain ⟨t, hpt, htq, ht⟩ := hr
    by_cases ho : Odd (H.rootMultiplicity t)
    · exact ⟨t, (mem_changeZeros hH).2 ho, hpt, htq⟩
    have hev := Nat.not_odd_iff_even.1 ho
    have hpos : 0 < H.rootMultiplicity t := (rootMultiplicity_pos hH).2 ht
    obtain ⟨g, hg0, -, hg⟩ := exists_factor hH t
    set k := H.rootMultiplicity t
    have hpk : 0 < (p - t) ^ k := hev.pow_pos (sub_ne_zero.2 hpt.ne)
    have hqk : 0 < (q - t) ^ k := hev.pow_pos (sub_ne_zero.2 htq.ne')
    have hdeg : g.natDegree < n := by
      rw [← hn, hg, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero t)) hg0, natDegree_pow,
        natDegree_X_sub_C]
      omega
    have hgs : g.eval p * g.eval q < 0 := by
      rw [hg] at h
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
      by_contra hc
      push Not at hc
      have := mul_nonneg (mul_pos hpk hqk).le hc
      linarith
    obtain ⟨z, hz, h1, h2⟩ := ih _ hdeg g hgs rfl
    refine ⟨z, ?_, h1, h2⟩
    rw [mem_changeZeros hg0] at hz
    rw [mem_changeZeros hH]
    by_cases hzt : z = t
    · subst hzt
      have h3 : 0 < g.rootMultiplicity z := hz.pos
      rw [hg, rootMultiplicity_mul (hg ▸ hH), rootMultiplicity_X_sub_C_pow]
      exact hev.add_odd hz
    · rw [hg, rootMultiplicity_mul (hg ▸ hH), rootMultiplicity_eq_zero, zero_add]
      · exact hz
      · simpa [IsRoot, sub_eq_zero] using fun h => absurd h hzt
  · exfalso
    push Not at hr
    have hc : ContinuousOn (fun x => H.eval x) (Icc p q) := H.continuous.continuousOn
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' hpq.le hc ⟨h2, h1⟩
      exact hr t ht.1 ht.2 h0
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hpq.le hc ⟨h1, h2⟩
      exact hr t ht.1 ht.2 h0

/-- Values of opposite sign arbitrarily close to a zero of odd multiplicity. -/
theorem exists_sign_change_near {H : ℝ[X]} {r : ℝ} (hr : r ∈ changeZeros H) {δ : ℝ}
    (hδ : 0 < δ) : ∃ p q, r - δ < p ∧ p < r ∧ r < q ∧ q < r + δ ∧ H.eval p * H.eval q < 0 := by
  have hH : H ≠ 0 := by rintro rfl; simp [changeZeros] at hr
  have ho := (mem_changeZeros hH).1 hr
  obtain ⟨g, -, hgr, hg⟩ := exists_factor hH r
  have hc : ContinuousAt (fun e : ℝ => g.eval (r - e) * g.eval (r + e)) 0 := by
    apply Continuous.continuousAt
    exact (g.continuous.comp (by fun_prop)).mul (g.continuous.comp (by fun_prop))
  have h0 : 0 < (fun e : ℝ => g.eval (r - e) * g.eval (r + e)) 0 := by
    simpa using mul_self_pos.2 hgr
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h0))
  let e := min ε δ / 2
  have he : 0 < e := by positivity
  have h1 : e < ε := by have := min_le_left ε δ; simp only [e]; linarith
  have h2 : e < δ := by have := min_le_right ε δ; simp only [e]; linarith
  refine ⟨r - e, r + e, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h3 := h (y := e) (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; exact h1)
  rw [hg]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have h4 : (r - e - r) ^ H.rootMultiplicity r < 0 := ho.pow_neg (by linarith)
  have h5 : 0 < (r + e - r) ^ H.rootMultiplicity r := pow_pos (by linarith) _
  have h6 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h4 h5) h3
  linarith

theorem gphi_nonneg (x : ℝ) : 0 ≤ gphi x := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

theorem continuous_gphi : Continuous gphi := by
  unfold gphi ProbabilityTheory.gaussianPDFReal
  fun_prop

theorem zSum_nonneg (H : ℝ[X]) : 0 ≤ zSum H := Finset.sum_nonneg fun x _ => gphi_nonneg x

/-- `zSum` is lower semicontinuous along any family with continuous evaluations. -/
theorem lowerSemicontinuous_zSum {Y : Type*} [TopologicalSpace Y] (K : Y → ℝ[X])
    (hK : ∀ x, Continuous fun y => (K y).eval x) : LowerSemicontinuous fun y => zSum (K y) := by
  classical
  intro y₀ c hc
  set S := changeZeros (K y₀)
  -- a margin for the density
  obtain ⟨η, hη, hηc⟩ : ∃ η : ℝ, 0 < η ∧ c + S.card * η < zSum (K y₀) := by
    refine ⟨(zSum (K y₀) - c) / (S.card + 1), div_pos (sub_pos.2 hc) (by positivity), ?_⟩
    have h1 : (S.card : ℝ) * ((zSum (K y₀) - c) / (S.card + 1)) < zSum (K y₀) - c := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.2 hc]
    linarith
  -- disjoint neighbourhoods
  have hsep : ∃ δ : ℝ, 0 < δ ∧ (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → 2 * δ ≤ |r - r'|) ∧
      ∀ r ∈ S, ∀ x, |x - r| < δ → gphi r - η < gphi x := by
    have h1 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → 2 * δ ≤ |r - r'| := by
      refine (Finset.eventually_all S).2 fun r _ => (Finset.eventually_all S).2 fun r' _ => ?_
      by_cases h : r = r'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · have : 0 < |r - r'| / 2 := by
          have := abs_pos.2 (sub_ne_zero.2 h); positivity
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds this)] with δ hδ _
        linarith
    have h2 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), ∀ r ∈ S, ∀ x, |x - r| < δ →
        gphi r - η < gphi x := by
      refine (Finset.eventually_all S).2 fun r _ => ?_
      obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 (continuous_gphi.continuousAt (x := r)) η hη
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hε)] with δ hδ x hx
      have := h (x := x) (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    obtain ⟨δ, h, h', h''⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨δ, h'', h, h'⟩
  obtain ⟨δ, hδ, hsep, hden⟩ := hsep
  have hpq : ∀ r : ℝ, ∃ p q, r ∈ S →
      r - δ < p ∧ p < r ∧ r < q ∧ q < r + δ ∧ (K y₀).eval p * (K y₀).eval q < 0 := by
    intro r
    by_cases hr : r ∈ S
    · obtain ⟨p, q, h⟩ := exists_sign_change_near hr hδ
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose p q hpq using hpq
  have hev : ∀ᶠ y in nhds y₀, ∀ r ∈ S, (K y).eval (p r) * (K y).eval (q r) < 0 :=
    (Finset.eventually_all S).2 fun r hr =>
      (((hK (p r)).mul (hK (q r))).continuousAt).eventually (gt_mem_nhds (hpq r hr).2.2.2.2)
  filter_upwards [hev] with y hy
  have ht : ∀ r : ℝ, ∃ t, r ∈ S → t ∈ changeZeros (K y) ∧ |t - r| < δ := by
    intro r
    by_cases hr : r ∈ S
    · have h := hpq r hr
      obtain ⟨t, ht, h1, h2⟩ := exists_changeZero (K y) (h.2.1.trans h.2.2.1) (hy r hr)
      exact ⟨t, fun _ => ⟨ht, abs_lt.2 ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose t ht using ht
  have hinj : InjOn t S := by
    intro r hr r' hr' h
    by_contra hne
    have h1 := hsep r hr r' hr' hne
    have h2 := (ht r hr).2
    have h3 := (ht r' hr').2
    rw [← h] at h3
    have := abs_sub_le r (t r) r'
    rw [abs_sub_comm r (t r)] at this
    linarith
  calc c < zSum (K y₀) - S.card * η := by linarith
    _ = ∑ r ∈ S, (gphi r - η) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ r ∈ S, gphi (t r) := Finset.sum_le_sum fun r hr => (hden r hr _ (ht r hr).2).le
    _ = ∑ x ∈ S.image t, gphi x := (Finset.sum_image hinj).symm
    _ ≤ zSum (K y) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 fun r hr => (ht r hr).1) fun x _ _ => gphi_nonneg x

end
end Sharp
