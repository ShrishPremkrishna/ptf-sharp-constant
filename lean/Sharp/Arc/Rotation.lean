import Sharp.Arc.Circle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-! Lemma 1.5 and the reduction of Lemma 1.4, for rotation-invariant laws on pairs. -/
namespace Sharp
open Polynomial MeasureTheory Set
noncomputable section

variable {ι : Type*}

theorem rot_zero (p : (ι → ℝ) × (ι → ℝ)) : rot 0 p = p := by
  ext i <;> simp [rot]

theorem rot_rot (u s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : rot u (rot s p) = rot (s + u) p := by
  ext i <;> simp only [rot, Real.cos_add, Real.sin_add] <;> ring

theorem rot_pi_half (p : (ι → ℝ) × (ι → ℝ)) : (rot (Real.pi / 2) p).1 = p.2 := by
  ext i; simp [rot]

theorem continuous_rot : Continuous fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) => rot q.1 q.2 := by
  unfold rot
  fun_prop

theorem continuous_mvEval (P : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ => MvPolynomial.eval x P := by
  simp only [MvPolynomial.eval_eq]
  fun_prop

theorem continuous_restrict (P : MvPolynomial ι ℝ) :
    Continuous fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) => MvPolynomial.eval (rot q.1 q.2).1 P :=
  (continuous_mvEval P).comp (continuous_fst.comp continuous_rot)

/-- The event that an arc of a nonzero restriction meets a zero. -/
def hitSet (P : MvPolynomial ι ℝ) (θ : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (∃ u, MvPolynomial.eval (rot u p).1 P ≠ 0) ∧
    ∃ u ∈ Icc 0 θ, MvPolynomial.eval (rot u p).1 P = 0}

theorem measurableSet_hitSet [Fintype ι] (P : MvPolynomial ι ℝ) (θ : ℝ) :
    MeasurableSet (hitSet P θ) := by
  have hc := continuous_restrict P
  let F : ℝ × ((ι → ℝ) × (ι → ℝ)) → ℝ := fun q => MvPolynomial.eval (rot q.1 q.2).1 P
  have hF : Continuous F := hc
  have ho : IsOpen {p : (ι → ℝ) × (ι → ℝ) | ∃ u, F (u, p) ≠ 0} := by
    have h3 : {p : (ι → ℝ) × (ι → ℝ) | ∃ u, F (u, p) ≠ 0} =
        Prod.snd '' (F ⁻¹' {0}ᶜ) := Set.ext fun p =>
      ⟨fun ⟨u, h⟩ => ⟨(u, p), h, rfl⟩, by
        rintro ⟨⟨u, q⟩, h, rfl⟩
        exact ⟨u, h⟩⟩
    rw [h3]
    exact isOpenMap_snd _ (isOpen_compl_singleton.preimage hF)
  have hcl : IsClosed {p : (ι → ℝ) × (ι → ℝ) | ∃ u ∈ Icc 0 θ, F (u, p) = 0} := by
    let j : Icc (0 : ℝ) θ × ((ι → ℝ) × (ι → ℝ)) → ℝ × ((ι → ℝ) × (ι → ℝ)) :=
      fun q => ((q.1 : ℝ), q.2)
    have hj : Continuous j := by fun_prop
    have h1 : IsClosed (j ⁻¹' (F ⁻¹' {0})) := (isClosed_singleton.preimage hF).preimage hj
    have h3 : {p : (ι → ℝ) × (ι → ℝ) | ∃ u ∈ Icc 0 θ, F (u, p) = 0} =
        Prod.snd '' (j ⁻¹' (F ⁻¹' {0})) := Set.ext fun p =>
      ⟨fun ⟨u, hu, h⟩ => ⟨(⟨u, hu⟩, p), h, rfl⟩, by
        rintro ⟨⟨u, q⟩, h, rfl⟩
        exact ⟨u, u.2, h⟩⟩
    rw [h3]
    exact isClosedMap_snd_of_compactSpace _ h1
  exact ho.measurableSet.inter hcl.measurableSet

theorem rot_mem_hitSet (P : MvPolynomial ι ℝ) (θ s : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    rot s p ∈ hitSet P θ ↔ (∃ u, MvPolynomial.eval (rot u p).1 P ≠ 0) ∧
      ∃ u ∈ Icc s (s + θ), MvPolynomial.eval (rot u p).1 P = 0 := by
  simp only [hitSet, mem_ofPred_eq, rot_rot]
  refine and_congr ⟨fun ⟨u, h⟩ => ⟨_, h⟩, fun ⟨u, h⟩ => ⟨u - s, by simpa using h⟩⟩
    ⟨fun ⟨u, h, h'⟩ => ⟨s + u, by constructor <;> linarith [h.1, h.2], h'⟩,
      fun ⟨u, h, h'⟩ => ⟨u - s, by constructor <;> linarith [h.1, h.2], by simpa using h'⟩⟩

/-- Averaging a rotation-invariant event over one period. -/
theorem rotation_average [Fintype ι] (μ : Measure ((ι → ℝ) × (ι → ℝ))) [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurePreserving (rot s) μ μ) (H : Set ((ι → ℝ) × (ι → ℝ)))
    (hH : MeasurableSet H) (B : ENNReal)
    (hB : ∀ p, volume {s ∈ Ioc 0 (0 + 2 * Real.pi) | rot s p ∈ H} ≤ B) :
    ENNReal.ofReal (2 * Real.pi) * μ H ≤ B := by
  let S : Set (ℝ × ((ι → ℝ) × (ι → ℝ))) := {q | rot q.1 q.2 ∈ H}
  have hS : MeasurableSet S := continuous_rot.measurable hH
  let κ := (volume : Measure ℝ).restrict (Ioc 0 (0 + 2 * Real.pi))
  have h1 : (κ.prod μ) S = ENNReal.ofReal (2 * Real.pi) * μ H := by
    rw [Measure.prod_apply hS]
    have : ∀ s, μ (Prod.mk s ⁻¹' S) = μ H := fun s =>
      (hμ s).measure_preimage hH.nullMeasurableSet
    simp only [this, lintegral_const]
    rw [mul_comm]
    simp [κ]
  have h2 : (κ.prod μ) S ≤ B := by
    rw [Measure.prod_apply_symm hS]
    calc ∫⁻ p, κ ((fun s => (s, p)) ⁻¹' S) ∂μ ≤ ∫⁻ _, B ∂μ := by
          refine lintegral_mono fun p => ?_
          have hm : MeasurableSet ((fun s : ℝ => (s, p)) ⁻¹' S) := measurable_prodMk_right hS
          rw [Measure.restrict_apply hm]
          refine (measure_mono fun s hs => ?_).trans (hB p)
          exact ⟨hs.2, hs.1⟩
      _ = B := by simp
  rwa [h1] at h2

/-- Lemma 1.5: probability that an arc meets a zero. -/
theorem rotation_hit [Fintype ι] (μ : Measure ((ι → ℝ) × (ι → ℝ))) [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurePreserving (rot s) μ μ) (D : ℕ) (P : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ D) (θ : ℝ) (hθ : 0 ≤ θ) :
    μ {p | (∃ u, MvPolynomial.eval (rot u p).1 P ≠ 0) ∧
        ∃ u ∈ Icc 0 θ, MvPolynomial.eval (rot u p).1 P = 0} ≤
      ENNReal.ofReal (D * θ / Real.pi) := by
  have hpi := Real.pi_pos
  have h := rotation_average μ hμ (hitSet P θ) (measurableSet_hitSet P θ)
    (ENNReal.ofReal (2 * D * θ)) fun p => by
      by_cases h0 : ∃ u, MvPolynomial.eval (rot u p).1 P ≠ 0
      · refine (measure_mono ?_).trans
          (shifted_arc_hit D _ (isTrig_restrict P D hP p) h0 0 θ hθ)
        exact fun s hs => ⟨hs.1, ((rot_mem_hitSet P θ s p).1 hs.2).2⟩
      · refine le_of_eq_of_le ?_ (zero_le (a := ENNReal.ofReal (2 * D * θ)))
        convert measure_empty (μ := (volume : Measure ℝ))
        ext s
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hs => h0 ((rot_mem_hitSet P θ s p).1 hs.2).1
  have h3 : ENNReal.ofReal (2 * D * θ) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (D * θ / Real.pi) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h3] at h
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hpi) ENNReal.ofReal_ne_top).1 h

theorem exists_zero_of_sgn_ne {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : sgn (f a) ≠ sgn (f b)) : ∃ u ∈ Icc a b, f u = 0 := by
  unfold sgn at h
  split_ifs at h with h1 h2 h2
  · exact absurd rfl h
  · exact intermediate_value_Icc' hab hf.continuousOn ⟨(not_le.1 h2).le, h1⟩
  · exact intermediate_value_Icc hab hf.continuousOn ⟨(not_le.1 h1).le, h2⟩
  · exact absurd rfl h

/-- Lemma 1.5: the sign inequality, including the zero polynomial. -/
theorem rotation_disagree [Fintype ι] (μ : Measure ((ι → ℝ) × (ι → ℝ)))
    [IsProbabilityMeasure μ] (hμ : ∀ s, MeasurePreserving (rot s) μ μ) (D : ℕ)
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ D) (θ : ℝ) (hθ : 0 ≤ θ) :
    μ {p | sgn (MvPolynomial.eval p.1 P) ≠ sgn (MvPolynomial.eval (rot θ p).1 P)} ≤
      ENNReal.ofReal (D * θ / Real.pi) := by
  refine (measure_mono fun p hp => ?_).trans (rotation_hit μ hμ D P hP θ hθ)
  have hc := (isTrig_restrict P D hP p).continuous
  have h0 : MvPolynomial.eval p.1 P = MvPolynomial.eval (rot 0 p).1 P := by rw [rot_zero]
  rw [mem_ofPred_eq, h0] at hp
  refine ⟨?_, exists_zero_of_sgn_ne hc hθ hp⟩
  by_contra hno
  push Not at hno
  exact hp (by rw [hno, hno])

/-- Lemma 1.4 given a lower tail. -/
theorem small_values (D : ℕ) (hD : 1 ≤ D) : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν],
    (∀ s, MeasurePreserving (rot s) (ν.prod ν) (ν.prod ν)) →
    ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ D → ∀ m c u : ℝ, 0 < m → 0 < c → 0 ≤ u →
      ENNReal.ofReal c ≤ ν {x | m ≤ |MvPolynomial.eval x P|} →
      ν {x | |MvPolynomial.eval x P| ≤ u} ≤
        ENNReal.ofReal (K / c * (u / m) ^ (1 / (2 * D : ℝ))) := by
  obtain ⟨K, hK, hcirc⟩ := circle_small_values D hD
  refine ⟨K, hK, fun {ι} _ ν _ hν P hP m c u hm hc hu hlow => ?_⟩
  have hpi := Real.two_le_pi
  have hPc : Continuous fun x : ι → ℝ => |MvPolynomial.eval x P| :=
    (continuous_mvEval P).abs
  have hA : MeasurableSet {x : ι → ℝ | |MvPolynomial.eval x P| ≤ u} :=
    (isClosed_le hPc continuous_const).measurableSet
  have hB : MeasurableSet {x : ι → ℝ | m ≤ |MvPolynomial.eval x P|} :=
    (isClosed_le continuous_const hPc).measurableSet
  have hexp : (0 : ℝ) ≤ 1 / (2 * D : ℝ) := by positivity
  have h := rotation_average (ν.prod ν) hν _ (hA.prod hB)
    (ENNReal.ofReal (K * (u / m) ^ (1 / (2 * D : ℝ)))) fun p => by
      by_cases h0 : ∃ w, m ≤ |MvPolynomial.eval (rot w p).1 P|
      · obtain ⟨w, hw⟩ := h0
        have hw0 : MvPolynomial.eval (rot w p).1 P ≠ 0 := fun h => by
          rw [h, abs_zero] at hw; linarith
        refine (measure_mono ?_).trans
          ((hcirc _ (isTrig_restrict P D hP p) 0 w u hu hw0).trans ?_)
        · exact fun s hs => ⟨hs.1, hs.2.1⟩
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK.le)
          exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hu hm hw) hexp
      · refine le_of_eq_of_le ?_ (zero_le (a := ENNReal.ofReal (K * (u / m) ^ (1 / (2 * D : ℝ)))))
        convert measure_empty (μ := (volume : Measure ℝ))
        ext s
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, -, hs⟩
        refine h0 ⟨s + Real.pi / 2, ?_⟩
        rw [← rot_rot, rot_pi_half]
        exact hs
  rw [Measure.prod_prod] at h
  have h1 : ENNReal.ofReal c * ν {x | |MvPolynomial.eval x P| ≤ u} ≤
      ENNReal.ofReal c * ENNReal.ofReal (K / c * (u / m) ^ (1 / (2 * D : ℝ))) := by
    rw [← ENNReal.ofReal_mul hc.le, show c * (K / c * (u / m) ^ (1 / (2 * D : ℝ))) =
      K * (u / m) ^ (1 / (2 * D : ℝ)) by field_simp]
    refine le_trans ?_ h
    rw [mul_comm]
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le (a := _)) (?_ : (1 : ENNReal) ≤ _))
    · exact mul_le_mul_right hlow _
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hc) ENNReal.ofReal_ne_top).1 h1

end
end Sharp
