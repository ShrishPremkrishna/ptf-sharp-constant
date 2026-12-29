import Sharp.Lower.TestsLines
import Sharp.Arc.ScoreBasic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename

/-! Adding variables which do not occur changes no Gaussian quantity. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {κ ι : Type} [Fintype κ] [Fintype ι] {e : κ → ι} (he : Function.Injective e)
include he

theorem ip_rename (P Q : MvPolynomial κ ℝ) :
    ip (MvPolynomial.rename e P) (MvPolynomial.rename e Q) = ip P Q := by
  classical
  have hm := gauss_comp he
  have h := integral_map (μ := gauss ι) hm.measurable.aemeasurable
    (f := fun x => MvPolynomial.eval x P * MvPolynomial.eval x Q)
    (by rw [hm.map_eq]; exact (ip_integrable P Q).aestronglyMeasurable)
  rw [hm.map_eq] at h
  unfold ip
  simp only [MvPolynomial.eval_rename]
  exact h.symm

theorem gsq_rename (P : MvPolynomial κ ℝ) : gsq (MvPolynomial.rename e P) = gsq P := by
  classical rw [gsq_eq, ip_rename he, gsq_eq]

theorem gmean_rename (P : MvPolynomial κ ℝ) : gmean (MvPolynomial.rename e P) = gmean P := by
  have h := ip_rename he P 1
  rw [map_one] at h
  rw [gmean_eq_ip, h, gmean_eq_ip]

theorem gvar_rename (P : MvPolynomial κ ℝ) : gvar (MvPolynomial.rename e P) = gvar P := by
  unfold gvar; rw [gsq_rename he, gmean_rename he]

omit [Fintype κ] [Fintype ι] he in
theorem pderiv_rename_notMem (P : MvPolynomial κ ℝ) {i : ι} (hi : i ∉ Set.range e) :
    MvPolynomial.pderiv i (MvPolynomial.rename e P) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => hi ?_
  obtain ⟨k, -, hk⟩ := mem_image.1 (MvPolynomial.vars_rename e P h)
  exact ⟨k, hk⟩

theorem energy_rename (P : MvPolynomial κ ℝ) (k : κ) :
    gsq (MvPolynomial.pderiv (e k) (MvPolynomial.rename e P)) = gsq (MvPolynomial.pderiv k P) := by
  rw [MvPolynomial.pderiv_rename he, gsq_rename he]

theorem genergy_rename (P : MvPolynomial κ ℝ) :
    genergy (MvPolynomial.rename e P) = genergy P := by
  unfold genergy Matrix.trace
  simp only [Matrix.diag_apply, gram_diag]
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [pderiv_rename_notMem P hi]; simp [gsq]
  · exact (energy_rename he P k).symm

theorem gramSq_rename (P : MvPolynomial κ ℝ) :
    gramSq (MvPolynomial.rename e P) = gramSq P := by
  simp only [gramSq_eq, gram]
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [pderiv_rename_notMem P hi]; simp [ip]
  · refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun l => ?_
    · rw [pderiv_rename_notMem P hi]; simp [ip]
    · rw [MvPolynomial.pderiv_rename he, MvPolynomial.pderiv_rename he, ip_rename he]

theorem planar_rename (δ : ℝ) (P : MvPolynomial κ ℝ) :
    Planar δ (MvPolynomial.rename e P) ↔ Planar δ P := by
  have h1 := genergy_rename he P
  have h2 := gramSq_rename he P
  unfold genergy at h1
  unfold gramSq at h2
  unfold Planar
  rw [h1, h2]

omit [Fintype κ] [Fintype ι] he in
theorem cval_rename (β : ℝ) (P : MvPolynomial κ ℝ) (w w' : ι → ℝ) :
    cval β (MvPolynomial.rename e P) w w' = cval β P (w ∘ e) (w' ∘ e) := by
  unfold cval
  rw [MvPolynomial.aeval_rename]; rfl

theorem score_rename (β θ ℓ : ℝ) (P : MvPolynomial κ ℝ) :
    score β θ ℓ (MvPolynomial.rename e P) = score β θ ℓ P := by
  have hN : gnorm (MvPolynomial.rename e P) = gnorm P := by
    show Real.sqrt (gsq _) = Real.sqrt (gsq _); rw [gsq_rename he]
  have hm : MeasurePreserving (fun p : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) =>
      (p.1 ∘ e, (p.2.1 ∘ e, p.2.2 ∘ e))) (gauss3 ι) (gauss3 κ) :=
    (gauss_comp he).prod ((gauss_comp he).prod (gauss_comp he))
  have h1 := continuous_pair β θ P
  have h := integral_map (μ := gauss3 ι) hm.measurable.aemeasurable
    (f := fun p => psi ℓ (cval β P p.2.1 p.1 / gnorm P) (cval β P (rot θ p.2).1 p.1 / gnorm P))
    (by rw [hm.map_eq]
        exact ((continuous_psi ℓ).comp (((continuous_fst.comp h1).div_const _).prodMk
          ((continuous_snd.comp h1).div_const _))).aestronglyMeasurable)
  rw [hm.map_eq] at h
  unfold score
  rw [h, hN]
  simp only [cval_rename]
  rfl

end
end Sharp
