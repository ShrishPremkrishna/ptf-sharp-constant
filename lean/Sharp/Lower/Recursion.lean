import Sharp.Lower.GaussLinear

/-! Splitting off the first coordinate, on the cube and on Gaussian space. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem expect_cons (F : Cube (n + 1) → ℝ) :
    𝔼 x, F x = 𝔼 x : Cube n, (F (Fin.cons true x) + F (Fin.cons false x)) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_div, sum_add_distrib]
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ,
    Fintype.card_fin, pow_succ]
  push_cast; field_simp; rfl

theorem clin_cons (a : Fin (n + 1) → ℝ) (b : Bool) (x : Cube n) :
    clin a (Fin.cons b x) = a 0 * (if b then 1 else -1) + clin (Fin.tail a) x := by
  simp [clin, lin, coord, Fin.sum_univ_succ, Fin.tail]

theorem lin_cons (a : Fin (n + 1) → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    lin a (Fin.cons t y) = a 0 * t + lin (Fin.tail a) y := by
  simp [lin, Fin.sum_univ_succ, Fin.tail]

theorem lin_split (a : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    lin a x = a 0 * x 0 + lin (Fin.tail a) (Fin.tail x) := by
  simp [lin, Fin.sum_univ_succ, Fin.tail]

theorem gauss_cons :
    MeasurePreserving (fun x : Fin (n + 1) → ℝ => (x 0, Fin.tail x))
      (gauss (Fin (n + 1))) ((gaussianReal 0 1).prod (gauss (Fin n))) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0

theorem integral_lin_cons (a : Fin (n + 1) → ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ x, F (lin a x) ∂gauss (Fin (n + 1)) =
      ∫ z, F (a 0 * z.1 + lin (Fin.tail a) z.2) ∂(gaussianReal 0 1).prod (gauss (Fin n)) := by
  have hm : Measurable fun z : ℝ × (Fin n → ℝ) => F (a 0 * z.1 + lin (Fin.tail a) z.2) := by
    refine hF.comp ((measurable_fst.const_mul _).add ?_)
    unfold lin
    fun_prop
  rw [← gauss_cons.map_eq, integral_map gauss_cons.measurable.aemeasurable
    hm.aestronglyMeasurable]
  simp_rw [lin_split a]

theorem measurable_lin {ι : Type} [Fintype ι] (a : ι → ℝ) : Measurable (lin a) := by
  unfold lin; fun_prop

theorem integral_lin {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (F : ℝ → ℝ)
    (hF : Measurable F) : ∫ x, F (lin a x) ∂gauss ι =
      ∫ t, F t ∂gaussianReal 0 (Real.toNNReal (∑ i, a i ^ 2)) := by
  rw [← gauss_lin a, integral_map _ hF.aestronglyMeasurable]
  exact (measurable_lin a).aemeasurable

theorem sum_cons (a : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    ∑ i, f (a i) = f (a 0) + ∑ i, f (Fin.tail a i) := by
  rw [Fin.sum_univ_succ]; rfl

end
end Sharp
