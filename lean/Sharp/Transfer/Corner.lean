import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-variable moment match using scalar remainders only. -/
namespace Sharp.Corner
noncomputable section

/-- A symmetric second order estimate on the interval [0,1]. -/
def EvenEstimate (f : ℝ → ℝ) (M : ℝ) :=
  ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t - f 0 - c*t^2| ≤ M

lemma interpolate {f : ℝ → ℝ} {M : ℝ} (h : EvenEstimate f M)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |f t - (t^2 * f 1 + (1-t^2)*f 0)| ≤ 2*M := by
  obtain ⟨c,hc⟩ := h
  have h1 := hc 1 zero_le_one le_rfl
  have h0 := hc t ht ht'
  have hm := (abs_nonneg _).trans h1
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  apply abs_le.mpr
  obtain ⟨ha,hb⟩ := abs_le.mp h0
  have hmul' : |t^2 * (f 1 - f 0 - c*1^2)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact hmul.trans (mul_le_of_le_one_left hm ht2)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hmul'
  constructor <;> linarith

lemma half {f : ℝ → ℝ} {M : ℝ} (h : EvenEstimate f M) :
    |4*f (1/2) - f 1 - 3*f 0| ≤ 8*M := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (interpolate h (t := 1/2) (by norm_num) (by norm_num))
  exact abs_le.mpr (by constructor <;> linarith)

lemma defect {A : ℝ → ℝ → ℝ} {M : ℝ}
    (hd : EvenEstimate (fun t => A t t) M)
    (hx : ∀ b, EvenEstimate (fun t => A t b) M)
    (hy : ∀ a, EvenEstimate (A a) M) :
    |A 1 1 - A 1 0 - A 0 1 + A 0 0| ≤ 32*M := by
  obtain ⟨d₁,d₂⟩ := abs_le.mp (half hd)
  obtain ⟨x₁,x₂⟩ := abs_le.mp (half (hx (1/2)))
  obtain ⟨y₁,y₂⟩ := abs_le.mp (half (hy 0))
  obtain ⟨z₁,z₂⟩ := abs_le.mp (half (hy 1))
  apply abs_le.mpr
  constructor <;> linarith

lemma scale {f : ℝ → ℝ} {M a : ℝ} (h : EvenEstimate f M) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    EvenEstimate (fun t => f (a*t)) M := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c*a^2, fun t ht ht' => ?_⟩
  simpa only [mul_zero, mul_pow, mul_assoc] using
    hc (a*t) (mul_nonneg ha ht) (mul_le_one₀ ha' ht ht')

/-- A product of two symmetric signs at radii a,b and a mixture of single
signs on the axes have the same second moments when a²+b²=1. -/
theorem compare {A : ℝ → ℝ → ℝ} {M a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2 + b^2 = 1)
    (hd : EvenEstimate (fun t => A (a*t) (b*t)) M)
    (hx : ∀ y, EvenEstimate (fun t => A t y) M)
    (hy : ∀ x, EvenEstimate (A x) M) :
    |A a b - (a^2 * A 1 0 + b^2 * A 0 1)| ≤ 36*M := by
  have ha' : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb' : b ≤ 1 := by nlinarith [sq_nonneg a]
  have h := defect (A := fun u v => A (a*u) (b*v)) hd
    (fun v => scale (hx (b*v)) ha ha') (fun u => scale (hy (a*u)) hb hb')
  simp only [mul_one, mul_zero] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨x₁,x₂⟩ := abs_le.mp (interpolate (hx 0) ha ha')
  obtain ⟨y₁,y₂⟩ := abs_le.mp (interpolate (hy 0) hb hb')
  apply abs_le.mpr
  constructor <;> linarith [congrArg (fun u => u * A 0 0) hab]

/-- This is the only Taylor input in the finite comparison. -/
lemma from_taylor (f : ℝ → ℝ) {M c₁ c₂ : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, |f t - f 0 - c₁*t - c₂*t^2| ≤ M * |t|^3) :
    EvenEstimate (fun t => (f t + f (-t))/2) M := by
  refine ⟨c₂, fun t ht ht' => ?_⟩
  have h1 : M * |t|^3 ≤ M := by
    rw [abs_of_nonneg ht]
    exact mul_le_of_le_one_right hM (pow_le_one₀ ht ht')
  obtain ⟨ha,hb⟩ := abs_le.mp ((h t).trans h1)
  have hn := h (-t)
  rw [abs_neg] at hn
  obtain ⟨hc,hd⟩ := abs_le.mp (hn.trans h1)
  simp only [neg_zero]
  exact abs_le.mpr (by constructor <;> linarith)

end
end Sharp.Corner
