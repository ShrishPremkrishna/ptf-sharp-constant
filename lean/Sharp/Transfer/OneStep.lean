import Sharp.Transfer.Corner
import Sharp.Lower.Lindeberg

/-! One-coordinate comparison in §7.3. Only the restrictions to straight
lines have to satisfy a uniform cubic Taylor bound. -/
namespace Sharp.Corner
open MeasureTheory ProbabilityTheory
noncomputable section

def sym (f : ℝ → ℝ) (t : ℝ) := (f t + f (-t))/2

lemma estimate_of_test {f : ℝ → ℝ} {M : ℝ} (h : Test f M) (hp : 0 ≤ M) :
    EvenEstimate (sym f) M := by
  obtain ⟨c₁,c₂,hc⟩ := h.taylor
  apply from_taylor f (c₁ := c₁ 0) (c₂ := c₂ 0) hp
  intro t
  simpa using hc 0 t

lemma mean_estimate {f g : ℝ → ℝ} {M : ℝ}
    (hf : EvenEstimate f M) (hg : EvenEstimate g M) :
    EvenEstimate (fun t => (f t + g t)/2) M := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨(a+b)/2, fun t ht ht' => ?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ha t ht ht')
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hb t ht ht')
  exact abs_le.mpr (by constructor <;> linarith)

theorem one_coordinate (G : ℝ → ℝ → ℝ) {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+b^2 = 1) (hp : 0 ≤ M) (he : ∀ x y, G x (-y) = G x y)
    (hx : ∀ y, Test (fun x => G x y) M) (hy : ∀ x, Test (G x) M)
    (hd : Test (fun t => G (a*t) (b*t)) M) :
    |a^2 * ((G 1 0 + G (-1) 0)/2) + b^2 * G 0 1 -
      ∫ v, G (a*v) b ∂gaussianReal 0 1| ≤ 39*M := by
  let A (x y : ℝ) := (G x y + G (-x) y)/2
  have h₁ : EvenEstimate (fun t => A (a*t) (b*t)) M := by
    have h := estimate_of_test hd hp
    unfold sym at h
    simpa only [mul_neg, he, A] using h
  have h₂ (x) : EvenEstimate (A x) M := by
    have aux (u : ℝ) : EvenEstimate (G u) M := by
      have h := estimate_of_test (hy u) hp
      have h' : sym (G u) = G u := by
        funext t
        rw [sym, he]
        ring
      rwa [h'] at h
    exact mean_estimate (aux x) (aux (-x))
  have h₃ := compare (A := A) ha hb hab h₁ (fun y => estimate_of_test (hx y) hp) h₂
  have h₄ := one_step (hx b) hp 0 a
  have ha' : |a| ^ 3 ≤ 1 := by
    rw [abs_of_nonneg ha]
    exact pow_le_one₀ ha (by nlinarith [sq_nonneg b])
  have h₅ := h₄.trans (mul_le_of_le_one_right (by positivity) ha')
  have h₀ : A 0 1 = G 0 1 := by unfold A; rw [neg_zero]; ring
  rw [h₀] at h₃
  simp only [zero_add, zero_sub] at h₅
  have hf := (abs_sub_le (a^2 * A 1 0 + b^2 * G 0 1) (A a b)
    (∫ v, G (a*v) b ∂gaussianReal 0 1))
  rw [abs_sub_comm _ (A a b)] at hf
  exact hf.trans ((add_le_add h₃ h₅).trans (le_of_eq (by ring)))

end
end Sharp.Corner
