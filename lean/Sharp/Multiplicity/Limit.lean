import Sharp.ClassSum
import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Order.Basic

/-! Taking the sequence limit first at each fixed localization probability. -/
namespace Sharp.Multiplicity
open Finset Filter Topology
open scoped BigOperators
noncomputable section

abbrev scales : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

/-- An upper error of o(√n), with no sign requirement on the error.
In the application n v eventually tends to infinity. -/
def Negligible (n : ℕ → ℕ) (g : ℝ × ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in scales, g p ≤ ε * Real.sqrt (n p.2)

lemma negligible_iff {n : ℕ → ℕ} {g : ℝ × ℕ → ℝ} :
    Negligible n g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ κ in 𝓝[>] (0:ℝ),
      ∀ᶠ v in atTop, g (κ,v) ≤ ε * Real.sqrt (n v) := Iff.rfl

lemma Negligible.add {n : ℕ → ℕ} {f g : ℝ × ℕ → ℝ}
    (hf : Negligible n f) (hg : Negligible n g) : Negligible n (fun p => f p + g p) := by
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with p h₁ h₂
  linarith

lemma negligible_sum {n : ℕ → ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ × ℕ → ℝ) (h : ∀ i ∈ s, Negligible n (f i)) :
    Negligible n (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun p => by simp; positivity
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The number H of classes may depend on the target accuracy. Each pivot
and its two estimates are used for every κ and every sequence index. -/
theorem assemble {n : ℕ → ℕ} {g : ℝ × ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (H : ℕ) (u v : Fin H → ℝ × ℕ → ℝ),
      (∀ i, Negligible n (u i)) ∧ (∀ i, Negligible n (v i)) ∧
      ∀ᶠ p in scales, g p ≤ (∑ i, u i p) + (∑ i, v i p) + ε * Real.sqrt (n p.2)) :
    Negligible n g := by
  intro ε hε
  obtain ⟨H,u,v,hu,hv,hs⟩ := h (ε/2) (half_pos hε)
  have hsum := (negligible_sum univ u (fun i _ => hu i)).add
    (negligible_sum univ v (fun i _ => hv i))
  filter_upwards [hs, hsum (ε/2) (half_pos hε)] with p h₁ h₂
  linarith

end
end Sharp.Multiplicity
