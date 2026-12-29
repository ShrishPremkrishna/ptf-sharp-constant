import Sharp.Multiplicity.Cover
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Induction on the order of a zero. The fixed window works for every
nonzero derivative. The signs of the pivot polynomials are unrestricted
on ties. -/
namespace Sharp.Multiplicity
open Polynomial Filter Finset Topology
noncomputable section

def AllIsolated (h : ℝ[X]) (r ρ : ℝ) : Prop :=
  ∀ k : ℕ, derivative^[k] h ≠ 0 → Isolated (derivative^[k] h) r ρ

lemma AllIsolated.self {h : ℝ[X]} {r ρ : ℝ} (hiso : AllIsolated h r ρ) (hn : h ≠ 0) :
    Isolated h r ρ := hiso 0 hn

lemma AllIsolated.next {h : ℝ[X]} {r ρ : ℝ} (hiso : AllIsolated h r ρ) :
    AllIsolated h.derivative r ρ := by
  intro k
  simpa only [Function.iterate_succ_apply] using hiso (k+1)

lemma nonzero_derivative {h : ℝ[X]} {r : ℝ} (hn : h ≠ 0) (hr : h.eval r = 0) :
    h.derivative ≠ 0 := by
  intro hz
  have he := eq_C_of_derivative_eq_zero hz
  rw [he, eval_C] at hr
  exact hn (he.trans (by rw [hr, map_zero]))

lemma base_window {h : ℝ[X]} {r ρ : ℝ} (hρ : 0 < ρ) (hr : h.eval r ≠ 0)
    (hiso : Isolated h r ρ) :
    ∀ x ∈ Set.Icc (r-ρ) (r+ρ), ∀ z, h.eval z = 0 → ρ ≤ |x-z| := by
  rintro x ⟨h₁,h₂⟩ z hz
  by_contra! h
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h
  exact hr ((hiso z ⟨by linarith, by linarith⟩ hz) ▸ hz)

/-- The quantitative inputs used in the two discarded-coordinate estimates. -/
def BinBounds : Prop :=
  ∀ {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {a : Weights n} {q : Family n},
    Inputs d h a q → LowBound a q ∧ MatchBound a q

def MultiplicityBound : Prop :=
  ∀ {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {a : Weights n} {q : Family n},
    Inputs d h a q → ∀ r ρ : ℝ, 0 < ρ → AllIsolated h r ρ →
    localBound (localized a (Set.Icc (r-ρ) (r+ρ))) a q
      ((h.rootMultiplicity r : ℝ) * (2 * gphi r))

theorem local_induction (away : Away) (corr : FirstCorrelation) (bins : BinBounds) :
    MultiplicityBound := by
  intro n d h a q ha r ρ hρ hiso
  generalize hj : h.rootMultiplicity r = j
  induction j generalizing h q with
  | zero =>
    have hn : h.eval r ≠ 0 := fun h0 =>
      ha.nonzero (rootMultiplicity_eq_zero_iff.mp hj h0)
    rw [Nat.cast_zero, zero_mul]
    exact away ha _ ρ hρ (base_window hρ hn (hiso.self ha.nonzero))
  | succ j ih =>
    have hr : h.IsRoot r := (rootMultiplicity_pos ha.nonzero).mp (by omega)
    have hd := nonzero_derivative ha.nonzero hr
    have hj' : h.derivative.rootMultiplicity r = j := by
      rw [derivative_rootMultiplicity_of_root hr, hj, Nat.add_sub_cancel]
    obtain ⟨hlo,hma⟩ := bins ha
    have hp : 0 ≤ gphi r := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 r
    rw [Nat.cast_succ, add_mul, one_mul]
    apply successor ha.degree ha.cap (fun v => (ha.unit v).le) ha.approx _ _ (by positivity)
      (make_cover _ ha hlo hma) _ (corr ha r ρ hρ hr hd (hiso.self ha.nonzero) (hiso.next.self hd))
    intro p hcap hclose
    have hh : h.derivative.natDegree ≤ d :=
      (natDegree_derivative_le h).trans ((Nat.sub_le _ _).trans ha.degree)
    have hinput : Inputs d h.derivative a p :=
      ⟨ha.hd, hd, hh, ha.grows, ha.nonneg, ha.unit, ha.small, hcap, hclose⟩
    exact ih hinput hiso.next hj'

end
end Sharp.Multiplicity
