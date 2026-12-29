import Sharp.Multiplicity.Limit
import Sharp.Mask
import Sharp.Lower.Statements
import Sharp.Degree
import Sharp.Arc.Defs

/-! The common window and sequence notation of §§3.5–7. -/
namespace Sharp.Multiplicity
open Filter Finset Polynomial Topology
open scoped BigOperators
noncomputable section

abbrev Family (n : ℕ → ℕ) := ∀ v : ℕ, Cube (n v) → ℝ
abbrev Subsets (n : ℕ → ℕ) := ∀ v : ℕ, Finset (Fin (n v))
abbrev Weights (n : ℕ → ℕ) := ∀ v : ℕ, Fin (n v) → ℝ
abbrev Windows (n : ℕ → ℕ) := ∀ v : ℕ, ℝ → EdgeWeight (n v)

variable {n : ℕ → ℕ}

def approximates (b : Weights n) (q : Family n) (h : ℝ[X]) :=
  Tendsto (fun v => 𝔼 x, (q v x - h.eval (clin (b v) x)) ^ 2) atTop (𝓝 0)

def weight (b : Weights n) (S : Subsets n) (v : ℕ) := ∑ i ∈ S v, b v i

def charge (W : Windows n) (S : Subsets n) (q : Family n) (p : ℝ × ℕ) :=
  (W p.2 p.1).localCost (S p.2) (signFn (q p.2))

def first (W : Windows n) (S : Subsets n) (q r : Family n) (p : ℝ × ℕ) :=
  (W p.2 p.1).correlation (S p.2) (signFn (q p.2)) (signFn (r p.2))

def part (S C : Subsets n) : Subsets n := fun v => S v ∩ C v

def localBound (W : Windows n) (b : Weights n) (q : Family n) (a : ℝ) :=
  ∀ S : Subsets n, Negligible n (fun p => charge W S q p - a * weight b S p.2)

def fixedSum {t : ℕ} (a : Fin t → ℝ) (T : Finset (Fin t)) (x : Cube t) :=
  ∑ i ∈ Tᶜ, a i * coord x i

def gate {t : ℕ} (a : Fin t → ℝ) (I : Set ℝ) (T : Finset (Fin t)) (x : Cube t) :=
  I.indicator (fun _ => (1:ℝ)) (fixedSum a T x)

lemma gate_mem {t : ℕ} (a : Fin t → ℝ) (I : Set ℝ) (T : Finset (Fin t)) (x : Cube t) :
    gate a I T x ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold gate Set.indicator
  split <;> simp

lemma gate_fixed {t : ℕ} (a : Fin t → ℝ) (I : Set ℝ) (T : Finset (Fin t)) (z y : Cube t) :
    gate a I T (splice T z y) = gate a I T z := by
  unfold gate fixedSum
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [coord, splice, mem_compl.mp hi]

lemma included {t : ℕ} {κ : ℝ} (hk : 0 < κ) (i : Fin t) :
    (∑ T : Finset (Fin t), if i ∈ T then mask κ T / κ else 0) = 1 := by
  simpa only [ite_div, zero_div, div_self hk.ne'] using
    (show (∑ T : Finset (Fin t), (if i ∈ T then mask κ T else 0) / κ) = 1 by
      rw [← sum_div, mask_marginal, div_self hk.ne'])

def window {t : ℕ} (a : Fin t → ℝ) (I : Set ℝ) (κ : ℝ) : EdgeWeight t :=
  if h : 0 < κ ∧ κ ≤ 1 then
    EdgeWeight.ofMask (fun T => mask κ T / κ)
      (fun T => div_nonneg (mask_nonneg h.1.le h.2 T) h.1.le) (included h.1)
      (gate a I) (gate_mem a I) (gate_fixed a I)
  else ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ => rfl⟩

lemma window_cost {t : ℕ} (a : Fin t → ℝ) (I : Set ℝ) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (S : Finset (Fin t)) (f : Cube t → ℝ) :
    (window a I κ).localCost S f =
      ∑ T, mask κ T / κ * 𝔼 z, gate a I T z * cost (S ∩ T) (slice T z f) := by
  rw [window, dif_pos ⟨hk,hk'⟩, EdgeWeight.ofMask_cost]

def localized (b : Weights n) (I : Set ℝ) : Windows n := fun v => window (b v) I

structure Inputs (d : ℕ) (h : ℝ[X]) (b : Weights n) (q : Family n) : Prop where
  hd : 1 ≤ d
  nonzero : h ≠ 0
  degree : h.natDegree ≤ d
  grows : Tendsto n atTop atTop
  nonneg : ∀ v i, 0 ≤ b v i
  unit : ∀ v, ∑ i, b v i ^ 2 = 1
  small : ∀ τ : ℝ, 0 < τ → ∀ᶠ v in atTop, ∀ i, b v i ≤ τ
  cap : ∀ v, HasDegree d (q v)
  approx : approximates b q h

def Isolated (h : ℝ[X]) (r ρ : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (r-3*ρ) (r+3*ρ), h.eval x = 0 → x = r

def Away : Prop := ∀ {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {b : Weights n} {q : Family n},
  Inputs d h b q → ∀ I : Set ℝ, ∀ ρ : ℝ, 0 < ρ →
    (∀ x ∈ I, ∀ r : ℝ, h.eval r = 0 → ρ ≤ |x-r|) →
    localBound (localized b I) b q 0

def FirstCorrelation : Prop := ∀ {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {b : Weights n} {q : Family n},
  Inputs d h b q → ∀ r ρ : ℝ, 0 < ρ → h.eval r = 0 → h.derivative ≠ 0 →
    Isolated h r ρ → Isolated h.derivative r ρ →
    ∀ p : Family n, approximates b p h.derivative → ∀ U : Subsets n,
      Negligible n (fun z => first (localized b (Set.Icc (r-ρ) (r+ρ))) U q p z -
        2 * gphi r * weight b U z.2)

end
end Sharp.Multiplicity
