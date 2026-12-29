import Sharp.Multiplicity.Window
import Sharp.Multiplicity.Selection

/-! The successor step of §3.6. The class partition may depend on the desired
slack, but its labels and chosen polynomials never depend on the window mask.
All assertions are about the actual functions on varying cubes. -/
namespace Sharp.Multiplicity
open Filter Finset Polynomial Topology
open scoped BigOperators
noncomputable section
variable {n : ℕ → ℕ}

/-- A partition's only obligations at a fixed desired error. Empty labels
are allowed. The same positive L and upper sequence τ work for every label. -/
structure Cover (W : Windows n) (b : Weights n) (q : Family n) (ε : ℝ) where
  H : ℕ
  C : Fin H → Subsets n
  L : ℝ
  pos : 0 < L
  lower : ∀ k v i, i ∈ C k v → L ≤ ((C k v).card:ℝ) * b v i ^ 2
  τ : ℕ → ℝ
  small : Tendsto τ atTop (𝓝 0)
  upper : ∀ k v i, i ∈ C k v → 0 < b v i ∧ b v i ≤ τ v
  mass : ∀ S v, ∑ k, weight b (part S (C k)) v ≤ weight b S v
  drop : ∀ S, ∀ᶠ p in scales, charge W S q p +
    4 * (∑ k, 𝔼 i ∈ C k p.2, classMismatch (C k p.2) (q p.2) i) ≤
      (∑ k, charge W (part S (C k)) q p) + ε * Real.sqrt (n p.2)

variable {d : ℕ} {W : Windows n} {b : Weights n} {q : Family n} {h : ℝ[X]} {ε : ℝ}

theorem Cover.choose (A : Cover W b q ε) (hh : h.natDegree ≤ d)
    (hq : ∀ v, HasDegree d (q v)) (hb : ∀ v, ∑ i, b v i ^ 2 ≤ 1)
    (happrox : approximates b q h) (k : Fin A.H) :
    ∃ r : Family n, (∀ v, HasDegree d (r v)) ∧ approximates b r h.derivative ∧
      ∀ S p, charge W (part S (A.C k)) q p ≤ first W (part S (A.C k)) q r p +
        charge W (part S (A.C k)) r p +
        4 * (𝔼 i ∈ A.C k p.2, classMismatch (A.C k p.2) (q p.2) i) := by
  have hchoose (v : ℕ) := select_class h hh (q v) (hq v) (b v) (hb v)
    (A.pos) (A.lower k v) (A.upper k v)
  choose r hr herror hstep using hchoose
  refine ⟨r, hr, ?_, fun S p => hstep p.2 (W p.2 p.1) (S p.2)⟩
  unfold approximates at happrox ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun v => expect_nonneg fun _ _ => sq_nonneg _) herror
  have h₁ := ((happrox.const_mul (d:ℝ)).div_const A.L).const_mul 4
  have h₂ := (A.small.pow 2).const_mul (4*|differenceConstant h|)
  simpa using h₁.add h₂

theorem successor (hh : h.natDegree ≤ d)
    (hq : ∀ v, HasDegree d (q v)) (hb : ∀ v, ∑ i, b v i ^ 2 ≤ 1)
    (happrox : approximates b q h) (a c : ℝ) (hac : 0 ≤ a+c)
    (covers : ∀ ε : ℝ, 0 < ε → Nonempty (Cover W b q ε))
    (ih : ∀ r : Family n, (∀ v, HasDegree d (r v)) → approximates b r h.derivative →
      localBound W b r a)
    (corr : ∀ r : Family n, approximates b r h.derivative → ∀ U : Subsets n,
      Negligible n (fun p => first W U q r p - c * weight b U p.2)) :
    localBound W b q (a+c) := by
  intro S
  apply assemble
  intro η hη
  obtain ⟨A⟩ := covers η hη
  choose r hr hclose hstep using A.choose hh hq hb happrox
  let U (k : Fin A.H) := part S (A.C k)
  let u (k : Fin A.H) (p : ℝ × ℕ) := charge W (U k) (r k) p - a * weight b (U k) p.2
  let v (k : Fin A.H) (p : ℝ × ℕ) := first W (U k) q (r k) p - c * weight b (U k) p.2
  refine ⟨A.H, u, v, fun k => ih _ (hr k) (hclose k) (U k),
    fun k => corr _ (hclose k) (U k), ?_⟩
  filter_upwards [A.drop S] with p hp
  have hsum := sum_le_sum (s := univ) fun k _ => hstep k S p
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmass := mul_le_mul_of_nonneg_left (A.mass S p.2) hac
  simp only [u, v, U, sum_sub_distrib, ← mul_sum]
  linarith only [hsum, hmass, hp]

end
end Sharp.Multiplicity
