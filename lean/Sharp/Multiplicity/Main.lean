import Sharp.Multiplicity.Roots
import Sharp.Lower.TreeStatements

/-! §3.7. Sum the finitely many local estimates at the same κ before
discarding that parameter. Extra coverage is harmless by nonnegativity. -/
namespace Sharp.Multiplicity
open Polynomial Finset Filter Topology
open scoped BigOperators
noncomputable section
variable {n : ℕ → ℕ} {d : ℕ} {h : ℝ[X]} {a : Weights n} {q : Family n}

lemma weight_univ (ha : Inputs d h a q) (v : ℕ) :
    weight a (fun _ => univ) v ≤ Real.sqrt (n v) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (n v) => (1:ℝ)) (a v)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin,
    ha.unit] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma nSum_nonneg' (h : ℝ[X]) : 0 ≤ nSum h := by
  have hs := multiplicity_sum h
  have hp (r) : 0 ≤ gphi r := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 r
  have hsum : 0 ≤ ∑ r ∈ h.roots.toFinset, (h.rootMultiplicity r : ℝ) * (2*gphi r) :=
    sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hp _))
  linarith

theorem global_of_local (away : Away) (hloc : MultiplicityBound) (ha : Inputs d h a q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v in atTop,
      AS (signFn (q v)) ≤ (2 * nSum h + ε) * Real.sqrt (n v) := by
  classical
  obtain ⟨ρ,hρ,hiso⟩ := isolated_many h
  let R := h.roots.toFinset
  let S : Subsets n := fun _ => univ
  let I (r : ℝ) := Set.Icc (r-ρ) (r+ρ)
  let outside := localized a (rest R ρ)
  let inside (r : ℝ) := localized a (I r)
  let c (r : ℝ) := (h.rootMultiplicity r : ℝ) * (2 * gphi r)
  have ha₀ : Negligible n (charge outside S q) := by
    have hb := away ha (rest R ρ) ρ hρ (fun x hx r hr =>
      hx r (Multiset.mem_toFinset.mpr ((mem_roots ha.nonzero).mpr hr))) S
    simpa only [zero_mul, sub_zero] using hb
  have hroots := negligible_sum (n := n) R
    (fun r p => charge (inside r) S q p - c r * weight a S p.2)
    (fun r hr => hloc ha r ρ hρ (hiso r hr) S)
  intro ε hε
  have hlim := negligible_iff.mp (ha₀.add hroots) ε hε
  have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ := self_mem_nhdsWithin
  obtain ⟨κ,hκ,hκ1,hv⟩ := (hpos.and (hsmall.and hlim)).exists
  filter_upwards [hv] with v hbound
  have hcov : AS (signFn (q v)) ≤ charge outside S q (κ,v) +
      ∑ r ∈ R, charge (inside r) S q (κ,v) := charge_cover (a v) R ρ hκ hκ1.le _
  have hc : ∑ r ∈ R, c r = 2*nSum h := multiplicity_sum h
  have hmain := mul_le_mul_of_nonneg_left (weight_univ ha v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (nSum_nonneg' h))
  change 2*nSum h * weight a S v ≤ _ at hmain
  simp only [sum_sub_distrib, ← sum_mul, hc] at hbound
  linarith only [hcov,hbound,hmain]

theorem one_dim_seq_of (away : Away) (corr : FirstCorrelation) (bins : BinBounds)
    (d : ℕ) (hd : 1 ≤ d) : OneDimSeq d := by
  intro h hn hh n a q hg ha hu hs hq hc
  let f : Family n := fun v x => MvPolynomial.eval (coord x) (q v)
  have hi : Inputs d h a f :=
    ⟨hd,hn,hh,hg,ha,hu,hs,fun v => ⟨q v,hq v,fun _ => rfl⟩,hc⟩
  exact global_of_local away (local_induction away corr bins) hi

end
end Sharp.Multiplicity
