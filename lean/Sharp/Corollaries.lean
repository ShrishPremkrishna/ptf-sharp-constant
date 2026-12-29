import Sharp.Result
import Sharp.Lower.Discard

/-! The intermediate estimates, with the inputs from earlier sections supplied. -/
namespace Sharp
open Filter Finset Topology
open scoped BigOperators
noncomputable section

private lemma walsh_disjoint_coeff {n : ℕ} {S T : Finset (Fin n)} (h : ¬ T ⊆ S) :
    coeff (walsh S) T = 0 := by
  obtain ⟨i,hi,hs⟩ := not_subset.mp h
  apply coeff_eq_zero _ _ hi
  intro x
  exact prod_congr rfl fun j hj => coord_flip_ne x (fun e => hs (e ▸ hj))

/-- Uniqueness in the Walsh expansion of §1.1. -/
theorem expansion_unique {n : ℕ} (q : Cube n → ℝ) (c : Finset (Fin n) → ℝ)
    (h : ∀ x, ∑ J, c J * walsh J x = q x) : c = coeff q := by
  classical
  funext J
  have he : coeff q J = ∑ S, c S * coeff (walsh S) J := by
    simp only [coeff, ← h, sum_mul, expect_sum_comm, ← mul_assoc, mul_expect]
  rw [he, sum_eq_single_of_mem J (mem_univ _)]
  · have hs (x : Cube n) : walsh J x * walsh J x = 1 := by
      simp only [walsh, ← prod_mul_distrib, coord_mul_self, prod_const_one]
    simp only [coeff, hs, Fintype.expect_const, mul_one]
  · intro S _ hne
    suffices coeff (walsh S) J = 0 by rw [this, mul_zero]
    by_cases hs : J ⊆ S
    · have h' : ¬S ⊆ J := fun hsj => hne (Subset.antisymm hsj hs)
      simpa only [coeff, mul_comm] using walsh_disjoint_coeff h'
    exact walsh_disjoint_coeff hs

/-- Local cost at a root of arbitrary multiplicity (§3.6). -/
theorem multiplicity_bound : Multiplicity.MultiplicityBound :=
  Multiplicity.local_induction away first_correlation Multiplicity.bin_bounds

/-- Uniform form of §3.7. -/
theorem one_dim (d : ℕ) (hd : 1 ≤ d) : OneDim d := oneDim_of_seq d (one_dim_seq d hd)

/-- Sequence consequence of the quantitative estimate of §6.1. The norm
on the coefficient vector a is the maximum absolute coordinate. -/
theorem ridge_transfer_seq {d : ℕ} {n : ℕ → ℕ}
    (a : ∀ v, Fin (n v) → ℝ) (h : ℕ → Polynomial ℝ) (p : Polynomial ℝ)
    (q : ∀ v, MvPolynomial (Fin (n v)) ℝ)
    (hu : ∀ v, ∑ i, a v i ^ 2 = 1)
    (ha : Tendsto (fun v => ‖a v‖) atTop (𝓝 0))
    (hc : ∀ j : ℕ, Tendsto (fun v => (h v).coeff j) atTop (𝓝 (p.coeff j)))
    (hh : ∀ v, (h v).natDegree ≤ d) (hm : ∀ v, Multi (q v))
    (hq : ∀ v, (q v).totalDegree ≤ d)
    (hg : Tendsto (fun v => gsq (q v - ridge (a v) (h v))) atTop (𝓝 0)) :
    Tendsto (fun v => 𝔼 x, (MvPolynomial.eval (coord x) (q v) -
      (h v).eval (clin (a v) x)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := ridge_transfer d
  let c (v : ℕ) (j : Fin (d+1)) := (h v).coeff j
  have hlim : Tendsto c atTop (𝓝 (fun j : Fin (d+1) => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  have hsq := ((continuous_usq d).tendsto _).comp hlim
  have hupper : Tendsto (fun v => 2 * gsq (q v - ridge (a v) (h v)) +
      K * ‖a v‖^2 * usq (h v)) atTop (𝓝 0) := by
    have htotal := (hg.const_mul 2).add (((ha.pow 2).const_mul K).mul hsq)
    have he (v) : pol d (c v) = h v := pol_coeff d (h v) (hh v)
    simpa only [Function.comp_apply, he, mul_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0)]
      using htotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => expect_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one)] with v hv
  exact hK _ (a v) _ (h v) (q v) (norm_nonneg _) hv.le (hu v)
    (fun i => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (a v) i)
    (hh v) (hm v) (hq v)

/-- The uniform planar estimate of §6.2. -/
theorem planar_uniform_final (d : ℕ) (hd : 1 ≤ d) : PlanarUniform d :=
  planar_uniform_of_oneDim d hd (one_dim d hd)

/-! The five estimates of §7.3. -/
theorem small_norm : SmallNorm := small_norm_of smooth_transfer
theorem small_ratio : SmallRatio := small_ratio_of smooth_transfer
theorem not_planar : NotPlanar := not_planar_of smooth_transfer
theorem large_influence : LargeInfluence := large_influence_of slice_influences
theorem score_bound : ScoreBound := score_bound_of smooth_transfer

/-- The regular-input upper bound of §8.1. -/
theorem regular_upper (d : ℕ) (hd : 1 ≤ d) : RegularUpper d :=
  regular_upper_of hd Mesh.scale_selection smooth_transfer slice_influences
    (planar_uniform_final d hd)

/-- The upper bound of §8.2. -/
theorem upper_bound (d : ℕ) (hd : 1 ≤ d) : UpperBound d :=
  upper_of_regular hd tree_bound (regular_upper d hd)

end
end Sharp
