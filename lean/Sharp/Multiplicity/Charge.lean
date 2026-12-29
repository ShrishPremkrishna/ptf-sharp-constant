import Sharp.Multiplicity.Bins

/-! Add the classes at fixed accuracy. All costs of the discarded coordinates
are paid with global bounds, even after localizing the retained edges. -/
namespace Sharp.Multiplicity
open Finset Real
noncomputable section
variable {n : ℕ}

lemma kept_inter_disjoint (a : Fin n → ℝ) (b σ ν : ℝ) (S : Finset (Fin n)) :
    (↑(univ : Finset (Fin (width b σ))) : Set _).PairwiseDisjoint
      (fun k => S ∩ kept a b σ ν k) := by
  intro k _ l _ hkl
  exact Disjoint.mono inter_subset_right inter_subset_right
    (kept_disjoint a b σ ν (Set.mem_univ k) (Set.mem_univ l) hkl)

lemma weight_le (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (b σ ν : ℝ) (S : Finset (Fin n)) :
    (∑ k, ∑ i ∈ S ∩ kept a b σ ν k, a i) ≤ ∑ i ∈ S, a i := by
  rw [← sum_biUnion (kept_inter_disjoint a b σ ν S)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ha i)
  intro i hi
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
  exact (mem_inter.mp h).1

lemma weighted_mono (W : EdgeWeight n) (f : Cube n → ℝ) {S T : Finset (Fin n)}
    (hst : S ⊆ T) : W.localCost S f ≤ W.localCost T f := by
  unfold EdgeWeight.localCost
  apply sum_le_sum_of_subset_of_nonneg hst
  intro i _ _
  refine expect_nonneg fun x _ => mul_nonneg (W.nonneg i x) ?_
  unfold changes
  split <;> norm_num

lemma weighted_union (W : EdgeWeight n) (f : Cube n → ℝ) (S T : Finset (Fin n)) :
    W.localCost (S ∪ T) f ≤ W.localCost S f + W.localCost T f := by
  have h : W.localCost (S ∪ T) f + W.localCost (S ∩ T) f = W.localCost S f + W.localCost T f :=
    by unfold EdgeWeight.localCost; exact sum_union_inter
  exact (le_add_of_nonneg_right (W.localCost_nonneg _ _)).trans h.le

lemma weighted_cover (a : Fin n → ℝ) {b σ : ℝ} (hb : 0 < b) (hs : 0 < σ) (ν : ℝ)
    (W : EdgeWeight n) (f : Cube n → ℝ) (S : Finset (Fin n)) :
    W.localCost S f ≤ (∑ k, W.localCost (S ∩ kept a b σ ν k) f) +
      cost (low a b) f + cost (high a b) f + cost (discarded a b σ ν) f := by
  let U := univ.biUnion (fun k => S ∩ kept a b σ ν k)
  have hu : W.localCost U f = ∑ k, W.localCost (S ∩ kept a b σ ν k) f :=
    sum_biUnion (kept_inter_disjoint a b σ ν S)
  rw [← hu]
  have hm : S ⊆ U ∪ low a b ∪ high a b ∪ discarded a b σ ν := by
    intro i hi
    simp only [mem_union]
    rcases cover_all a hb hs ν i with h | h | h | ⟨k,h⟩
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl (mem_biUnion.mpr ⟨k,mem_univ _,mem_inter.mpr ⟨hi,h⟩⟩)))
  refine (weighted_mono W f hm).trans ((weighted_union _ _ _ _).trans ?_)
  apply add_le_add _ (W.localCost_le _ _)
  apply (weighted_union _ _ _ _).trans
  apply add_le_add _ (W.localCost_le _ _)
  exact (weighted_union _ _ _ _).trans (add_le_add le_rfl (W.localCost_le _ _))

lemma high_le {d : ℕ} (hd : 1 ≤ d) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1)
    {b : ℝ} (hb : 0 < b) {q : Cube n → ℝ} (hq : HasDegree d q) :
    cost (high a b) (signFn q) ≤ coarseConstant d * b * √(n:ℝ) := by
  apply (hq.cost_le hd _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (coarseConstant_ge_one hd))
  rw [sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
  exact ⟨by positivity, high_count a b ha⟩

lemma discarded_le {d : ℕ} (hd : 1 ≤ d) (a : Fin n → ℝ) (b σ : ℝ) {ν : ℝ}
    (hν : 0 < ν) {q : Cube n → ℝ} (hq : HasDegree d q) :
    cost (discarded a b σ ν) (signFn q) ≤
      coarseConstant d * √(width b σ * ν) * √(n:ℝ) := by
  apply (hq.cost_le hd _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (coarseConstant_ge_one hd))
  rw [sqrt_le_iff, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_assoc]
  exact ⟨by positivity, discarded_count a b σ hν⟩

end
end Sharp.Multiplicity
