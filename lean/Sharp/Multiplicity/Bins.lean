import Sharp.ClassSum
import Sharp.Subset
import Mathlib.Algebra.Order.Floor.Semiring

/-! Quantitative binning in §3.6, independently of the localization mask. -/
namespace Sharp.Multiplicity
open Finset Real
noncomputable section
variable {n : ℕ}

def low (a : Fin n → ℝ) (b : ℝ) := univ.filter (fun i => a i < b / √(n:ℝ))
def high (a : Fin n → ℝ) (b : ℝ) := univ.filter (fun i => 1 < b * √(n:ℝ) * a i)
def width (b σ : ℝ) := ⌊1 / b / σ⌋₊ + 1

def raw (a : Fin n → ℝ) (b σ : ℝ) (k : Fin (width b σ)) :=
  univ.filter fun i => b / √(n:ℝ) ≤ a i ∧ b * √(n:ℝ) * a i ≤ 1 ∧
    ⌊a i * √(n:ℝ) / σ⌋₊ = k.val

def kept (a : Fin n → ℝ) (b σ ν : ℝ) (k : Fin (width b σ)) :=
  if ν * n ≤ ((raw a b σ k).card : ℝ) then raw a b σ k else ∅

def discarded (a : Fin n → ℝ) (b σ ν : ℝ) :=
  univ.biUnion (fun k => raw a b σ k \ kept a b σ ν k)

lemma high_count (a : Fin n → ℝ) (b : ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    ((high a b).card : ℝ) ≤ b^2 * n := by
  calc
    _ = ∑ _i ∈ high a b, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ high a b, (b * √(n:ℝ) * a i)^2 := by
      refine sum_le_sum fun i hi => one_le_pow₀ ?_
      exact (mem_filter.mp hi).2.le
    _ ≤ ∑ i, (b * √(n:ℝ) * a i)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
    _ = _ := by simp only [mul_pow, sq_sqrt (Nat.cast_nonneg _), ← mul_sum, ha, mul_one]

lemma kept_sub (a : Fin n → ℝ) (b σ ν : ℝ) (k : Fin (width b σ)) :
    kept a b σ ν k ⊆ raw a b σ k := by
  unfold kept
  split <;> simp

lemma mem_kept {a : Fin n → ℝ} {b σ ν : ℝ} {k : Fin (width b σ)} {i : Fin n}
    (hi : i ∈ kept a b σ ν k) :
    b / √(n:ℝ) ≤ a i ∧ b * √(n:ℝ) * a i ≤ 1 ∧ ⌊a i * √(n:ℝ) / σ⌋₊ = k.val :=
  (mem_filter.mp (kept_sub a b σ ν k hi)).2

lemma kept_disjoint (a : Fin n → ℝ) (b σ ν : ℝ) :
    (Set.univ : Set (Fin (width b σ))).PairwiseDisjoint (kept a b σ ν) := by
  intro k _ l _ hkl
  refine disjoint_left.mpr fun i hk hl => hkl (Fin.ext ?_)
  exact (mem_kept hk).2.2.symm.trans (mem_kept hl).2.2

lemma kept_mass (a : Fin n → ℝ) (b σ ν : ℝ) :
    ∑ k, (kept a b σ ν k).card ≤ n := by
  have h : (↑(univ : Finset (Fin (width b σ))) : Set _).PairwiseDisjoint (kept a b σ ν) :=
    by simpa using kept_disjoint a b σ ν
  rw [← card_biUnion h]
  exact (card_le_univ _).trans (Fintype.card_fin _).le

lemma discarded_count (a : Fin n → ℝ) (b σ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ((discarded a b σ ν).card:ℝ) ≤ width b σ * (ν * n) := by
  unfold discarded
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have h (k : Fin (width b σ)) : ((raw a b σ k \ kept a b σ ν k).card:ℝ) ≤ ν * n := by
    unfold kept
    split
    · simpa using (mul_nonneg hν.le (Nat.cast_nonneg (α := ℝ) n))
    · rename_i h
      simpa using (le_of_not_ge h)
  simpa using sum_le_sum (s := univ) fun k _ => h k

lemma cover_all (a : Fin n → ℝ) {b σ : ℝ} (hb : 0 < b) (hs : 0 < σ) (ν : ℝ)
    (i : Fin n) : i ∈ low a b ∨ i ∈ high a b ∨ i ∈ discarded a b σ ν ∨
      ∃ k, i ∈ kept a b σ ν k := by
  by_cases hlo : a i < b / √(n:ℝ)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hlo⟩)
  right
  by_cases hhi : 1 < b * √(n:ℝ) * a i
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hhi⟩)
  right
  have hbnd : a i * √(n:ℝ) ≤ 1 / b := by
    rw [le_div_iff₀ hb]
    linarith only [le_of_not_gt hhi]
  let k : Fin (width b σ) :=
    ⟨⌊a i * √(n:ℝ) / σ⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right hbnd hs.le))⟩
  have hraw : i ∈ raw a b σ k :=
    mem_filter.mpr ⟨mem_univ _,le_of_not_gt hlo,le_of_not_gt hhi,rfl⟩
  by_cases hi : i ∈ kept a b σ ν k
  · exact Or.inr ⟨k,hi⟩
  · exact Or.inl (mem_biUnion.mpr ⟨k,mem_univ _,mem_sdiff.mpr ⟨hraw,hi⟩⟩)

lemma kept_positive {a : Fin n → ℝ} {b σ ν : ℝ} (hb : 0 < b) {k : Fin (width b σ)} {i : Fin n}
    (hi : i ∈ kept a b σ ν k) : 0 < a i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  exact lt_of_lt_of_le (by positivity) (mem_kept hi).1

lemma kept_lower {a : Fin n → ℝ} {b σ ν : ℝ} (hb : 0 < b) (hν : 0 < ν)
    {k : Fin (width b σ)} {i : Fin n} (hi : i ∈ kept a b σ ν k) :
    ν * b^2 ≤ ((kept a b σ ν k).card:ℝ) * a i ^ 2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hk : ν*n ≤ ((kept a b σ ν k).card:ℝ) := by
    unfold kept at hi ⊢
    split <;> simp_all
  have hl := (div_le_iff₀ (by positivity : 0 < √(n:ℝ))).mp (mem_kept hi).1
  have h := pow_le_pow_left₀ hb.le hl 2
  rw [mul_pow, sq_sqrt (by positivity)] at h
  calc
    _ ≤ ν * (a i ^ 2 * n) := mul_le_mul_of_nonneg_left h hν.le
    _ = ν*n * a i ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg _)

lemma kept_close {a : Fin n → ℝ} {b σ ν : ℝ} (hb : 0 < b) (hs : 0 < σ)
    {k : Fin (width b σ)} {i j : Fin n} (hi : i ∈ kept a b σ ν k) (hj : j ∈ kept a b σ ν k) :
    |a i - a j| ≤ σ / √(n:ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have aux (l : Fin n) (hl : l ∈ kept a b σ ν k) :
      (k.val:ℝ) * σ ≤ a l * √(n:ℝ) ∧ a l * √(n:ℝ) < ((k.val:ℝ) + 1) * σ := by
    have ha := kept_positive hb hl
    rw [← (mem_kept hl).2.2, ← le_div_iff₀ hs, ← div_lt_iff₀ hs]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨hi1,hi2⟩ := aux i hi
  obtain ⟨hj1,hj2⟩ := aux j hj
  rw [abs_le]
  constructor
  · rw [← neg_le_neg_iff, neg_neg, le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

end
end Sharp.Multiplicity
