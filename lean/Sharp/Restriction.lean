import Sharp.Degree
import Sharp.Projection

/-! Reindexing a free set as a smaller standard cube. -/
namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

def pack (T : Finset (Fin n)) (x : Cube n) : Cube T.card :=
  fun j => x (T.equivFin.symm j).val

def fill (T : Finset (Fin n)) (z : Cube n) (y : Cube T.card) : Cube n :=
  fun i => if hi : i ∈ T then y (T.equivFin ⟨i, hi⟩) else z i

def restrict (T : Finset (Fin n)) (z : Cube n) (q : Cube n → ℝ) : Cube T.card → ℝ :=
  fun y => q (fill T z y)

@[simp] theorem pack_fill (T : Finset (Fin n)) (z : Cube n) (y : Cube T.card) :
    pack T (fill T z y) = y := by
  funext j
  simp [pack, fill]

@[simp] theorem fill_pack (T : Finset (Fin n)) (z x : Cube n) :
    fill T z (pack T x) = splice T z x := by
  funext i
  by_cases hi : i ∈ T <;> simp [splice, fill, pack, hi]

def packShuffle (T : Finset (Fin n)) : Equiv.Perm (Cube n × Cube T.card) :=
  Involutive.toPerm (fun p => (fill T p.1 p.2, pack T p.1)) (by
    rintro ⟨z, y⟩
    apply Prod.ext
    · change fill T (fill T z y) (pack T z) = z
      rw [fill_pack]
      funext i
      by_cases hi : i ∈ T <;> simp [splice, fill, hi]
    · exact pack_fill T z y)

theorem expect_pack (T : Finset (Fin n)) (f : Cube T.card → ℝ) :
    (𝔼 x, f (pack T x)) = 𝔼 y, f y := by
  have h := Fintype.expect_equiv (packShuffle T)
    (fun p => f (pack T p.1)) (fun p => f p.2) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

theorem pack_flip (T : Finset (Fin n)) (i : T) (x : Cube n) :
    pack T (flip i.val x) = flip (T.equivFin i) (pack T x) := by
  funext j
  by_cases hj : j = T.equivFin i
  · subst j
    simp [pack, flip]
  · have hn : (T.equivFin.symm j).val ≠ i.val := by
      intro h
      exact hj (T.equivFin.symm_apply_eq.mp (Subtype.ext h))
    simp [pack, flip, hn, hj]

theorem mean_restrict (T : Finset (Fin n)) (z : Cube n) (q : Cube n → ℝ) :
    mean (restrict T z q) = mean (slice T z q) := by
  unfold mean
  rw [← expect_pack T (restrict T z q)]
  simp [restrict, slice]

theorem variance_restrict (T : Finset (Fin n)) (z : Cube n) (q : Cube n → ℝ) :
    variance (restrict T z q) = variance (slice T z q) := by
  unfold variance
  rw [mean_restrict, ← expect_pack T (fun y => (restrict T z q y - mean (slice T z q)) ^ 2)]
  simp [restrict, slice]

theorem as_restrict (T : Finset (Fin n)) (z : Cube n) (f : Cube n → ℝ) :
    AS (restrict T z f) = cost T (slice T z f) := by
  unfold AS cost
  rw [← sum_coe_sort T]
  symm
  refine Fintype.sum_equiv T.equivFin _ _ fun i => ?_
  unfold influence
  rw [← expect_pack T (fun y => changes (restrict T z f y)
    (restrict T z f (flip (T.equivFin i) y)))]
  simp only [← pack_flip, restrict, fill_pack, slice]

theorem HasDegree.restrict {q : Cube n → ℝ} (hq : HasDegree d q) (T : Finset (Fin n))
    (z : Cube n) : HasDegree d (Sharp.restrict T z q) := by
  apply hq.substitute (fill T z)
    (fun i => if hi : i ∈ T then MvPolynomial.X (T.equivFin ⟨i, hi⟩)
      else MvPolynomial.C (coord z i))
  · intro i
    split <;> simp
  · intro x i
    by_cases hi : i ∈ T <;> simp [coord, fill, hi]

end
end Sharp
