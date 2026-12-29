import Sharp.Degree
import Mathlib.Tactic.Positivity

/-! §1.2 on signs. Induct on the set of potentially active coordinates,
keeping the ambient cube fixed. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

namespace Fourth

def band (S : Finset (Fin n)) (d : ℕ) (q : Cube n → ℝ) :=
  ∀ J, coeff q J ≠ 0 → J ⊆ S ∧ J.card ≤ d

def evenPart (q : Cube n → ℝ) (i : Fin n) (x : Cube n) := (q x + q (flip i x))/2
def oddPart (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :=
  coord x i * ((q x - q (flip i x))/2)

@[simp] lemma even_flip (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    evenPart q i (flip i x) = evenPart q i x := by simp [evenPart, add_comm]

@[simp] lemma odd_flip (q : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    oddPart q i (flip i x) = oddPart q i x := by simp [oddPart]; ring

lemma even_coeff (q : Cube n → ℝ) {i : Fin n} {J : Finset (Fin n)} (hi : i ∉ J) :
    coeff (evenPart q i) J = coeff q J := by
  unfold coeff
  conv_rhs => rw [← edge_average i (fun x => q x * walsh J x)]
  refine expect_congr rfl fun x _ => ?_
  have hw : walsh J (flip i x) = walsh J x :=
    prod_congr rfl fun j hj => coord_flip_ne x (fun h => hi (h ▸ hj))
  rw [hw]
  unfold evenPart
  ring

lemma odd_coeff (q : Cube n → ℝ) {i : Fin n} {J : Finset (Fin n)} (hi : i ∉ J) :
    coeff (oddPart q i) J = coeff q (insert i J) := by
  unfold coeff
  conv_rhs => rw [← edge_average i (fun x => q x * walsh (insert i J) x)]
  refine expect_congr rfl fun x _ => ?_
  rw [walsh_flip _ (mem_insert_self i J)]
  have hw : walsh (insert i J) x = coord x i * walsh J x := prod_insert hi
  rw [hw]
  unfold oddPart
  ring

lemma split_band {q : Cube n → ℝ} {i : Fin n} {S : Finset (Fin n)} {d : ℕ}
    (h : band (insert i S) (d+1) q) :
    band S (d+1) (evenPart q i) ∧ band S d (oddPart q i) := by
  constructor
  · intro J hJ
    have hi : i ∉ J := fun hi => hJ (coeff_eq_zero _ (even_flip q i) hi)
    rw [even_coeff q hi] at hJ
    obtain ⟨hs,hd⟩ := h J hJ
    exact ⟨fun j hj => (mem_insert.mp (hs hj)).resolve_left (fun he => hi (he ▸ hj)), hd⟩
  · intro J hJ
    have hi : i ∉ J := fun hi => hJ (coeff_eq_zero _ (odd_flip q i) hi)
    rw [odd_coeff q hi] at hJ
    obtain ⟨hs,hd⟩ := h _ hJ
    rw [card_insert_of_notMem hi] at hd
    exact ⟨fun j hj => (mem_insert.mp (hs (mem_insert_of_mem hj))).resolve_left
      (fun he => hi (he ▸ hj)), Nat.le_of_succ_le_succ hd⟩

lemma second_split (q : Cube n → ℝ) (i : Fin n) :
    (𝔼 x, q x ^ 2) = (𝔼 x, evenPart q i x ^ 2) + 𝔼 x, oddPart q i x ^ 2 := by
  rw [← edge_average i (fun x => q x ^ 2), ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [evenPart, oddPart, mul_pow, coord_sq]
  ring

lemma fourth_split (q : Cube n → ℝ) (i : Fin n) :
    (𝔼 x, q x ^ 4) = (𝔼 x, evenPart q i x ^ 4) +
      6 * (𝔼 x, evenPart q i x ^ 2 * oddPart q i x ^ 2) + 𝔼 x, oddPart q i x ^ 4 := by
  rw [← edge_average i (fun x => q x ^ 4), mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  have hc : coord x i ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, coord_sq, one_pow]
  simp only [evenPart, oddPart, mul_pow, coord_sq, hc]
  ring

def bound (d : ℕ) (q : Cube n → ℝ) :=
  (𝔼 x, q x ^ 4) ≤ ((3:ℝ)^d * 𝔼 x, q x ^ 2)^2

lemma constant_bound {q : Cube n → ℝ} (d : ℕ)
    (h : ∀ J, coeff q J ≠ 0 → J = ∅) : bound d q := by
  have he (x : Cube n) : q x = mean q := by
    rw [← expansion q x, sum_eq_single (∅ : Finset (Fin n))]
    · simp [walsh]
    · intro J _ hj
      rw [show coeff q J = 0 from Classical.byContradiction (fun hn => hj (h J hn)), zero_mul]
    · simp
  simp only [bound, he, Fintype.expect_const, mul_pow, ← pow_mul]
  have ht : (1:ℝ) ≤ 3 ^ (d*2) := one_le_pow₀ (by norm_num)
  exact le_mul_of_one_le_left (by positivity) ht

lemma combine {q : Cube n → ℝ} {i : Fin n} {d : ℕ}
    (he : bound (d+1) (evenPart q i)) (ho : bound d (oddPart q i)) : bound (d+1) q := by
  let A := evenPart q i
  let B := oddPart q i
  have hp (r : Cube n → ℝ) : 0 ≤ 𝔼 x, r x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have h₄ (r : Cube n → ℝ) : 0 ≤ 𝔼 x, r x ^ 4 := expect_nonneg fun _ _ => by positivity
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun x => A x ^ 2) (fun x => B x ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by rfl] at hc
  have hm : (𝔼 x, A x ^ 2 * B x ^ 2) ≤
      (3^(d+1) * 𝔼 x, A x ^ 2) * (3^d * 𝔼 x, B x ^ 2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by positivity) (hp A))
      (mul_nonneg (by positivity) (hp B)))
    rw [mul_pow]
    exact hc.trans (mul_le_mul he ho (h₄ B) (sq_nonneg _))
  unfold bound at he ho ⊢
  rw [fourth_split q i, second_split q i]
  unfold A B at hm
  rw [pow_succ (3:ℝ) d] at he hm ⊢
  nlinarith only [he, ho, hm, sq_nonneg ((3:ℝ)^d * 𝔼 x, oddPart q i x ^ 2)]

theorem of_band (S : Finset (Fin n)) (d : ℕ) (q : Cube n → ℝ) (h : band S d q) :
    bound d q := by
  induction S using Finset.induction_on generalizing d q with
  | empty =>
    exact constant_bound d fun J hJ => subset_empty.mp (h J hJ).1
  | @insert i S _ ih =>
    cases d with
    | zero => exact constant_bound 0 fun J hJ => card_eq_zero.mp (Nat.eq_zero_of_le_zero (h J hJ).2)
    | succ d =>
      obtain ⟨he,ho⟩ := split_band h
      exact combine (ih _ _ he) (ih _ _ ho)

end Fourth

theorem sign_fourth (n D : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ D) :
    (𝔼 x, MvPolynomial.eval (coord x) p ^ 4) ≤
      9 ^ D * (𝔼 x, MvPolynomial.eval (coord x) p ^ 2) ^ 2 := by
  let q (x : Cube n) := MvPolynomial.eval (coord x) p
  have hq : HasDegree D q := ⟨p, hp, fun _ => rfl⟩
  have hb : Fourth.band univ D q := fun J h => ⟨subset_univ _, le_of_not_gt fun hj =>
    h (hq.coeff_zero hj)⟩
  have h := Fourth.of_band _ _ _ hb
  unfold Fourth.bound at h
  rw [mul_pow, ← pow_mul, Nat.mul_comm D 2, pow_mul, show (3:ℝ)^2 = 9 by norm_num] at h
  exact h

end
end Sharp
