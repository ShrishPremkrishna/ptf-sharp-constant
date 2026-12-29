import Sharp.Lower.LowClass
import Sharp.Exchange

/-! Exchanging the two points of many pairs at once. The pairs are the orbits of
an involution `φ`. The sign `y (min i (φ i))` says whether the pair of `i` is exchanged. -/
namespace Sharp
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def swp (φ : Fin n → Fin n) (z y : Cube n) : Cube n :=
  fun i => if y (min i (φ i)) then z (φ i) else z i

theorem swp_swp {φ : Fin n → Fin n} (hφ : Involutive φ) (z y : Cube n) :
    swp φ (swp φ z y) y = z := by
  funext i
  unfold swp
  rw [hφ i, min_comm (φ i) i]
  split_ifs <;> rfl

theorem expect_swp {φ : Fin n → Fin n} (hφ : Involutive φ) (y : Cube n) (g : Cube n → ℝ) :
    𝔼 z, g (swp φ z y) = 𝔼 z, g z :=
  Fintype.expect_equiv (Involutive.toPerm (fun z => swp φ z y) fun z => swp_swp hφ z y) _ _
    fun _ => rfl

theorem swp_flip {φ : Fin n → Fin n} (hφ : Involutive φ) (z y : Cube n) {i : Fin n}
    (hi : i < φ i) : swp φ z (flip i y) = exchange i (φ i) (swp φ z y) := by
  have hne : i ≠ φ i := hi.ne
  funext j
  by_cases h1 : j = φ i
  · subst h1
    simp only [swp, exchange, update_self, hφ i, min_eq_right hi.le, min_eq_left hi.le, flip]
    cases y i <;> simp
  by_cases h2 : j = i
  · subst h2
    simp only [swp, exchange, update_self, update_of_ne h1, hφ j, min_eq_right hi.le,
      min_eq_left hi.le, flip]
    cases y j <;> simp
  have h3 : min j (φ j) ≠ i := by
    rcases min_choice j (φ j) with h | h <;> rw [h]
    · exact h2
    · rintro rfl; exact h1 (hφ j).symm
  simp only [swp, exchange, update_of_ne h1, update_of_ne h2, flip, update_of_ne h3]

/-- The lower points of the moved pairs. -/
def lows (φ : Fin n → Fin n) : Finset (Fin n) := univ.filter fun i => i < φ i

theorem mem_lows {φ : Fin n → Fin n} {i : Fin n} : i ∈ lows φ ↔ i < φ i := by simp [lows]

theorem sum_pairs {φ : Fin n → Fin n} (hφ : Involutive φ) (f : Fin n → ℝ)
    (h0 : ∀ i, φ i = i → f i = 0) : ∑ i, f i = ∑ i ∈ lows φ, (f i + f (φ i)) := by
  rw [sum_add_distrib]
  have h1 : ∑ i ∈ lows φ, f (φ i) = ∑ i ∈ univ.filter (fun i => φ i < i), f i := by
    refine sum_nbij' φ φ ?_ ?_ ?_ ?_ ?_ <;> simp [mem_lows, hφ _]
  rw [h1, lows, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i (φ i) with h | h | h
  · simp [h, h.not_gt]
  · simp [← h, h0 i h.symm]
  · simp [h, h.not_gt]

theorem min_mem_lows {φ : Fin n → Fin n} (hφ : Involutive φ) {i : Fin n} (h : φ i ≠ i) :
    min i (φ i) ∈ lows φ := by
  rw [mem_lows]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [min_eq_right h1.le, hφ i]; exact h1
  · rw [min_eq_left h1.le]; exact h1

/-- Only the signs at the lower points matter. -/
theorem swp_splice {φ : Fin n → Fin n} (hφ : Involutive φ) (z w y : Cube n) :
    swp φ z (splice (lows φ) w y) = swp φ z y := by
  funext i
  by_cases h : φ i = i
  · simp [swp, h]
  · simp [swp, splice, min_mem_lows hφ h]

def avgWeight (φ : Fin n → Fin n) (a : Fin n → ℝ) (i : Fin n) : ℝ := (a i + a (φ i)) / 2

theorem sum_involution {φ : Fin n → Fin n} (hφ : Involutive φ) (f : Fin n → ℝ) :
    ∑ i, f (φ i) = ∑ i, f i :=
  Fintype.sum_equiv (Involutive.toPerm φ hφ) _ _ fun _ => rfl

theorem avgWeight_sq {φ : Fin n → Fin n} (hφ : Involutive φ) (a : Fin n → ℝ) :
    ∑ i, avgWeight φ a i ^ 2 = ∑ i, a i ^ 2 - (∑ i, (a i - a (φ i)) ^ 2) / 4 := by
  have h := sum_involution hφ fun i => a i ^ 2
  have k : ∀ i, avgWeight φ a i ^ 2 =
      a i ^ 2 / 2 + a (φ i) ^ 2 / 2 - (a i - a (φ i)) ^ 2 / 4 := fun i => by
    unfold avgWeight; ring
  simp_rw [k]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, h]
  ring

def pairCoef (φ : Fin n → Fin n) (a : Fin n → ℝ) (z : Cube n) (i : Fin n) : ℝ :=
  (a i - a (φ i)) * ((coord z (φ i) - coord z i) / 2)

theorem coord_swp (φ : Fin n → Fin n) (z y : Cube n) (i : Fin n) :
    coord (swp φ z y) i = (coord z i + coord z (φ i)) / 2 +
      coord y (min i (φ i)) * ((coord z (φ i) - coord z i) / 2) := by
  simp only [coord, swp]
  by_cases h : y (min i (φ i)) = true <;> simp [h] <;> ring

theorem clin_swp {φ : Fin n → Fin n} (hφ : Involutive φ) (a : Fin n → ℝ) (z y : Cube n) :
    clin a (swp φ z y) = clin (avgWeight φ a) z +
      ∑ i ∈ lows φ, pairCoef φ a z i * coord y i := by
  unfold clin lin
  simp_rw [coord_swp, mul_add, sum_add_distrib]
  congr 1
  · have h := sum_involution hφ fun i => a i * coord z (φ i)
    simp only [hφ _] at h
    have k1 : ∀ i, a i * ((coord z i + coord z (φ i)) / 2) =
        a i * coord z i / 2 + a i * coord z (φ i) / 2 := fun i => by ring
    have k2 : ∀ i, avgWeight φ a i * coord z i =
        a i * coord z i / 2 + a (φ i) * coord z i / 2 := fun i => by unfold avgWeight; ring
    simp_rw [k1, k2]
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, h]
  · rw [sum_pairs hφ _ fun i h => by simp [h]]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_lows.1 hi).le
    rw [hφ i, min_eq_left hi', min_eq_right hi', pairCoef]
    ring

theorem HasDegree.swp {d : ℕ} {q : Cube n → ℝ} (hq : HasDegree d q) (φ : Fin n → Fin n)
    (z : Cube n) : HasDegree d fun y => q (Sharp.swp φ z y) := by
  refine hq.substitute (Sharp.swp φ z) (fun i => MvPolynomial.C ((coord z i + coord z (φ i)) / 2) +
    MvPolynomial.X (min i (φ i)) * MvPolynomial.C ((coord z (φ i) - coord z i) / 2)) ?_ ?_
  · intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · intro y i
    simp [coord_swp]

theorem expect_pair_cost {φ : Fin n → Fin n} (hφ : Involutive φ) (q : Cube n → ℝ) :
    𝔼 z, AS (signFn (restrict (lows φ) z fun y => q (swp φ z y))) =
      ∑ i ∈ lows φ, 𝔼 x, exchangeCost q i (φ i) x := by
  have h : ∀ z, AS (signFn (restrict (lows φ) z fun y => q (swp φ z y))) =
      ∑ i ∈ lows φ, 𝔼 y, exchangeCost q i (φ i) (swp φ z y) := by
    intro z
    refine (as_restrict (lows φ) z (signFn fun y => q (swp φ z y))).trans ?_
    unfold cost
    refine sum_congr rfl fun i hi => expect_congr rfl fun y _ => ?_
    simp only [slice, signFn, swp_splice hφ, swp_flip hφ z y (mem_lows.1 hi), exchangeCost]
  simp_rw [h]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_comm]
  simp_rw [expect_swp hφ _ (exchangeCost q i (φ i))]
  simp

end
end Sharp
