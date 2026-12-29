import Sharp.Lower.Recursion
import Sharp.Lower.GaussPoly
import Mathlib.Data.Nat.Choose.Sum

/-! Moments of linear forms on the cube: bounded by the Gaussian moments and
converging to them. Compare the binomial recursions in the dimension. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

/-- Moments of a sign and of a standard normal. -/
def smom (j : ℕ) : ℝ := (1 + (-1) ^ j) / 2
def gmom (j : ℕ) : ℝ := ∫ t, t ^ j ∂gaussianReal 0 1

def cm {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ := 𝔼 x, clin a x ^ k
def gm {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ := ∫ y, lin a y ^ k ∂gauss (Fin n)

theorem cm_rec {n : ℕ} (a : Fin (n + 1) → ℝ) (k : ℕ) :
    cm a k = ∑ j ∈ range (k + 1), k.choose j * (a 0 ^ j * smom j) * cm (Fin.tail a) (k - j) := by
  unfold cm
  rw [expect_cons]
  have h : ∀ x : Cube n, (clin a (Fin.cons true x) ^ k + clin a (Fin.cons false x) ^ k) / 2 =
      ∑ j ∈ range (k + 1), k.choose j * (a 0 ^ j * smom j) * clin (Fin.tail a) x ^ (k - j) := by
    intro x
    rw [clin_cons, clin_cons, add_pow, add_pow, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [if_true, Bool.false_eq_true, if_false, smom, mul_pow, one_pow]
    ring
  simp_rw [h]
  rw [expect_sum_comm]
  exact sum_congr rfl fun j _ => (mul_expect _ _ _).symm

theorem lin_pow_integrable {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    Integrable (fun y => lin a y ^ k) (gauss (Fin n)) := by
  have := integrable_poly ((∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) ^ k)
  simpa [lin] using this

theorem gm_rec {n : ℕ} (a : Fin (n + 1) → ℝ) (k : ℕ) :
    gm a k = ∑ j ∈ range (k + 1), k.choose j * (a 0 ^ j * gmom j) * gm (Fin.tail a) (k - j) := by
  unfold gm
  rw [integral_lin_cons a (fun u => u ^ k) (by fun_prop)]
  simp_rw [add_pow]
  have e : ∀ (z : ℝ × (Fin n → ℝ)) (j : ℕ),
      (a 0 * z.1) ^ j * lin (Fin.tail a) z.2 ^ (k - j) * (k.choose j) =
      (k.choose j * a 0 ^ j) * (z.1 ^ j * lin (Fin.tail a) z.2 ^ (k - j)) := by
    intro z j; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ =>
    ((integrable_pow_gauss j).mul_prod (lin_pow_integrable (Fin.tail a) (k - j))).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ j)
    (fun y => lin (Fin.tail a) y ^ (k - j))]
  unfold gmom; ring

theorem gmom_even (l : ℕ) : gmom (2 * l) = evenMoment l := (gauss_moments l).1
theorem gmom_odd (l : ℕ) : gmom (2 * l + 1) = 0 := (gauss_moments l).2
theorem smom_even (l : ℕ) : smom (2 * l) = 1 := by simp [smom, pow_mul]
theorem smom_odd (l : ℕ) : smom (2 * l + 1) = 0 := by simp [smom, pow_succ, pow_mul]

theorem one_le_evenMoment (l : ℕ) : 1 ≤ evenMoment l := by
  induction l with
  | zero => simp [evenMoment]
  | succ l ih => rw [evenMoment_succ]; nlinarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]

theorem term_le (c : ℝ) (j : ℕ) : 0 ≤ c ^ j * smom j ∧ c ^ j * smom j ≤ c ^ j * gmom j := by
  obtain ⟨l, rfl | rfl⟩ := j.even_or_odd'
  · have : 0 ≤ c ^ (2 * l) := by rw [pow_mul]; positivity
    rw [smom_even, gmom_even]
    exact ⟨by linarith, mul_le_mul_of_nonneg_left (one_le_evenMoment l) this⟩
  · rw [smom_odd, gmom_odd]; simp

theorem cm_le_gm : ∀ (n : ℕ) (a : Fin n → ℝ) (k : ℕ), 0 ≤ cm a k ∧ cm a k ≤ gm a k := by
  intro n
  induction n with
  | zero => intro a k; rcases k with _ | k <;> simp [cm, gm, clin, lin]
  | succ n ih =>
    intro a k
    have hc : ∀ j, (0:ℝ) ≤ k.choose j := fun j => Nat.cast_nonneg _
    rw [cm_rec, gm_rec]
    constructor
    · exact sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hc j) (term_le _ j).1) (ih _ _).1
    · refine sum_le_sum fun j _ => ?_
      have h := term_le (a 0) j
      have h' := ih (Fin.tail a) (k - j)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h.2 (hc j)) h'.2 h'.1
        (mul_nonneg (hc j) (h.1.trans h.2))

theorem gm_eq {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : gm a k = √(∑ i, a i ^ 2) ^ k * gmom k := by
  unfold gm gmom
  have hs : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [integral_lin a (fun t => t ^ k) (by fun_prop), ← integral_const_mul]
  have := gaussianReal_map_const_mul (μ := 0) (v := 1) √(∑ i, a i ^ 2)
  rw [mul_zero, mul_one] at this
  have hv : NNReal.mk (√(∑ i, a i ^ 2) ^ 2) (sq_nonneg _) = Real.toNNReal (∑ i, a i ^ 2) := by
    ext; rw [Real.coe_toNNReal _ hs]; exact Real.sq_sqrt hs
  rw [hv] at this
  rw [← this, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]

theorem gm_even_le {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (l : ℕ) :
    gm a (2 * l) ≤ evenMoment l := by
  rw [gm_eq, gmom_even]
  have : √(∑ i, a i ^ 2) ^ (2 * l) ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) (by simpa using ha)
  nlinarith [one_le_evenMoment l]

theorem cube_moments : CubeMoments := by
  intro l n a ha
  refine ⟨(cm_le_gm n a (2 * l)).2.trans (gm_even_le a ha l), ?_⟩
  have h := cm_le_gm n a (2 * l + 1)
  rw [gm_eq, gmom_odd, mul_zero] at h
  exact le_antisymm h.2 h.1

/-- A bound for all Gaussian moments of forms in the unit ball. -/
theorem gm_bound (k : ℕ) : ∃ B ≥ 0, ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 → gm a k ≤ B := by
  obtain ⟨l, rfl | rfl⟩ := k.even_or_odd'
  · exact ⟨evenMoment l, by linarith [one_le_evenMoment l], fun n a ha => gm_even_le a ha l⟩
  · exact ⟨0, le_rfl, fun n a _ => by rw [gm_eq, gmom_odd, mul_zero]⟩

theorem gmom_nonneg (j : ℕ) : 0 ≤ gmom j := by
  obtain ⟨l, rfl | rfl⟩ := j.even_or_odd'
  · rw [gmom_even]; linarith [one_le_evenMoment l]
  · rw [gmom_odd]

/-- One nonzero power of the split coordinate gains the square of the largest
coefficient. -/
theorem tail_term (k : ℕ) (ih : ∀ m < k, ∃ K ≥ 0, ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ)
      (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) → gm a m - cm a m ≤ K * τ ^ 2)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∃ K ≥ 0, ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 →
      (∀ i, |a i| ≤ τ) → ∀ c : ℝ, |c| ≤ τ →
        c ^ j * gmom j * gm a (k - j) - c ^ j * smom j * cm a (k - j) ≤ K * (c ^ 2 * τ ^ 2) := by
  obtain ⟨l, rfl | rfl⟩ := j.even_or_odd'
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rcases m with _ | m
    · obtain ⟨K, hK, h⟩ := ih (k - 2) (by omega)
      refine ⟨K, hK, fun τ h0 h1 n a ha hτ c hc => ?_⟩
      have := h τ h0 h1 n a ha hτ
      rw [gmom_even, smom_even]
      norm_num [evenMoment]
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg c)]
    · obtain ⟨B, hB, h⟩ := gm_bound (k - 2 * (m + 1 + 1))
      have hg := gmom_nonneg (2 * (m + 1 + 1))
      refine ⟨gmom (2 * (m + 1 + 1)) * B, by positivity, fun τ h0 h1 n a ha hτ c hc => ?_⟩
      have h2 := h n a ha
      have h3 := mul_nonneg (term_le c (2 * (m + 1 + 1))).1 (cm_le_gm n a (k - 2 * (m + 1 + 1))).1
      have hc2 : c ^ 2 ≤ τ ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc 2
      have hc4 : c ^ (2 * (m + 1 + 1)) ≤ c ^ 2 * τ ^ 2 := by
        rw [show 2 * (m + 1 + 1) = 2 + 2 + 2 * m by ring, pow_add, pow_add, pow_mul]
        have h5 : (c ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg c) (hc2.trans (pow_le_one₀ h0 h1))
        have h6 : c ^ 2 * c ^ 2 ≤ c ^ 2 * τ ^ 2 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg c)
        calc c ^ 2 * c ^ 2 * (c ^ 2) ^ m ≤ c ^ 2 * c ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ _ := by linarith
      have hG : 0 ≤ gm a (k - 2 * (m + 1 + 1)) :=
        (cm_le_gm n a _).1.trans (cm_le_gm n a _).2
      calc _ ≤ c ^ (2 * (m + 1 + 1)) * gmom (2 * (m + 1 + 1)) * gm a (k - 2 * (m + 1 + 1)) := by
            linarith
        _ ≤ (c ^ 2 * τ ^ 2) * gmom (2 * (m + 1 + 1)) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc4 hg) h2 hG (by positivity)
        _ = _ := by ring
  · exact ⟨0, le_rfl, fun τ _ _ n a _ _ c _ => by rw [gmom_odd, smom_odd]; simp⟩

theorem moment_gap (k : ℕ) : ∃ K ≥ 0, ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ)
      (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) → gm a k - cm a k ≤ K * τ ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hex : ∀ j : ℕ, ∃ K ≥ 0, 1 ≤ j → j ≤ k → ∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ)
        (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) → ∀ c : ℝ, |c| ≤ τ →
        c ^ j * gmom j * gm a (k - j) - c ^ j * smom j * cm a (k - j) ≤ K * (c ^ 2 * τ ^ 2) := by
      intro j
      by_cases h : 1 ≤ j ∧ j ≤ k
      · obtain ⟨K, hK, h'⟩ := tail_term k ih j h.1 h.2
        exact ⟨K, hK, fun _ _ => h'⟩
      · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose C hC hbd using hex
    set K := ∑ j ∈ range k, (k.choose (j + 1) : ℝ) * C (j + 1) with hKd
    have hK : 0 ≤ K := sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hC _)
    refine ⟨K, hK, fun τ h0 h1 => ?_⟩
    have main : ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 ≤ 1 → (∀ i, |a i| ≤ τ) →
        gm a k - cm a k ≤ K * τ ^ 2 * ∑ i, a i ^ 2 := by
      intro n
      induction n with
      | zero => intro a _ _; rcases k with _ | k <;> simp [cm, gm, clin, lin]
      | succ n ihn =>
        intro a ha hτ
        have hs := sum_cons a fun t => t ^ 2
        have ht : ∑ i, Fin.tail a i ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a 0)]
        have hτ' : ∀ i, |Fin.tail a i| ≤ τ := fun i => hτ i.succ
        have hn := ihn (Fin.tail a) ht hτ'
        rw [gm_rec, cm_rec, ← sum_sub_distrib, sum_range_succ', hs]
        have h2 : ∑ j ∈ range k,
            (k.choose (j + 1) * (a 0 ^ (j + 1) * gmom (j + 1)) * gm (Fin.tail a) (k - (j + 1)) -
              k.choose (j + 1) * (a 0 ^ (j + 1) * smom (j + 1)) * cm (Fin.tail a) (k - (j + 1))) ≤
            K * (a 0 ^ 2 * τ ^ 2) := by
          rw [hKd, sum_mul]
          refine sum_le_sum fun j hj => ?_
          have := hbd (j + 1) (by omega) (by have := mem_range.1 hj; omega) τ h0 h1 n
            (Fin.tail a) ht hτ' (a 0) (hτ 0)
          have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (k.choose (j + 1)))
          linarith
        have h3 : gmom 0 = 1 := by simp [gmom]
        have h4 : smom 0 = 1 := by simp [smom]
        rw [h3, h4]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
        linarith
    intro n a ha hτ
    refine (main n a ha hτ).trans ?_
    have : 0 ≤ K * τ ^ 2 := by positivity
    nlinarith

theorem moment_limit : MomentLimit := by
  intro l ε hε
  obtain ⟨K, hK, h⟩ := moment_gap (2 * l)
  refine ⟨min 1 (ε / (K + 1)), by positivity, fun n a ha hτ => ?_⟩
  set τ := min 1 (ε / (K + 1))
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have h1 := h τ hτ0 hτ1 n a ha.le hτ
  have h2 := (cm_le_gm n a (2 * l)).2
  have h3 : gm a (2 * l) = evenMoment l := by rw [gm_eq, gmom_even, ha]; simp
  rw [h3] at h1 h2
  have h4 : K * τ ^ 2 ≤ ε := by
    have : τ * (K + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  change |cm a (2 * l) - _| ≤ ε
  rw [abs_le]; constructor <;> linarith

#print axioms cube_moments
#print axioms moment_limit
end
end Sharp
