import Sharp.Lower.SliceStatements
import Sharp.Arc.Rotation
import Sharp.Lower.GaussFourth
import Sharp.Lower.GaussPoly

/-! The second moment step of §4.3, for one polynomial. -/
namespace Sharp
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pderiv_degree (i : ι) (q : MvPolynomial ι ℝ) :
    (MvPolynomial.pderiv i q).totalDegree ≤ q.totalDegree := by
  refine Finset.sup_le fun b hb => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hb
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hb))
  refine le_trans ?_ h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

theorem int_pow (f : MvPolynomial ι ℝ) (n : ℕ) :
    Integrable (fun w => MvPolynomial.eval w f ^ n) (gauss ι) := by
  have h := integrable_poly (f ^ n)
  simp only [map_pow] at h
  exact h

theorem int_sq_mul (f g : MvPolynomial ι ℝ) :
    Integrable (fun w => MvPolynomial.eval w f ^ 2 * MvPolynomial.eval w g ^ 2) (gauss ι) := by
  have h := integrable_poly (f ^ 2 * g ^ 2)
  simp only [map_mul, map_pow] at h
  exact h

/-- The squared gradient length as a polynomial. -/
def sqN (q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ := ∑ i, MvPolynomial.pderiv i q ^ 2

theorem norm_grad_sq (q : MvPolynomial ι ℝ) (w : ι → ℝ) :
    ‖grad q w‖ ^ 2 = MvPolynomial.eval w (sqN q) := by
  rw [EuclideanSpace.norm_sq_eq]; simp [grad, sqN, map_sum]

theorem inner_grad (q : MvPolynomial ι ℝ) (w w' : ι → ℝ) : ⟪grad q w, grad q w'⟫_ℝ =
    ∑ i, MvPolynomial.eval w (MvPolynomial.pderiv i q) *
      MvPolynomial.eval w' (MvPolynomial.pderiv i q) := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [grad, mul_comm]

theorem continuous_grad (q : MvPolynomial ι ℝ) : Continuous (grad q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_mvEval _)

theorem measurableSet_bad (δ : ℝ) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f g : X → EuclideanSpace ℝ ι} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {x | Mesh.badPair δ (f x) (g x)} := by
  have h1 : MeasurableSet {x | f x ≠ 0} := (isOpen_ne_fun hf continuous_const).measurableSet
  have h2 : MeasurableSet {x | g x ≠ 0} := (isOpen_ne_fun hg continuous_const).measurableSet
  have h3 : MeasurableSet {x | (δ / 2) * (‖f x‖ ^ 2 * ‖g x‖ ^ 2) ≤
      ‖f x‖ ^ 2 * ‖g x‖ ^ 2 - ⟪f x, g x⟫_ℝ ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact h1.inter (h2.inter h3)

theorem integral_sqN (q : MvPolynomial ι ℝ) :
    ∫ w, MvPolynomial.eval w (sqN q) ∂gauss ι = (gram q).trace := by
  simp only [sqN, map_sum, map_pow]
  have hi : ∀ i, Integrable (fun w => MvPolynomial.eval w (MvPolynomial.pderiv i q) ^ 2)
      (gauss ι) := fun i => int_pow _ 2
  rw [integral_finsetSum _ fun i _ => hi i]
  exact sum_congr rfl fun i _ => by simp [gram, ip, pow_two]

/-- `E ‖∇q‖⁴ ≤ 9^D (tr Γ)²`. -/
theorem integral_sqN_sq (D : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ D) :
    ∫ w, MvPolynomial.eval w (sqN q) ^ 2 ∂gauss ι ≤ 9 ^ D * (gram q).trace ^ 2 := by
  set f : ι → MvPolynomial ι ℝ := fun i => MvPolynomial.pderiv i q
  have hf : ∀ i, (f i).totalDegree ≤ D := fun i =>
    (pderiv_degree i q).trans hq
  have h4 : ∀ i, ∫ w, MvPolynomial.eval w (f i) ^ 4 ∂gauss ι ≤ 9 ^ D * gsq (f i) ^ 2 :=
    fun i => gauss_fourth_moment D (f i) (hf i)
  have g0 : ∀ i, 0 ≤ gsq (f i) := fun i => integral_nonneg fun _ => sq_nonneg _
  have hp : ∀ i j, Integrable (fun w => MvPolynomial.eval w (f i) ^ 2 *
      MvPolynomial.eval w (f j) ^ 2) (gauss ι) := fun i j => int_sq_mul _ _
  have hij : ∀ i j, ∫ w, MvPolynomial.eval w (f i) ^ 2 * MvPolynomial.eval w (f j) ^ 2 ∂gauss ι ≤
      9 ^ D * (gsq (f i) * gsq (f j)) := by
    intro i j
    have hi4 : ∀ i, Integrable (fun w => MvPolynomial.eval w (f i) ^ 4) (gauss ι) := fun i => int_pow _ 4
    -- weighted arithmetic-geometric mean, with weights made positive
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨u, hu, hue⟩ : ∃ u : ℝ, 0 < u ∧ 9 ^ D * ((gsq (f i) + u) * (gsq (f j) + u)) ≤
        9 ^ D * (gsq (f i) * gsq (f j)) + e := by
      have hc : Continuous fun u : ℝ => (9:ℝ) ^ D * ((gsq (f i) + u) * (gsq (f j) + u)) := by
        fun_prop
      have hn := (hc.tendsto 0).eventually_le_const
        (show _ < 9 ^ D * (gsq (f i) * gsq (f j)) + e by simp [he])
      obtain ⟨u, hu, h⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
      exact ⟨u, h, hu⟩
    refine le_trans ?_ hue
    set x := gsq (f i) + u
    set y := gsq (f j) + u
    have hx : 0 < x := by have := g0 i; positivity
    have hy : 0 < y := by have := g0 j; positivity
    have hpt : ∀ w, MvPolynomial.eval w (f i) ^ 2 * MvPolynomial.eval w (f j) ^ 2 ≤
        y / (2 * x) * MvPolynomial.eval w (f i) ^ 4 + x / (2 * y) * MvPolynomial.eval w (f j) ^ 4 := by
      intro w
      set s := MvPolynomial.eval w (f i) ^ 2
      set t := MvPolynomial.eval w (f j) ^ 2
      have e1 : MvPolynomial.eval w (f i) ^ 4 = s ^ 2 := by simp only [s]; ring
      have e2 : MvPolynomial.eval w (f j) ^ 4 = t ^ 2 := by simp only [t]; ring
      rw [e1, e2, ← sub_nonneg]
      have : y / (2 * x) * s ^ 2 + x / (2 * y) * t ^ 2 - s * t =
          (y * s - x * t) ^ 2 / (2 * x * y) := by field_simp; ring
      rw [this]; positivity
    refine (integral_mono (hp i j) (((hi4 i).const_mul _).add ((hi4 j).const_mul _)) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ((hi4 i).const_mul _) ((hi4 j).const_mul _), integral_const_mul,
      integral_const_mul]
    have hxi : gsq (f i) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (g0 i) (by simp [x, hu.le]) 2
    have hyj : gsq (f j) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (g0 j) (by simp [y, hu.le]) 2
    have a1 := (h4 i).trans (mul_le_mul_of_nonneg_left hxi (by positivity : (0:ℝ) ≤ 9 ^ D))
    have a2 := (h4 j).trans (mul_le_mul_of_nonneg_left hyj (by positivity : (0:ℝ) ≤ 9 ^ D))
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ y / (2 * x))
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ x / (2 * y))
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    field_simp; ring
  have hs : ∀ w, MvPolynomial.eval w (sqN q) ^ 2 =
      ∑ i, ∑ j, MvPolynomial.eval w (f i) ^ 2 * MvPolynomial.eval w (f j) ^ 2 := fun w => by
    rw [← sum_mul_sum, ← pow_two]; simp [sqN, f, map_sum]
  simp_rw [hs]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp i j]
  simp_rw [integral_finsetSum _ fun j _ => hp _ j]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hij i j).trans (le_of_eq ?_)
  have ht : (gram q).trace = ∑ i, gsq (f i) := by
    unfold Matrix.trace gram; simp_rw [gsq_eq]; rfl
  rw [ht, pow_two, sum_mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- `E (∇q(w)·∇q(w'))² = tr Γ²`. -/
theorem integral_inner_sq (q : MvPolynomial ι ℝ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ⟪grad q p.1, grad q p.2⟫_ℝ ^ 2)
      ((gauss ι).prod (gauss ι)) ∧
    ∫ p, ⟪grad q p.1, grad q p.2⟫_ℝ ^ 2 ∂(gauss ι).prod (gauss ι) = (gram q * gram q).trace := by
  set f : ι → MvPolynomial ι ℝ := fun i => MvPolynomial.pderiv i q
  have hs : ∀ p : (ι → ℝ) × (ι → ℝ), ⟪grad q p.1, grad q p.2⟫_ℝ ^ 2 = ∑ i, ∑ j,
      (MvPolynomial.eval p.1 (f i) * MvPolynomial.eval p.1 (f j)) *
        (MvPolynomial.eval p.2 (f i) * MvPolynomial.eval p.2 (f j)) := fun p => by
    rw [inner_grad, pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [hs]
  have hi : ∀ i j, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (MvPolynomial.eval p.1 (f i) * MvPolynomial.eval p.1 (f j)) *
        (MvPolynomial.eval p.2 (f i) * MvPolynomial.eval p.2 (f j)))
      ((gauss ι).prod (gauss ι)) := fun i j =>
    (ip_integrable (f i) (f j)).mul_prod (ip_integrable (f i) (f j))
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun x => MvPolynomial.eval x (f i) * MvPolynomial.eval x (f j))
    (fun x => MvPolynomial.eval x (f i) * MvPolynomial.eval x (f j))]
  show ip (f i) (f j) * ip (f i) (f j) = ip (f i) (f j) * ip (f j) (f i)
  rw [ip_comm (f j)]

/-- A nonplanar polynomial has a definite fraction of bad pairs. -/
theorem bad_fraction (D : ℕ) (q : MvPolynomial ι ℝ) (hq : q.totalDegree ≤ D) (δ : ℝ) (h0 : 0 < δ)
    (hn : ¬ Planar δ q) : δ ^ 2 / (4 * 81 ^ D) ≤
      ((gauss ι).prod (gauss ι)).real {p | Mesh.badPair δ (grad q p.1) (grad q p.2)} := by
  set μ := (gauss ι).prod (gauss ι)
  set B := {p : (ι → ℝ) × (ι → ℝ) | Mesh.badPair δ (grad q p.1) (grad q p.2)}
  have hB : MeasurableSet B := measurableSet_bad δ ((continuous_grad q).comp continuous_fst)
    ((continuous_grad q).comp continuous_snd)
  set T := (gram q).trace
  set U : (ι → ℝ) × (ι → ℝ) → ℝ := fun p =>
    MvPolynomial.eval p.1 (sqN q) * MvPolynomial.eval p.2 (sqN q)
  have hU0 : ∀ p, 0 ≤ U p := fun p => by
    simp only [U, ← norm_grad_sq]; positivity
  have hUi : Integrable U μ := (integrable_poly (sqN q)).mul_prod (integrable_poly (sqN q))
  have hU1 : ∫ p, U p ∂μ = T ^ 2 := by
    rw [integral_prod_mul (fun w => MvPolynomial.eval w (sqN q))
      (fun w => MvPolynomial.eval w (sqN q)), integral_sqN, pow_two]
  have hs2 : Integrable (fun w => MvPolynomial.eval w (sqN q) ^ 2) (gauss ι) := int_pow _ 2
  have hUi2 : Integrable (fun p => U p ^ 2) μ := by
    simp only [U, mul_pow]; exact hs2.mul_prod hs2
  have hU2 : ∫ p, U p ^ 2 ∂μ ≤ 81 ^ D * T ^ 4 := by
    simp only [U, mul_pow]
    rw [integral_prod_mul (fun w => MvPolynomial.eval w (sqN q) ^ 2)
      (fun w => MvPolynomial.eval w (sqN q) ^ 2)]
    have h := integral_sqN_sq D q hq
    have h' : 0 ≤ ∫ w, MvPolynomial.eval w (sqN q) ^ 2 ∂gauss ι :=
      integral_nonneg fun _ => sq_nonneg _
    refine (mul_le_mul h h h' (by positivity)).trans (le_of_eq ?_)
    rw [show (81:ℝ) = 9 * 9 by norm_num, mul_pow]; ring
  obtain ⟨hIi, hI⟩ := integral_inner_sq q
  have hn' : (gram q * gram q).trace < (1 - δ) * T ^ 2 := not_le.1 hn
  -- pointwise split
  have hpt : ∀ p, U p - ⟪grad q p.1, grad q p.2⟫_ℝ ^ 2 ≤ δ / 2 * U p + B.indicator U p := by
    intro p
    have hUe : U p = ‖grad q p.1‖ ^ 2 * ‖grad q p.2‖ ^ 2 := by simp only [U, norm_grad_sq]
    have hin := sq_nonneg ⟪grad q p.1, grad q p.2⟫_ℝ
    have hd := mul_nonneg h0.le (hU0 p)
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]; linarith
    · rw [Set.indicator_of_notMem hp]
      by_cases h1 : grad q p.1 = 0
      · have : U p = 0 := by rw [hUe, h1]; simp
        rw [this]; linarith
      by_cases h2 : grad q p.2 = 0
      · have : U p = 0 := by rw [hUe, h2]; simp
        rw [this]; linarith
      have h3 : ¬ (δ / 2 * (‖grad q p.1‖ ^ 2 * ‖grad q p.2‖ ^ 2) ≤ ‖grad q p.1‖ ^ 2 * ‖grad q p.2‖ ^ 2
          - ⟪grad q p.1, grad q p.2⟫_ℝ ^ 2) := fun h => hp ⟨h1, h2, h⟩
      rw [← hUe] at h3
      linarith [not_le.1 h3]
  have hm := integral_mono (hUi.sub hIi) ((hUi.const_mul (δ / 2)).add (hUi.indicator hB)) hpt
  simp only [Pi.sub_apply, Pi.add_apply] at hm
  rw [integral_sub hUi hIi, integral_add (hUi.const_mul _) (hUi.indicator hB), integral_const_mul,
    hU1, hI] at hm
  set J := ∫ p, B.indicator U p ∂μ
  have hJ : δ / 2 * T ^ 2 < J := by nlinarith
  have hT : 0 < T ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
    rw [← h] at hn' hJ
    have h1 : J ≤ ∫ p, U p ∂μ := integral_mono (hUi.indicator hB) hUi fun p =>
      Set.indicator_le_self' (fun p _ => hU0 p) p
    rw [hU1, ← h] at h1; linarith
  -- Cauchy–Schwarz through a quadratic in a parameter
  set b := μ.real B
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hcs : ∀ r : ℝ, 0 < r → 2 * r * J ≤ b + r ^ 2 * (81 ^ D * T ^ 4) := by
    intro r hr
    have h1 : ∀ p, 2 * r * B.indicator U p ≤ B.indicator (fun _ => (1:ℝ)) p + r ^ 2 * U p ^ 2 := by
      intro p
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; nlinarith [sq_nonneg (r * U p - 1)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, zero_add]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 := integral_mono ((hUi.indicator hB).const_mul (2 * r))
      (((integrable_const (1:ℝ)).indicator hB).add (hUi2.const_mul (r ^ 2))) h1
    simp only [Pi.add_apply] at h2
    rw [integral_const_mul, integral_add ((integrable_const (1:ℝ)).indicator hB)
      (hUi2.const_mul _), integral_const_mul, integral_indicator_const _ hB, smul_eq_mul,
      mul_one] at h2
    exact h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hU2 (sq_nonneg r)) _)
  have h9 : (0:ℝ) < 81 ^ D := by positivity
  have hT0 : T ≠ 0 := fun h => by rw [h] at hT; norm_num at hT
  have hr := hcs (δ / (2 * 81 ^ D * T ^ 2)) (by positivity)
  have e1 : δ ^ 2 / (4 * 81 ^ D) = 2 * (δ / (2 * 81 ^ D * T ^ 2)) * (δ / 2 * T ^ 2) -
      (δ / (2 * 81 ^ D * T ^ 2)) ^ 2 * (81 ^ D * T ^ 4) := by field_simp; ring
  rw [e1]
  have : 2 * (δ / (2 * 81 ^ D * T ^ 2)) * (δ / 2 * T ^ 2) ≤ 2 * (δ / (2 * 81 ^ D * T ^ 2)) * J :=
    mul_le_mul_of_nonneg_left hJ.le (by positivity)
  linarith

end
end Sharp
