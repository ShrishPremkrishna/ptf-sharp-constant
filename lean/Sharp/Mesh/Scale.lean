import Sharp.Mesh.Grid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! §4.6. Uniformity in the polynomial: choose the auxiliary grid before the
minimum excess and the number of scales. The latter choices can depend on
the grid size. -/
namespace Sharp.Mesh
open Real Finset
noncomputable section

def eta (t : ℝ) := 1 - Real.cos (t/2)

lemma eta_eq (t : ℝ) : eta t = 2 * Real.sin (t/4)^2 := by
  unfold eta
  rw [show t/2 = 2 * (t/4) by ring, Real.cos_two_mul_eq_one_sub]
  ring

lemma eta_bounds {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < eta t ∧ eta t ≤ t ∧ t / 8 ≤ Real.sqrt (eta t) ∧
      Real.arccos (1 - eta t) = t/2 := by
  have ht' : t/2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hs : t/8 ≤ Real.sin (t/4) := by
    have hh := Real.mul_le_sin (show 0 ≤ t/4 by linarith)
      (show t/4 ≤ Real.pi/2 by linarith)
    refine le_trans ?_ hh
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [mul_lt_mul_of_pos_left Real.pi_lt_four ht]
  have hpos : 0 < Real.sin (t/4) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eta_eq]; positivity
  · rw [eta_eq]
    nlinarith [Real.sin_sq_le_sq (x := t/4), mul_le_mul_of_nonneg_left ht1 ht.le]
  · apply Real.le_sqrt_of_sq_le
    rw [eta_eq]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t/8) hs 2, sq_nonneg (Real.sin (t/4))]
  · unfold eta
    rw [sub_sub_cancel, Real.arccos_cos (by linarith) ht']

lemma eta_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    eta x ≤ eta y := by
  unfold eta
  exact sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_gt_three]) (by linarith)) _

/-- An endpoint bound alone suffices. No monotonicity between arbitrary
(non-nested) subdivisions is assumed. -/
lemma small_increment (S : ℕ → ℝ) (M : ℕ) (r : ℝ)
    (h : S M - S 0 < M * r) :
    ∃ j, j < M ∧ S (j+1) - S j ≤ r := by
  by_contra! hn
  have hh : ∑ _j ∈ range M, r ≤ ∑ j ∈ range M, (S (j+1) - S j) :=
    sum_le_sum fun j hj => (hn j (mem_range.mp hj)).le
  rw [sum_const, nsmul_eq_mul, card_range, sum_range_sub] at hh
  exact h.not_ge hh

lemma times {B e : ℝ} (hB : 1 ≤ B) (he : 0 < e) :
    (∀ j : ℕ, 0 < e / B^j) ∧ Antitone (fun j : ℕ => e / B^j) := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨fun _ => by positivity, fun i j hij => ?_⟩
  exact div_le_div_of_nonneg_left he.le (by positivity) (pow_le_pow_right₀ hB hij)

/-- The uniform scale selection step. A absorbs the constants in the rare
pair estimate and D l the reciprocal of the excess probability, including
the nonplanarity multiplier in both. G is the nonplanarity probability. -/
theorem uniform_scale (m : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (A K : ℝ) (D : ℕ → ℝ) (hD : ∀ l, 0 < D l) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S G : ℝ → ℝ),
      (∀ t, 0 < t → t ≤ 1 → 0 ≤ S t ∧ S t ≤ K) →
      (∀ (l : ℕ), 2*m+1 ≤ half l → ∀ t, 0 < t → t ≤ 1 →
        G (eta t) ≤ (A / (half l : ℝ) + D l * (S (t / steps m) - S t)) * t) →
      ∃ η, η₀ ≤ η ∧ η ≤ e ∧ G η ≤ e * Real.sqrt η := by
  obtain ⟨j,hj⟩ := exists_nat_gt (A / (e/16))
  let l := m + j
  have hl : 2*m+1 ≤ half l := by unfold half l; omega
  have hl' : (j:ℝ) ≤ half l := by exact_mod_cast (show j ≤ half l by unfold half l; omega)
  have hlp : (0:ℝ) < half l := by unfold half; positivity
  have ha : A / (half l:ℝ) ≤ e/16 := by
    rw [div_le_iff₀ hlp, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < e/16)).mp (hj.trans_le hl') |>.le
  let r := (e/16) / D l
  have hr : 0 < r := div_pos (by positivity) (hD l)
  obtain ⟨M,hM⟩ := exists_nat_gt (K/r)
  let B : ℝ := steps m
  have hB : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ steps m from steps_pos m)
  let t (i : ℕ) := e / B^i
  obtain ⟨ht,htmono⟩ := times hB he
  have ht1 (i) : t i ≤ e := by simpa [t] using htmono (Nat.zero_le i)
  have hle (i) := (ht1 i).trans he1.le
  refine ⟨eta (t (M-1)), (eta_bounds (ht _) (hle _)).1, ?_⟩
  intro S G hS hG
  have hdiff : S (t M) - S (t 0) < (M:ℝ)*r := by
    have hk := (div_lt_iff₀ hr).mp hM
    have h0 := (hS (t 0) (ht _) (hle _)).1
    have h1 := (hS (t M) (ht _) (hle _)).2
    linarith
  obtain ⟨i,hi,hinc⟩ := small_increment (fun i => S (t i)) M r hdiff
  have hs : t (i+1) = t i / steps m := by
    unfold t
    rw [pow_succ, div_mul_eq_div_div]
  rw [hs] at hinc
  have hsmall : D l * (S (t i / steps m) - S (t i)) ≤ e/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ (hD l)).mp hinc
  obtain ⟨_,hupper,hlower,_⟩ := eta_bounds (ht i) (hle i)
  refine ⟨eta (t i), eta_mono (ht _) (htmono (show i ≤ M-1 by omega)) (hle i),
    hupper.trans (ht1 i), (hG l hl _ (ht i) (hle i)).trans ?_⟩
  calc
    _ ≤ (e/8)*t i := mul_le_mul_of_nonneg_right (by linarith) (ht i).le
    _ = e*(t i/8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower he.le

end
end Sharp.Mesh
