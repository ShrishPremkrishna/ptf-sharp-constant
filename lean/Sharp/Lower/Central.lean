import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Central binomial probabilities at a fixed distance from the middle. -/
namespace Sharp
open Filter Topology Real
noncomputable section

theorem wallis_central (k : ℕ) :
    (2 * (k:ℝ) + 1) * Wallis.W k * ((k.centralBinom : ℝ) / 4 ^ k) ^ 2 = 1 := by
  induction k with
  | zero => simp [Wallis.W, Nat.centralBinom]
  | succ k ih =>
    have h : ((k:ℝ) + 1) * ((k+1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h' : ((k+1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom / (k + 1) := by
      field_simp; linarith
    refine Eq.trans ?_ ih
    rw [Wallis.W_succ, h', pow_succ]
    push_cast
    field_simp
    ring

theorem centralBinom_tendsto :
    Tendsto (fun k : ℕ => (k.centralBinom : ℝ) / 4 ^ k * √(2 * k + 1)) atTop (𝓝 √(2 / π)) := by
  have h : (fun k : ℕ => (k.centralBinom : ℝ) / 4 ^ k * √(2 * k + 1)) =
      fun k => √((Wallis.W k)⁻¹) := by
    funext k
    have hy : (0:ℝ) ≤ (k.centralBinom : ℝ) / 4 ^ k := by positivity
    rw [← sqrt_sq hy, ← sqrt_mul (sq_nonneg _)]
    congr 1
    exact eq_inv_of_mul_eq_one_left (by linarith [wallis_central k])
  rw [h]
  have : (2 / π) = (π / 2)⁻¹ := by field_simp
  rw [this]
  exact (Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)).sqrt

theorem choose_half (n : ℕ) : (n.choose (n / 2) : ℝ) / 2 ^ n =
    (((n + 1) / 2).centralBinom : ℝ) / 4 ^ ((n + 1) / 2) := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, Nat.centralBinom, pow_mul]
    norm_num
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
    have h : (m+1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ,
        ← Nat.choose_symm_half m]; ring
    rw [h, pow_succ, pow_mul, pow_succ]; push_cast; norm_num
    field_simp; ring

theorem half_ratio : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ) / 2 - (1 / 2) / n) atTop (𝓝 (1 / 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · have : (n:ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']; linarith
  · have : 2 * ((n / 2 : ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']; linarith

theorem const_ratio (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat c

theorem central_zero :
    Tendsto (fun n : ℕ => (n.choose (n / 2) : ℝ) / 2 ^ n * √n) atTop (𝓝 √(2 / π)) := by
  have hr : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2 * b)] with n hn; omega
  have h1 := centralBinom_tendsto.comp hr
  have h2 : Tendsto (fun n : ℕ => √((2 * (((n + 1) / 2 : ℕ):ℝ) + 1) / n)) atTop (𝓝 1) := by
    nth_rewrite 2 [← sqrt_one]
    refine Tendsto.sqrt ?_
    have h : Tendsto (fun n : ℕ => (1:ℝ) + 2 / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (const_ratio _)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n hn <;>
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
    · have : (n:ℝ) ≤ 2 * ((n + 1) / 2 : ℕ) := by
        exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
      rw [le_div_iff₀ hn']; linarith
    · have : 2 * (((n + 1) / 2 : ℕ):ℝ) ≤ n + 1 := by
        exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
      rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']; linarith
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Pi.div_apply]
  rw [choose_half, sqrt_div (by positivity)]
  have : 0 < √(2 * (((n + 1) / 2 : ℕ):ℝ) + 1) := by positivity
  have : 0 < √(n:ℝ) := by positivity
  field_simp

theorem central_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose (n / 2 + k) : ℝ) / 2 ^ n * √n) atTop (𝓝 √(2 / π)) := by
  induction k with
  | zero => simpa using central_zero
  | succ k ih =>
    have h1 : Tendsto (fun n : ℕ => ((1 - ((n / 2 : ℕ):ℝ) / n - k / n) /
        (((n / 2 : ℕ):ℝ) / n + (k + 1) / n) : ℝ)) atTop (𝓝 ((1 - 1 / 2 - 0) / (1 / 2 + 0))) :=
      ((tendsto_const_nhds.sub half_ratio).sub (const_ratio _)).div
        (half_ratio.add (const_ratio _)) (by norm_num)
    have h2 := ih.mul h1
    norm_num at h2
    have h3 : √2 / √π = √(2 / π) := (sqrt_div (by norm_num) _).symm
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k + 2)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc : (n.choose (n / 2 + k + 1) : ℝ) * ((n / 2 : ℕ) + k + 1) =
        n.choose (n / 2 + k) * (n - (n / 2 : ℕ) - k) := by
      have := Nat.choose_succ_right_eq n (n / 2 + k)
      have h : ((n - (n / 2 + k) : ℕ):ℝ) = n - (n / 2 : ℕ) - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h]; exact_mod_cast this
    have e : ((1 - ((n / 2 : ℕ):ℝ) / n - k / n) / (((n / 2 : ℕ):ℝ) / n + (k + 1) / n)) =
        (n - (n / 2 : ℕ) - k) / ((n / 2 : ℕ) + k + 1) := by
      field_simp
      try ring
    rw [e, ← add_assoc]
    have : (n.choose (n / 2 + k + 1) : ℝ) =
        n.choose (n / 2 + k) * (n - (n / 2 : ℕ) - k) / ((n / 2 : ℕ) + k + 1) := by
      rw [eq_div_iff (by positivity), hc]
    rw [this]; ring

#print axioms central_tendsto
end
end Sharp
