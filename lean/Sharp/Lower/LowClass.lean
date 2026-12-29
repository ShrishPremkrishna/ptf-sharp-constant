import Sharp.Lower.NearRoots
import Sharp.Lower.Interval

/-! §3.3 applied to the coordinates with small coefficients. -/
namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

open Classical in
/-- A regular linear form of norm at least one half is rarely near a root. -/
theorem near_prob (d : ℕ) (h : Polynomial ℝ) (hdeg : h.natDegree ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (a : Fin n → ℝ), 1 / 4 ≤ ∑ i, a i ^ 2 → ∑ i, a i ^ 2 ≤ 1 →
      (∀ i, |a i| ≤ τ) → ∀ x : ℝ, 0 < x →
      𝔼 z, (if nearRe h x (clin a z) then (1 : ℝ) else 0) ≤ (2 * d + 1) * x + ε := by
  obtain ⟨τ, hτ, hlim⟩ := interval_limit (ε / (d + 1)) (by positivity)
  refine ⟨τ, hτ, fun n a h1 h2 hreg x hx => ?_⟩
  set s := (h.map (algebraMap ℝ ℂ)).roots.toFinset
  have hcard : (s.card : ℝ) ≤ d := by
    have : s.card ≤ d := (Multiset.toFinset_card_le _).trans ((cRoots_card h).le.trans hdeg)
    exact_mod_cast this
  have hone : ∀ r : ℂ, 𝔼 z, (Set.Icc (r.re - x) (r.re + x)).indicator (1 : ℝ → ℝ) (clin a z) ≤
      2 * x + ε / (d + 1) := by
    intro r
    have k1 := (abs_le.1 (hlim n a h1 h2 hreg (Set.Icc (r.re - x) (r.re + x)) Set.ordConnected_Icc)).2
    have k2 := gauss_short (v := Real.toNNReal (∑ i, a i ^ 2))
      (by rw [Real.coe_toNNReal _ (by linarith)]; exact h1) (by linarith : r.re - x ≤ r.re + x)
    linarith
  have hpt : ∀ z, (if nearRe h x (clin a z) then (1 : ℝ) else 0) ≤
      ∑ r ∈ s, (Set.Icc (r.re - x) (r.re + x)).indicator (1 : ℝ → ℝ) (clin a z) := by
    intro z
    have hnn : ∀ r ∈ s, 0 ≤ (Set.Icc (r.re - x) (r.re + x)).indicator (1 : ℝ → ℝ) (clin a z) :=
      fun r _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    split_ifs with hn
    · obtain ⟨r, hr, hrx⟩ := hn
      have := single_le_sum hnn (Multiset.mem_toFinset.2 hr)
      rw [Set.indicator_of_mem] at this
      · exact this
      · rw [abs_le] at hrx; constructor <;> linarith
    · exact sum_nonneg hnn
  refine (expect_le_expect fun z _ => hpt z).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul s _ _ fun r _ => hone r).trans ?_
  rw [nsmul_eq_mul]
  have k1 : (s.card : ℝ) * (2 * x + ε / (d + 1)) ≤ d * (2 * x + ε / (d + 1)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have k2 : (d : ℝ) * (ε / (d + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem expect_fill (S : Finset (Fin n)) (g : Cube n → ℝ) :
    𝔼 z, 𝔼 y, g (fill S z y) = 𝔼 x, g x := by
  have h : ∀ z, 𝔼 y, g (fill S z y) = 𝔼 y, g (splice S z y) := fun z => mean_restrict S z g
  simp_rw [h]; exact expect_splice S g

theorem clin_fill (S : Finset (Fin n)) (a : Fin n → ℝ) (z : Cube n) (y : Cube S.card) :
    clin a (fill S z y) = clin (fun i => if i ∈ S then 0 else a i) z +
      clin (fun j => a (S.equivFin.symm j)) y := by
  unfold clin lin
  have e1 : ∑ i, (if i ∈ S then 0 else a i) * coord z i = ∑ i ∈ Sᶜ, a i * coord z i := by
    rw [← sum_add_sum_compl S, sum_eq_zero fun i hi => by rw [if_pos hi, zero_mul], zero_add]
    exact sum_congr rfl fun i hi => by rw [if_neg (mem_compl.1 hi)]
  have e2 : ∑ j, a (S.equivFin.symm j) * coord y j = ∑ i ∈ S, a i * coord (fill S z y) i := by
    rw [← sum_coe_sort S]
    symm
    refine Fintype.sum_equiv S.equivFin _ _ fun i => ?_
    simp [coord, fill]
  rw [e1, e2, ← sum_add_sum_compl S, add_comm]
  congr 1
  exact sum_congr rfl fun i hi => by simp [coord, fill, mem_compl.1 hi]

theorem sum_sq_equiv (S : Finset (Fin n)) (a : Fin n → ℝ) :
    ∑ j, a (S.equivFin.symm j) ^ 2 = ∑ i ∈ S, a i ^ 2 := by
  rw [← sum_coe_sort S]
  exact Fintype.sum_equiv S.equivFin.symm _ _ fun j => rfl

/-- Weighted sums with uniform weights are averages. -/
theorem uniform_sum {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) :
    ∑ ω, (1 / (Fintype.card Ω : ℝ)) * g ω = 𝔼 ω, g ω := by
  rw [← mul_sum, Fintype.expect_eq_sum_div_card]; ring

/-- The coordinates whose coefficient is below `b / √n` have cost of order `b √n`. -/
theorem low_class (d : ℕ) (hd : 1 ≤ d) (h : Polynomial ℝ) (hh : h ≠ 0) (hdeg : h.natDegree ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → b < 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ (n : ℕ) (a : Fin n → ℝ) (q : Cube n → ℝ), ∑ i, a i ^ 2 = 1 → (∀ i, 0 ≤ a i) →
        (∀ i, a i ≤ τ) → HasDegree d q → 𝔼 x, (q x - h.eval (clin a x)) ^ 2 ≤ τ →
        cost (univ.filter fun i => a i < b / √n) (signFn q) ≤ (C * b + ε) * √n := by
  classical
  obtain ⟨C, hC, hsp⟩ := spread_cost d hd h hh hdeg
  refine ⟨C * (2 * d + 1), by positivity, fun b hb hb2 ε hε => ?_⟩
  set e := ε / (2 * C)
  have he : 0 < e := by positivity
  obtain ⟨τ₁, hτ₁, hnear⟩ := near_prob d h hdeg e he
  refine ⟨min τ₁ (e * b ^ (2 * d)), lt_min hτ₁ (by positivity),
    fun n a q h1 h0 hreg hq hclose => ?_⟩
  set S := univ.filter fun i => a i < b / √n
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h2 | h2
    · subst h2; simp at h1
    · exact_mod_cast h2
  have hSn : (S.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans (by simp)
  have hSb : ∑ i ∈ S, a i ^ 2 ≤ b ^ 2 := by
    have k : ∀ i ∈ S, a i ^ 2 ≤ b ^ 2 / n := fun i hi => by
      have := pow_le_pow_left₀ (h0 i) (mem_filter.1 hi).2.le 2
      rwa [div_pow, Real.sq_sqrt hn.le] at this
    refine (sum_le_card_nsmul S _ _ k).trans ?_
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hn, mul_comm]
    exact mul_le_mul_of_nonneg_left hSn (sq_nonneg b)
  set a' : Fin n → ℝ := fun i => if i ∈ S then 0 else a i
  have ha' : ∑ i, a' i ^ 2 = 1 - ∑ i ∈ S, a i ^ 2 := by
    rw [← h1, ← sum_add_sum_compl S (fun i => a i ^ 2), ← sum_add_sum_compl S (fun i => a' i ^ 2)]
    have k1 : ∑ i ∈ S, a' i ^ 2 = 0 := sum_eq_zero fun i hi => by simp [a', hi]
    have k2 : ∑ i ∈ Sᶜ, a' i ^ 2 = ∑ i ∈ Sᶜ, a i ^ 2 := sum_congr rfl fun i hi => by
      simp [a', mem_compl.1 hi]
    rw [k1, k2]; ring
  have hS0 : 0 ≤ ∑ i ∈ S, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hcard : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  have hmain := hsp (Ω := Cube n) (fun _ => 1 / (Fintype.card (Cube n) : ℝ)) (fun _ => S.card)
    (fun z => restrict S z q) (fun z => clin a' z) (fun _ j => a (S.equivFin.symm j)) b n
    (2 * d + 1) e hb (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) he.le (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact (mul_one_div_cancel hcard.ne').le)
    (fun z => hq.restrict S z) (fun _ => hSn) (fun _ => by rw [sum_sq_equiv]; exact hSb)
    (fun x hx _ => by
      have k := hnear n a' (by rw [ha']; nlinarith) (by rw [ha']; linarith) (fun i => by
        simp only [a']; split_ifs
        · simpa using hτ₁.le
        · rw [abs_of_nonneg (h0 i)]; exact (hreg i).trans (min_le_left _ _)) x hx
      rw [← uniform_sum] at k
      simpa only [mul_ite, mul_one, mul_zero] using k)
  have hcost : avgCost (fun _ : Cube n => 1 / (Fintype.card (Cube n) : ℝ))
      (fun z => restrict S z q) = cost S (signFn q) := by
    unfold avgCost
    rw [uniform_sum]
    have k : ∀ z, AS (signFn (restrict S z q)) = cost S (slice S z (signFn q)) := fun z =>
      as_restrict S z (signFn q)
    simp_rw [k]
    rw [expect_cost_slice, inter_self]
  have herr : sqErr (fun _ : Cube n => 1 / (Fintype.card (Cube n) : ℝ))
      (fun z => restrict S z q) h (fun z => clin a' z) (fun _ j => a (S.equivFin.symm j)) =
      𝔼 x, (q x - h.eval (clin a x)) ^ 2 := by
    unfold sqErr
    rw [uniform_sum, ← expect_fill S (fun x => (q x - h.eval (clin a x)) ^ 2)]
    refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => ?_
    rw [clin_fill]; rfl
  rw [hcost, herr] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have k1 : (𝔼 x, (q x - h.eval (clin a x)) ^ 2) / b ^ (2 * d) ≤ e := by
    rw [div_le_iff₀ (by positivity)]; exact hclose.trans (min_le_right _ _)
  have k2 : C * (2 * e) = ε := by simp only [e]; field_simp
  have k3 := mul_le_mul_of_nonneg_left k1 hC.le
  linarith

#print axioms low_class
end
end Sharp
