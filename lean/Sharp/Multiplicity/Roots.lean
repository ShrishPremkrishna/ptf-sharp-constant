import Sharp.Multiplicity.Induction
import Sharp.Base

namespace Sharp.Multiplicity
open Filter Topology Polynomial Finset
open scoped BigOperators
noncomputable section

lemma isolated_many (h : ℝ[X]) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ h.roots.toFinset, AllIsolated h r ρ := by
  classical
  let D (k : ℕ) := derivative^[k] h
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ r ∈ h.roots.toFinset,
      ∀ k ∈ range (h.natDegree+1), ∀ z ∈ (D k).roots.toFinset, z ≠ r → 3*ρ < |z-r| := by
    refine (eventually_all_finset _).mpr fun r _ => (eventually_all_finset _).mpr fun k _ =>
      (eventually_all_finset _).mpr fun z _ => ?_
    by_cases hz : z = r
    · exact Eventually.of_forall fun _ hn => (hn hz).elim
    have hp : 0 < |z-r|/3 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hz)) (by norm_num)
    have hl : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < |z-r|/3 :=
      (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds
    exact hl.mono fun ρ hρ _ => by linarith
  obtain ⟨ρ,hr,hρ⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨ρ,hρ,fun r hr' k hk z hz hez => ?_⟩
  by_contra hne
  have hkd : k ≤ h.natDegree := le_of_not_gt (fun hlt => hk (iterate_derivative_eq_zero hlt))
  have hroot : z ∈ (D k).roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hk).mpr hez)
  have hlt := hr r hr' k (mem_range.mpr (Nat.lt_succ_of_le hkd)) z hroot hne
  exact hlt.not_ge (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)

lemma multiplicity_sum (h : ℝ[X]) :
    (∑ r ∈ h.roots.toFinset, (h.rootMultiplicity r : ℝ) * (2*gphi r)) = 2*nSum h := by
  classical
  rw [nSum, Finset.sum_multiset_map_count, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Polynomial.count_roots, nsmul_eq_mul]
  ring

def rest (R : Finset ℝ) (ρ : ℝ) := {x : ℝ | ∀ r ∈ R, ρ ≤ |x-r|}

lemma gate_cover {n : ℕ} (a : Fin n → ℝ) (R : Finset ℝ) (ρ : ℝ)
    (T : Finset (Fin n)) (z : Cube n) :
    1 ≤ gate a (rest R ρ) T z + ∑ r ∈ R, gate a (Set.Icc (r-ρ) (r+ρ)) T z := by
  classical
  by_cases h : fixedSum a T z ∈ rest R ρ
  · have he : gate a (rest R ρ) T z = 1 := Set.indicator_of_mem h _
    rw [he]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (gate_mem _ _ _ _).1)
  change ¬∀ r ∈ R, ρ ≤ |fixedSum a T z-r| at h
  push Not at h
  obtain ⟨r,hr,hl⟩ := h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  have hm : fixedSum a T z ∈ Set.Icc (r-ρ) (r+ρ) := ⟨by linarith, by linarith⟩
  have he : gate a (Set.Icc (r-ρ) (r+ρ)) T z = 1 := Set.indicator_of_mem hm _
  refine le_add_of_nonneg_of_le (gate_mem _ _ _ _).1 ?_
  exact he.ge.trans (single_le_sum (f := fun s => gate a (Set.Icc (s-ρ) (s+ρ)) T z)
    (fun _ _ => (gate_mem _ _ _ _).1) hr)

lemma charge_cover {n : ℕ} (a : Fin n → ℝ) (R : Finset ℝ) (ρ : ℝ)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (f : Cube n → ℝ) :
    AS f ≤ (window a (rest R ρ) κ).localCost univ f +
      ∑ r ∈ R, (window a (Set.Icc (r-ρ) (r+ρ)) κ).localCost univ f := by
  classical
  let c (T : Finset (Fin n)) (z : Cube n) := cost (univ ∩ T) (slice T z f)
  have he : AS f = ∑ T, mask κ T / κ * 𝔼 z, c T z := by
    have hm := mask_slicing κ univ f
    have hi (T) : (𝔼 z, c T z) = 𝔼 z, cost univ (slice T z f) := by
      simp [c, expect_cost_slice]
    simp only [hi, div_mul_eq_mul_div, ← sum_div, hm, AS]
    field_simp
  rw [he]
  simp only [window_cost _ _ hk hk']
  rw [sum_comm (s := R), ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [← mul_sum, ← mul_add, ← expect_sum_comm, ← expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun z _ => ?_)
    (div_nonneg (mask_nonneg hk.le hk' T) hk.le)
  have hn : 0 ≤ c T z := sum_nonneg (s := univ ∩ T) (fun _ _ => influence_nonneg _ _)
  simpa only [c, add_mul, sum_mul, one_mul] using
    (mul_le_mul_of_nonneg_right (gate_cover a R ρ T z) hn)

end
end Sharp.Multiplicity
