import Sharp.Arc.Interp
import Mathlib.Tactic.FieldSimp

/-! §4.5. Uniform mesh detection by interpolation. Avoid choosing a maximizing
point on the arc by comparing directly to the witness on a large subset. -/
namespace Sharp.Mesh
open MeasureTheory Set
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def steps (m : ℕ) := 2 * (2*m+1)
def node (m : ℕ) (t : ℝ) (j : ℕ) := j * (t / (steps m : ℝ))

lemma steps_pos (m : ℕ) : 0 < steps m := by unfold steps; omega

@[simp] lemma node_zero (m : ℕ) (t : ℝ) : node m t 0 = 0 := by simp [node]

@[simp] lemma node_last (m : ℕ) (t : ℝ) : node m t (steps m) = t := by
  have h : (steps m : ℝ) ≠ 0 := by exact_mod_cast (steps_pos m).ne'
  unfold node
  field_simp

@[simp] lemma node_mid (m : ℕ) (t : ℝ) : node m t (2*m+1) = t/2 := by
  unfold node steps
  push_cast
  field_simp

lemma node_mem {m j : ℕ} (hj : j ≤ steps m) {t : ℝ} (ht : 0 < t) :
    node m t j ∈ Icc (0 : ℝ) t := by
  have hp := steps_pos m
  constructor
  · unfold node
    positivity
  · calc
      _ ≤ node m t (steps m) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = t := node_last m t

lemma node_sep {m i j : ℕ} (h : i ≠ j) {t : ℝ} (ht : 0 < t) :
    (1 / (steps m : ℝ)) * t ≤ |node m t i - node m t j| := by
  have hp := steps_pos m
  have aux {a b : ℕ} (hab : a < b) : (1:ℝ) / steps m * t ≤ node m t b - node m t a := by
    unfold node
    rw [← sub_mul, one_div, inv_mul_eq_div]
    exact le_mul_of_one_le_left (by positivity)
      (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast hab)
  rcases lt_or_gt_of_ne h with h | h
  · exact (aux h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (aux h).trans (le_abs_self _)

def interpFactor (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * (Real.pi / (2 * (1 / (steps m : ℝ)))) ^ (2*m)

lemma interpFactor_pos (m : ℕ) : 0 < interpFactor m := by
  have h := steps_pos m
  unfold interpFactor
  positivity

def subsetFactor (m : ℕ) (p : ℝ) : ℝ :=
  (2 * (m : ℝ) + 1) * (3 * Real.pi * (2 * (m : ℝ) + 1) / (2 * p)) ^ (2 * m)

lemma subsetFactor_pos (m : ℕ) {p : ℝ} (hp : 0 < p) : 0 < subsetFactor m p := by
  unfold subsetFactor
  positivity

lemma mesh_max {m : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {f : ℝ → F} (hf : IsTrigV m f) (start : ℕ) (hs : start ≤ 2*m+2) :
    ∃ j, start ≤ j ∧ j ≤ start + 2*m ∧ j ≤ steps m ∧
      ∀ v ∈ Icc (0 : ℝ) t, ‖f v‖ ≤ interpFactor m * ‖f (node m t j)‖ := by
  let w (i : Fin (2*m+1)) := node m t (start+i.val)
  have htop (i : Fin (2*m+1)) : start+i.val ≤ steps m := by unfold steps; omega
  have hp := steps_pos m
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2*m+1)))
    (fun i => ‖f (w i)‖) Finset.univ_nonempty
  refine ⟨start+i.val, by omega, by omega, htop i, fun v hv => ?_⟩
  exact arc_interp m f hf 0 t (1 / (steps m : ℝ)) ‖f (w i)‖ ht ht1 (by positivity)
    w (fun j => by simpa using node_mem (htop j) ht)
    (fun j k hjk => node_sep (by simpa using (show j.val ≠ k.val from fun h => hjk (Fin.ext h))) ht)
    (fun j => hi j (Finset.mem_univ j)) v (by simpa using hv)

def gain (m : ℕ) (p r : ℝ) := r / (subsetFactor m p * interpFactor m)

/-- If a linear projection preserves a fraction r of the norm on a set of
relative length p, it preserves a fixed fraction at nodes strictly before and
after the midpoint. In particular both selected projected values are nonzero. -/
theorem two_nodes {m : ℕ} {t p r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p)
    (hr : 0 < r) {f : ℝ → E} (hf : IsTrigV m f) (P : E →L[ℝ] F)
    (A : Set ℝ) (hA : A ⊆ Icc 0 t) (hvol : ENNReal.ofReal (p*t) ≤ volume A)
    (hgood : ∀ v ∈ A, 0 < ‖f v‖ ∧ r * ‖f v‖ ≤ ‖P (f v)‖) :
    ∃ i j : ℕ, i < 2*m+1 ∧ 2*m+1 < j ∧ j ≤ steps m ∧
      (0 < ‖P (f (node m t i))‖ ∧ gain m p r * ‖f (node m t i)‖ ≤ ‖P (f (node m t i))‖) ∧
      (0 < ‖P (f (node m t j))‖ ∧ gain m p r * ‖f (node m t j)‖ ≤ ‖P (f (node m t j))‖) := by
  obtain ⟨v, hv, hvmax⟩ := exists_large_on_subset m f hf 0 t p ht ht1 hp A
    (by simpa using hA) hvol
  obtain ⟨hv0, hvp⟩ := hgood v hv
  have hI := interpFactor_pos m
  have hS := subsetFactor_pos m hp
  have good (k : ℕ) (hk : k ≤ steps m)
      (h : ‖P (f v)‖ ≤ interpFactor m * ‖P (f (node m t k))‖) :
      0 < ‖P (f (node m t k))‖ ∧ gain m p r * ‖f (node m t k)‖ ≤ ‖P (f (node m t k))‖ := by
    constructor
    · exact pos_of_mul_pos_right ((mul_pos hr hv0).trans_le (hvp.trans h)) hI.le
    · unfold gain
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hS hI)]
      calc
        _ ≤ r * (subsetFactor m p * ‖f v‖) :=
          mul_le_mul_of_nonneg_left (hvmax _ (by simpa using node_mem hk ht)) hr.le
        _ = subsetFactor m p * (r * ‖f v‖) := by ring
        _ ≤ subsetFactor m p * (interpFactor m * ‖P (f (node m t k))‖) :=
          mul_le_mul_of_nonneg_left (hvp.trans h) hS.le
        _ = _ := by ring
  obtain ⟨i, _, hi, hit, hi'⟩ := mesh_max ht ht1 (hf.comp P) 0 (by omega)
  obtain ⟨j, hj, _, hjt, hj'⟩ := mesh_max ht ht1 (hf.comp P) (2*m+2) le_rfl
  exact ⟨i, j, by omega, by omega, hjt, good i hit (hi' v (hA hv)), good j hjt (hj' v (hA hv))⟩

end
end Sharp.Mesh
