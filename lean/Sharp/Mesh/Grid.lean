import Sharp.Mesh.Detection

/-! Finite variant of §§4.4–6. Pair the first half of an auxiliary grid with
the second half at fixed lag t/2. Its size need not match the detection mesh. -/
namespace Sharp.Mesh
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def half (l : ℕ) := 2*l+1

lemma grid_shift (l : ℕ) (t : ℝ) (i : ℕ) :
    node l t (i + half l) = node l t i + t/2 := by
  have h : node l t (i + half l) = node l t i + node l t (half l) := by
    unfold node
    rw [Nat.cast_add, add_mul]
  rw [h, half, node_mid]

open Classical in
def badIndices (l : ℕ) (f : ℝ → E) (t δ : ℝ) : Finset ℕ :=
  (Finset.range (half l)).filter fun i =>
    badPair δ (f (node l t i)) (f (node l t (i + half l)))

lemma mem_badIndices {l i : ℕ} {f : ℝ → E} {t δ : ℝ} :
    i ∈ badIndices l f t δ ↔ i < half l ∧
      badPair δ (f (node l t i)) (f (node l t (i+half l))) := by
  classical
  simp [badIndices]

/-- One far endpoint per pair, with no repetitions. -/
lemma select_far {m l : ℕ} {f : ℝ → E} {t δ : ℝ} (hd : 0 < δ)
    (hm : f (t/2) ≠ 0) (hn : 2*m+1 ≤ (badIndices l f t δ).card) :
    ∃ w : Fin (2*m+1) → ℕ, Function.Injective w ∧
      ∀ i, w i ≤ steps l ∧ far (Real.sqrt (δ/2)/2) (f (t/2)) (f (node l t (w i))) := by
  obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq hn
  let e := (Finset.equivFinOfCardEq hcard).symm
  let a (i : Fin (2*m+1)) := (e i).val
  have ha (i) : a i < half l ∧
      badPair δ (f (node l t (a i))) (f (node l t (a i + half l))) :=
    mem_badIndices.mp (hU (e i).property)
  have pick (i) : ∃ j, (j = a i ∨ j = a i + half l) ∧
      far (Real.sqrt (δ/2)/2) (f (t/2)) (f (node l t j)) := by
    rcases far_of_bad hd hm (ha i).2 with h | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  choose w hw hw' using pick
  refine ⟨w, ?_, fun i => ⟨?_, hw' i⟩⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    change a i = a j
    have hi := (ha i).1
    have hj := (ha j).1
    rcases hw i with h₁ | h₁ <;> rcases hw j with h₂ | h₂ <;> omega
  · have hi := (ha i).1
    change w i ≤ 2 * half l
    rcases hw i with h | h <;> omega

def gridFactor (m l : ℕ) := (2*(m:ℝ)+1) * (Real.pi / (2 * (1 / (steps l:ℝ))))^(2*m)

lemma gridFactor_pos (m l : ℕ) : 0 < gridFactor m l := by
  have h := steps_pos l
  unfold gridFactor
  positivity

lemma grid_witness {m l : ℕ} {f : ℝ → E} {t δ : ℝ} (hf : IsTrigV m f)
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < δ) (hm : f (t/2) ≠ 0)
    (hn : 2*m+1 ≤ (badIndices l f t δ).card) :
    ∃ v ∈ Icc (0:ℝ) t, far (Real.sqrt (δ/2)/2) (f (t/2)) (f v) ∧
      ∀ u ∈ Icc (0:ℝ) t, ‖f u‖ ≤ gridFactor m l * ‖f v‖ := by
  obtain ⟨w,hw,hgood⟩ := select_far hd hm hn
  let v (i : Fin (2*m+1)) := node l t (w i)
  have hv (i) : v i ∈ Icc (0:ℝ) t := node_mem (hgood i).1 ht
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖f (v i)‖) Finset.univ_nonempty
  have hp := steps_pos l
  refine ⟨v i,hv i,(hgood i).2,fun u hu => ?_⟩
  exact arc_interp m f hf 0 t (1 / (steps l : ℝ)) ‖f (v i)‖ ht ht1 (by positivity)
    v (fun j => by simpa using hv j) (fun j k hjk => node_sep (hw.ne hjk) ht)
    (fun j => hmax j (Finset.mem_univ j)) u (by simpa using hu)

def gridGain (m l : ℕ) (δ : ℝ) :=
  (Real.sqrt (δ/2)/2) / (gridFactor m l * interpFactor m)

lemma gridGain_pos (m l : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < gridGain m l δ :=
  div_pos (by positivity) (mul_pos (gridFactor_pos m l) (interpFactor_pos m))

theorem grid_detect {m l : ℕ} {f : ℝ → E} {t δ : ℝ} (hf : IsTrigV m f)
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < δ) (hm : f (t/2) ≠ 0)
    (hn : 2*m+1 ≤ (badIndices l f t δ).card) :
    ∃ i j : ℕ, i < 2*m+1 ∧ 2*m+1 < j ∧ j ≤ steps m ∧
      far (gridGain m l δ) (f (t/2)) (f (node m t i)) ∧
      far (gridGain m l δ) (f (t/2)) (f (node m t j)) := by
  obtain ⟨v,hv,⟨hv0,hvp⟩,hvmax⟩ := grid_witness hf ht ht1 hd hm hn
  let P := transverse (f (t/2))
  have hr : 0 < Real.sqrt (δ/2)/2 := by positivity
  have hI := interpFactor_pos m
  have hS := gridFactor_pos m l
  have good (k : ℕ) (hk : k ≤ steps m)
      (h : ‖P (f v)‖ ≤ interpFactor m * ‖P (f (node m t k))‖) :
      far (gridGain m l δ) (f (t/2)) (f (node m t k)) := by
    have hpos := pos_of_mul_pos_right ((mul_pos hr hv0).trans_le (hvp.trans h)) hI.le
    refine ⟨hpos.trans_le (Submodule.norm_starProjection_apply_le _ _), ?_⟩
    unfold gridGain
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hS hI)]
    calc
      _ ≤ Real.sqrt (δ/2)/2 * (gridFactor m l * ‖f v‖) :=
        mul_le_mul_of_nonneg_left (hvmax _ (node_mem hk ht)) hr.le
      _ = gridFactor m l * (Real.sqrt (δ/2)/2 * ‖f v‖) := by ring
      _ ≤ gridFactor m l * (interpFactor m * ‖P (f (node m t k))‖) :=
        mul_le_mul_of_nonneg_left (hvp.trans h) hS.le
      _ = _ := by unfold P; ring
  obtain ⟨i,_,hi,hit,hi'⟩ := mesh_max ht ht1 (hf.comp P) 0 (by omega)
  obtain ⟨j,hj,_,hjt,hj'⟩ := mesh_max ht ht1 (hf.comp P) (2*m+2) le_rfl
  exact ⟨i,j,by omega,by omega,hjt,good i hit (hi' v hv),good j hjt (hj' v hv)⟩

end
end Sharp.Mesh
