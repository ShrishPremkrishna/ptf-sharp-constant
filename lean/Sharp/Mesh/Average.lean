import Sharp.Mesh.Tests

/-! The same-lag pairing evaluates the mean number of bad pairs at precisely
one lag. The second path gives a difference of normalized rates. -/
namespace Sharp.Mesh
open MeasureTheory Finset
noncomputable section
variable {n : ℕ}

lemma card_bad_eq (l : ℕ) (δ t : ℝ) (f : ℝ → VectorSpace n) :
    ((badIndices l f t δ).card : ℝ) =
    ∑ i ∈ range (half l), (marked δ).eval (f (node l t i)) (f (node l t (i+half l))) := by
  classical
  unfold badIndices
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  simp [marked, Set.indicator]

lemma integrable_card_bad (l : ℕ) (δ t : ℝ) (P : Poly n) :
    Integrable (fun p => ((badIndices l (arc P p) t δ).card:ℝ)) (pairs n) := by
  simp only [card_bad_eq]
  exact integrable_finsetSum _ fun i _ => (marked δ).integrable P _ _

lemma mean_card_bad (l : ℕ) (δ t : ℝ) (P : Poly n) :
    (∫ p, ((badIndices l (arc P p) t δ).card:ℝ) ∂pairs n) =
      half l * (marked δ).avg P (t/2) := by
  simp only [card_bad_eq, grid_shift]
  rw [integral_finsetSum _ fun i _ => (marked δ).integrable P _ _]
  simp only [PairTest.stationarity, sum_const, card_range, nsmul_eq_mul]

def speed (P : Poly n) (t : ℝ) := twoCut.avg P t / t

lemma mean_singlePath (l : ℕ) {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t : ℝ} (ht : 0 < t) :
    (∫ p, singlePath l t (arc P p) ∂pairs n) ≤ m * t / Real.pi := by
  have hp : 0 < (steps l:ℝ) := by exact_mod_cast steps_pos l
  change (∫ p, oneCut.length l t (arc P p) ∂pairs n) ≤ _
  rw [PairTest.mean_length]
  apply (mul_le_mul_of_nonneg_left (mean_oneCut hd (by positivity : 0 ≤ t / steps l)) hp.le).trans
  exact le_of_eq (by field_simp)

lemma speed_bounds {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t : ℝ} (ht : 0 < t) : 0 ≤ speed P t ∧ speed P t ≤ 2*m/Real.pi := by
  have h1 : Integrable (fun p => oneCut.eval (grad P p.1) (arc P p t)) (pairs n) := by
    simpa only [arc, rot_zero] using (oneCut.integrable P 0 t)
  have h2 : Integrable (fun p => twoCut.eval (grad P p.1) (arc P p t)) (pairs n) := by
    simpa only [arc, rot_zero] using (twoCut.integrable P 0 t)
  constructor
  · exact div_nonneg (integral_nonneg (fun _ => twoCut.nonneg _ _)) ht.le
  · rw [speed, div_le_iff₀ ht]
    have h := integral_mono h2 (h1.const_mul 2) (fun _ => twoCut_le _ _)
    rw [integral_const_mul] at h
    change twoCut.avg P t ≤ 2 * oneCut.avg P t at h
    calc
      _ ≤ 2 * (m*t / Real.pi) := h.trans (by linarith [mean_oneCut hd ht.le])
      _ = _ := by ring

lemma pairExcess_eq (m : ℕ) (t : ℝ) (P : Poly n) (p : Pair n) :
    pairExcess m t (arc P p) =
      twoCut.length m t (arc P p) - twoCut.eval (arc P p 0) (arc P p t) := by
  simp only [pairExcess, excess, path, node_zero, node_last]
  rfl

lemma integrable_pairExcess (m : ℕ) (t : ℝ) (P : Poly n) :
    Integrable (fun p => pairExcess m t (arc P p)) (pairs n) := by
  simp only [pairExcess_eq]
  exact (twoCut.length_integrable P m t).sub (twoCut.integrable P 0 t)

lemma mean_pairExcess (m : ℕ) {t : ℝ} (ht : 0 < t) (P : Poly n) :
    (∫ p, pairExcess m t (arc P p) ∂pairs n) =
      t * (speed P (t/steps m) - speed P t) := by
  have hp : 0 < (steps m:ℝ) := by exact_mod_cast steps_pos m
  simp only [pairExcess_eq]
  rw [integral_sub (twoCut.length_integrable P m t) (twoCut.integrable P 0 t),
    PairTest.mean_length]
  have he : (∫ p, twoCut.eval (arc P p 0) (arc P p t) ∂pairs n) = twoCut.avg P t := by
    simpa only [zero_add] using twoCut.stationarity P 0 t
  rw [he]
  unfold speed
  field_simp

end
end Sharp.Mesh
