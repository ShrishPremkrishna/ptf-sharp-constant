import Sharp.Mesh.Finite
import Sharp.Lower.GradPair
import Sharp.Lower.GaussNull
import Sharp.Arc.Rotation
import Sharp.Arc.Gauss

/-! Stationarity identities used with the two finite meshes. -/
namespace Sharp.Mesh
open MeasureTheory ProbabilityTheory Finset Set Filter MvPolynomial
open scoped BigOperators
noncomputable section
variable {n : ℕ}
abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Pair (n : ℕ) := Point n × Point n
abbrev VectorSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
def pairs (n : ℕ) : Measure (Pair n) := (gauss (Fin n)).prod (gauss (Fin n))
instance (n : ℕ) : IsProbabilityMeasure (pairs n) := by unfold pairs; infer_instance

def arc (P : Poly n) (p : Pair n) (t : ℝ) := grad P (rot t p).1

lemma partial_degree {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1) (i : Fin n) :
    (pderiv i P).totalDegree ≤ m := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun k hk => ?_
  have hs : k + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hk ⊢
    rw [coeff_pderiv] at hk
    exact left_ne_zero_of_mul hk
  have h := (le_totalDegree hs).trans hd
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by simp)] at h
  exact Nat.le_of_succ_le_succ h

lemma arc_trig {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1) (p : Pair n) :
    IsTrigV m (arc P p) :=
  isTrigV_restrict (fun i => pderiv i P) m (partial_degree hd) p

lemma rot_preserving (s : ℝ) : MeasurePreserving (rot s) (pairs n) (pairs n) :=
  rot_gaussian s

lemma grad_measurable (P : Poly n) : Measurable (grad P) := (continuous_grad P).measurable

lemma arc_measurable (P : Poly n) (s : ℝ) : Measurable (fun p => arc P p s) :=
  (grad_measurable P).comp (measurable_fst.comp (rot_preserving s).measurable)

lemma ae_midpoint {P : Poly n} {i : Fin n} (hp : pderiv i P ≠ 0) (s : ℝ) :
    ∀ᵐ p ∂pairs n, arc P p s ≠ 0 := by
  have hv : ∀ᵐ x ∂gauss (Fin n), MvPolynomial.eval x (pderiv i P) ≠ 0 := by
    rw [ae_iff]
    simpa using gauss_polyNull (ι := Fin n) _ hp
  have hw : ∀ᵐ p ∂pairs n, MvPolynomial.eval p.1 (pderiv i P) ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae hv
  filter_upwards [(rot_preserving s).quasiMeasurePreserving.ae hw] with p h
  exact fun he => h (congrArg (fun v : VectorSpace n => v i) he)

/-- A pair test for which shifts and finite expectations are legitimate. -/
structure PairTest (n : ℕ) where
  eval : VectorSpace n → VectorSpace n → ℝ
  meas : Measurable (fun x : VectorSpace n × VectorSpace n => eval x.1 x.2)
  nonneg : ∀ x y, 0 ≤ eval x y
  bound : ∀ x y, eval x y ≤ 1

namespace PairTest

def avg (A : PairTest n) (P : Poly n) (t : ℝ) :=
  ∫ p, A.eval (grad P p.1) (arc P p t) ∂pairs n

lemma meas_pair (A : PairTest n) (P : Poly n) (s t : ℝ) :
    Measurable (fun p => A.eval (arc P p s) (arc P p t)) :=
  A.meas.comp ((arc_measurable P s).prodMk (arc_measurable P t))

lemma integrable (A : PairTest n) (P : Poly n) (s t : ℝ) :
    Integrable (fun p => A.eval (arc P p s) (arc P p t)) (pairs n) := by
  refine Integrable.of_bound (A.meas_pair P s t).aestronglyMeasurable 1
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (A.nonneg _ _)]
  exact A.bound _ _

lemma stationarity (A : PairTest n) (P : Poly n) (s t : ℝ) :
    (∫ p, A.eval (arc P p s) (arc P p (s+t)) ∂pairs n) = A.avg P t := by
  let g (p : Pair n) := A.eval (grad P p.1) (arc P p t)
  have hg : Measurable g := A.meas.comp
    (((grad_measurable P).comp measurable_fst).prodMk (arc_measurable P t))
  have he : (∫ p, g (rot s p) ∂pairs n) = ∫ p, g p ∂pairs n := by
    rw [← integral_map (rot_preserving s).measurable.aemeasurable hg.aestronglyMeasurable,
      (rot_preserving s).map_eq]
  simpa only [g, arc, rot_rot, avg] using he

def length (A : PairTest n) (l : ℕ) (t : ℝ) (f : ℝ → VectorSpace n) :=
  ∑ j ∈ range (steps l), A.eval (f (node l t j)) (f (node l t (j+1)))

lemma length_integrable (A : PairTest n) (P : Poly n) (l : ℕ) (t : ℝ) :
    Integrable (fun p => A.length l t (arc P p)) (pairs n) :=
  integrable_finsetSum _ fun _ _ => A.integrable P _ _

lemma mean_length (A : PairTest n) (P : Poly n) (l : ℕ) (t : ℝ) :
    (∫ p, A.length l t (arc P p) ∂pairs n) = steps l * A.avg P (t / steps l) := by
  have he (j : ℕ) : node l t (j+1) = node l t j + t / steps l := by
    simp [node, add_mul]
  unfold length
  rw [integral_finsetSum _ fun j _ => A.integrable P _ _]
  simp only [he, stationarity, sum_const, card_range, nsmul_eq_mul]

end PairTest
end
end Sharp.Mesh
