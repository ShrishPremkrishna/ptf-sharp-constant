import Sharp.Mesh.ArcLaw
import Sharp.Mesh.Excess

/-! Pair functions on the Gaussian arc and the rotation estimate on their
expectations. The sign of a product can be replaced by the product of signs
for the crossing bound, using a union bound for the two projections. -/
namespace Sharp.Mesh
open MeasureTheory ProbabilityTheory Finset Set Filter
noncomputable section
variable {n : ℕ}

def marked (δ : ℝ) : PairTest n where
  eval x y := {p : VectorSpace n × VectorSpace n | badPair δ p.1 p.2}.indicator 1 (x,y)
  meas := measurable_one.indicator (measurableSet_bad δ continuous_fst continuous_snd)
  nonneg x y := by simp only [indicator]; split <;> simp
  bound x y := by simp only [indicator]; split <;> simp

lemma marked_indicator (δ : ℝ) (P : Poly n) (s t : ℝ) :
    (fun p => (marked δ).eval (arc P p s) (arc P p t)) =
    {p | badPair δ (arc P p s) (arc P p t)}.indicator 1 := by
  classical
  funext p
  simp [marked, Set.indicator]

lemma marked_avg (δ : ℝ) (P : Poly n) (t : ℝ) :
    (marked δ).avg P t =
      (pairs n).real {p | badPair δ (grad P p.1) (arc P p t)} := by
  have h : MeasurableSet {p | badPair δ (grad P p.1) (arc P p t)} := by
    apply measurableSet_bad
    · exact (continuous_grad P).comp continuous_fst
    · exact (continuous_grad P).comp
        (continuous_fst.comp (continuous_rot.comp (continuous_const.prodMk continuous_id)))
  rw [← integral_indicator_one h]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by simp [marked, Set.indicator]

lemma cut_joint : Measurable (fun p : VectorSpace n × Point n => cut p.1 p.2) := by
  have hs : Measurable sgn := by
    unfold sgn
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  apply hs.comp
  change Measurable (fun p : VectorSpace n × Point n => ∑ i, p.1 i * p.2 i)
  fun_prop

lemma measurable_cut_comp {α : Type*} [MeasurableSpace α] {f : α → VectorSpace n}
    {g : α → Point n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => cut (f x) (g x)) :=
  cut_joint.comp (hf.prodMk hg)

lemma measurable_changes {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => changes (f x) (g x) :=
  Measurable.ite (measurableSet_eq_fun hf hg) measurable_const measurable_const

lemma rate_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) : rate μ f g ≤ 1 := by
  rw [rate_measure μ hf hg]
  exact measureReal_le_one

def oneCut : PairTest n where
  eval x y := rate (gauss (Fin n)) (cut x) (cut y)
  meas := by
    have h : Measurable (fun z : (VectorSpace n × VectorSpace n) × Point n =>
        changes (cut z.1.1 z.2) (cut z.1.2 z.2)) :=
      measurable_changes (cut_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (cut_joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := gauss (Fin n))).measurable
  nonneg _ _ := rate_nonneg _ _ _
  bound x y := rate_le_one _ (measurable_cut x) (measurable_cut y)

lemma twoCut_eq (x y : VectorSpace n) :
    rate (pairs n) (productSign (cut x)) (productSign (cut y)) =
    prodRate (oneCut.eval x y) := by
  rw [pairs, product_rate (measurable_cut x) (measurable_cut y) (signed_cut x) (signed_cut y),
    prodRate_eq]
  rfl

def twoCut : PairTest n where
  eval x y := rate (pairs n) (productSign (cut x)) (productSign (cut y))
  meas := by
    simp only [twoCut_eq, prodRate]
    exact (measurable_const.mul oneCut.meas).mul (measurable_const.sub oneCut.meas)
  nonneg _ _ := rate_nonneg _ _ _
  bound x y := rate_le_one _ (product_measurable (measurable_cut x))
    (product_measurable (measurable_cut y))

lemma twoCut_le (x y : VectorSpace n) : twoCut.eval x y ≤ 2 * oneCut.eval x y := by
  change rate (pairs n) (productSign (cut x)) (productSign (cut y)) ≤ _
  rw [twoCut_eq, prodRate]
  nlinarith [sq_nonneg (oneCut.eval x y)]

def projected (P : Poly n) (v : Point n) : Poly n :=
  ∑ i, v i • MvPolynomial.pderiv i P

lemma projected_degree {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1) (v : Point n) :
    (projected P v).totalDegree ≤ m :=
  MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans (partial_degree hd i)

lemma cut_grad (P : Poly n) (x v : Point n) :
    cut (grad P x) v = sgn (MvPolynomial.eval x (projected P v)) := by
  simp [cut, proj, lin, grad, projected, map_sum, MvPolynomial.smul_eval, mul_comm]

lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma rate_projected {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t : ℝ} (ht : 0 ≤ t) (v : Point n) :
    rate (pairs n) (fun p => cut (grad P p.1) v) (fun p => cut (arc P p t) v) ≤
      m*t / Real.pi := by
  have h₁ : Measurable (fun p : Pair n => cut (grad P p.1) v) :=
    measurable_cut_comp (f := fun p : Pair n => grad P p.1) (g := fun _ => v)
      ((grad_measurable P).comp measurable_fst) measurable_const
  have h₂ : Measurable (fun p : Pair n => cut (arc P p t) v) :=
    measurable_cut_comp (f := fun p : Pair n => arc P p t) (g := fun _ => v)
      (arc_measurable P t) measurable_const
  rw [rate_measure (pairs n) h₁ h₂]
  have h := rotation_disagree (pairs n) rot_preserving m (projected P v)
    (projected_degree hd v) t ht
  simp only [arc, cut_grad]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

def cutChange (P : Poly n) (t : ℝ) (q : Pair n × Point n) : ℝ :=
  changes (cut (grad P q.1.1) q.2) (cut (arc P q.1 t) q.2)

lemma integrable_cutChange (P : Poly n) (t : ℝ) :
    Integrable (cutChange P t) ((pairs n).prod (gauss (Fin n))) := by
  have h₁ : Measurable (fun q : Pair n × Point n => cut (grad P q.1.1) q.2) :=
    measurable_cut_comp (f := fun q : Pair n × Point n => grad P q.1.1) (g := fun q => q.2)
      ((grad_measurable P).comp (measurable_fst.comp measurable_fst)) measurable_snd
  have h₂ : Measurable (fun q : Pair n × Point n => cut (arc P q.1 t) q.2) :=
    measurable_cut_comp (f := fun q : Pair n × Point n => arc P q.1 t) (g := fun q => q.2)
      ((arc_measurable P t).comp measurable_fst) measurable_snd
  exact changes_integrable h₁ h₂

lemma mean_oneCut {m : ℕ} {P : Poly n} (hd : P.totalDegree ≤ m+1)
    {t : ℝ} (ht : 0 ≤ t) :
    oneCut.avg P t ≤ m*t / Real.pi := by
  have hi := integrable_cutChange P t
  have he : oneCut.avg P t =
      ∫ v, ∫ p, cutChange P t (p, v) ∂pairs n ∂gauss (Fin n) :=
    integral_integral_swap (f := fun p v => cutChange P t (p, v)) hi
  rw [he]
  have hb : (∫ _ : Point n, (m:ℝ)*t / Real.pi ∂gauss (Fin n)) = m*t / Real.pi := by simp
  rw [← hb]
  exact integral_mono hi.integral_prod_right (integrable_const _)
    fun v => rate_projected hd ht v

end
end Sharp.Mesh
