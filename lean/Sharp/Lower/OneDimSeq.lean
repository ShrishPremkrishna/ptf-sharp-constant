import Sharp.Lower.TreeStatements

/-! §3.7 along sequences with nonnegative coefficients implies the uniform form `OneDim`. -/
namespace Sharp
open Finset Filter Topology
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Reflection of the coordinates selected by `s`. -/
def refl (s : Fin n → Bool) (x : Cube n) : Cube n := fun i => if s i then !(x i) else x i

theorem refl_refl (s : Fin n → Bool) (x : Cube n) : refl s (refl s x) = x := by
  funext i; unfold refl; split <;> simp

theorem expect_refl (s : Fin n → Bool) (g : Cube n → ℝ) : 𝔼 x, g (refl s x) = 𝔼 x, g x :=
  Fintype.expect_equiv (Function.Involutive.toPerm (refl s) (refl_refl s)) _ _ fun _ => rfl

theorem refl_flip (s : Fin n → Bool) (i : Fin n) (x : Cube n) :
    refl s (flip i x) = flip i (refl s x) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [refl, flip, Function.update_self]; split <;> rfl
  · simp [refl, flip, Function.update_of_ne h]

theorem as_refl (s : Fin n → Bool) (f : Cube n → ℝ) : AS (fun x => f (refl s x)) = AS f := by
  unfold AS cost influence
  refine sum_congr rfl fun i _ => ?_
  simp_rw [refl_flip]
  exact expect_refl s fun x => changes (f x) (f (flip i x))

theorem coord_refl (s : Fin n → Bool) (x : Cube n) (i : Fin n) :
    coord (refl s x) i = (if s i then -1 else 1) * coord x i := by
  unfold coord refl
  cases s i <;> cases x i <;> simp

/-- The reflected polynomial. -/
def reflP (s : Fin n → Bool) (q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.C (if s i then -1 else 1) * MvPolynomial.X i) q

theorem reflP_degree (s : Fin n → Bool) (q : MvPolynomial (Fin n) ℝ) :
    (reflP s q).totalDegree ≤ q.totalDegree := by
  refine totalDegree_bind_linear q _ fun i => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X i).le

theorem eval_reflP (s : Fin n → Bool) (q : MvPolynomial (Fin n) ℝ) (x : Cube n) :
    MvPolynomial.eval (coord x) (reflP s q) = MvPolynomial.eval (coord (refl s x)) q := by
  have h := MvPolynomial.comp_aeval_apply (R := ℝ) (fun i => MvPolynomial.C (if s i then -1 else 1) *
    MvPolynomial.X i) (MvPolynomial.aeval (coord x)) q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  refine h.trans ?_
  change _ = MvPolynomial.aeval _ q
  congr 2
  funext i
  rw [coord_refl, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]; rfl

theorem clin_refl (s : Fin n → Bool) (a : Fin n → ℝ) (x : Cube n) :
    clin a (refl s x) = clin (fun i => (if s i then -1 else 1) * a i) x := by
  unfold clin lin
  exact sum_congr rfl fun i _ => by rw [coord_refl]; ring

/-- A unit vector with small coordinates has many of them. -/
theorem dim_large {τ : ℝ} (a : Fin n → ℝ) (h1 : ∑ i, a i ^ 2 = 1)
    (h : ∀ i, |a i| ≤ τ) : 1 ≤ n * τ ^ 2 := by
  rw [← h1]
  refine (sum_le_card_nsmul univ _ (τ ^ 2) fun i _ => ?_).trans (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem oneDim_of_seq (d : ℕ) (H : OneDimSeq d) : OneDim d := by
  intro h hh hd ε hε
  by_contra hno
  push Not at hno
  have hpos : ∀ v : ℕ, (0 : ℝ) < 1 / (v + 1) := fun v => by positivity
  choose t a q h1 hreg hq hclose hbad using fun v : ℕ => hno (1 / (v + 1)) (hpos v)
  let s : ∀ v, Fin (t v) → Bool := fun v i => decide (a v i < 0)
  have habs : ∀ v i, (if s v i then (-1 : ℝ) else 1) * a v i = |a v i| := fun v i => by
    by_cases hn : a v i < 0
    · simp [s, hn, abs_of_neg hn]
    · simp [s, hn, abs_of_nonneg (not_lt.1 hn)]
  have hlim : Tendsto (fun v : ℕ => (1 : ℝ) / (v + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (fun v => ?_) tendsto_id
    have h2 := dim_large (a v) (h1 v) (hreg v)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at h2
    have h3 : (v : ℝ) ≤ t v := by nlinarith [(Nat.cast_nonneg v : (0:ℝ) ≤ v)]
    exact_mod_cast h3
  have hE : ∀ v, 𝔼 x, (MvPolynomial.eval (coord x) (reflP (s v) (q v)) -
      h.eval (clin (fun i => |a v i|) x)) ^ 2 =
      𝔼 x, (MvPolynomial.eval (coord x) (q v) - h.eval (clin (a v) x)) ^ 2 := fun v => by
    rw [← expect_refl (s v) fun x =>
      (MvPolynomial.eval (coord x) (q v) - h.eval (clin (a v) x)) ^ 2]
    simp only [eval_reflP, clin_refl, habs]
  have hfin := H h hh hd t (fun v i => |a v i|) (fun v => reflP (s v) (q v)) ht
    (fun v i => abs_nonneg _) (fun v => by simp_rw [sq_abs]; exact h1 v)
    (fun τ hτ => (hlim.eventually (gt_mem_nhds hτ)).mono fun v hv i => (hreg v i).trans hv.le)
    (fun v => (reflP_degree _ _).trans (hq v))
    (squeeze_zero (fun v => expect_nonneg fun _ _ => sq_nonneg _)
      (fun v => by rw [hE]; exact hclose v) hlim) ε hε
  obtain ⟨v, hv⟩ := hfin.exists
  refine (hbad v).not_ge (le_trans (le_of_eq ?_) hv)
  rw [← as_refl (s v)]
  congr 1
  funext x
  simp only [threshold, eval_reflP]

#print axioms oneDim_of_seq
end
end Sharp
