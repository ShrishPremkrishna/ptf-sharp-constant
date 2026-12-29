import Sharp.Arc.Defs

/-! Algebra of trigonometric polynomials and restriction of polynomials to circles. -/
namespace Sharp
open Polynomial
noncomputable section

theorem norm_circle (u : ℝ) : ‖Complex.exp (Complex.I * u)‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal u

theorem IsTrig.mono {m m' : ℕ} {f : ℝ → ℝ} (h : IsTrig m f) (hm : m ≤ m') : IsTrig m' f := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨p * X ^ k, ?_, fun u => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    omega
  · rw [pow_add, ← mul_assoc, he, eval_mul, eval_pow, eval_X]

theorem isTrig_const (c : ℝ) : IsTrig 0 fun _ => c :=
  ⟨C (c : ℂ), by simp, fun u => by simp⟩

theorem IsTrig.add {m : ℕ} {f g : ℝ → ℝ} (hf : IsTrig m f) (hg : IsTrig m g) :
    IsTrig m fun u => f u + g u := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hf⟩ := hg
  refine ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun u => ?_⟩
  rw [eval_add, ← he, ← hf]
  push_cast
  ring

theorem IsTrig.mul {m k : ℕ} {f g : ℝ → ℝ} (hf : IsTrig m f) (hg : IsTrig k g) :
    IsTrig (m + k) fun u => f u * g u := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hf⟩ := hg
  refine ⟨p * q, natDegree_mul_le.trans (by omega), fun u => ?_⟩
  rw [eval_mul, ← he, ← hf]
  push_cast
  ring

theorem IsTrig.pow {m : ℕ} {f : ℝ → ℝ} (hf : IsTrig m f) (k : ℕ) :
    IsTrig (k * m) fun u => f u ^ k := by
  induction k with
  | zero => simpa using isTrig_const 1
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

theorem isTrig_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IsTrig m (f i)) : IsTrig m fun u => ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isTrig_const 0).mono (Nat.zero_le m)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isTrig_prod {ι : Type*} (s : Finset ι) (m : ι → ℕ) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IsTrig (m i) (f i)) :
    IsTrig (∑ i ∈ s, m i) fun u => ∏ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrig_const 1
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isTrig_wave (a b : ℝ) : IsTrig 1 fun u => a * Real.cos u + b * Real.sin u := by
  refine ⟨C ((a + Complex.I * b) / 2) + C ((a - Complex.I * b) / 2) * X ^ 2, ?_, fun u => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
  · have h1 : Complex.exp (Complex.I * u) = Real.cos u + Real.sin u * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      push_cast
      rfl
    have h2 : (Real.cos u : ℂ) ^ 2 + (Real.sin u : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq u
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, h1]
    push_cast at h2 ⊢
    linear_combination ((a + Complex.I * b) / 2) * h2 +
      (b * Complex.cos u * Complex.sin u - (a - Complex.I * b) / 2 * Complex.sin u ^ 2) *
        Complex.I_sq

theorem isTrig_restrict {ι : Type*} (P : MvPolynomial ι ℝ) (D : ℕ) (hP : P.totalDegree ≤ D)
    (p : (ι → ℝ) × (ι → ℝ)) : IsTrig D fun s => MvPolynomial.eval (rot s p).1 P := by
  simp only [MvPolynomial.eval_eq, rot]
  refine isTrig_sum _ _ fun e he => ?_
  have h := isTrig_prod e.support (fun i => e i * 1)
    (fun i u => (p.1 i * Real.cos u + p.2 i * Real.sin u) ^ e i)
    (fun i _ => (isTrig_wave (p.1 i) (p.2 i)).pow (e i))
  have h' := (isTrig_const (P.coeff e)).mul h
  refine h'.mono ?_
  have := (MvPolynomial.le_totalDegree he).trans hP
  simpa [Finsupp.sum] using this

theorem isTrigV_euclidean {n m : ℕ} (f : Fin n → ℝ → ℝ) (h : ∀ j, IsTrig m (f j)) :
    IsTrigV m fun u => (WithLp.toLp 2 fun j => f j u : EuclideanSpace ℝ (Fin n)) := by
  intro L
  have key : ∀ x : EuclideanSpace ℝ (Fin n),
      L x = ∑ j, L (EuclideanSpace.single j 1) * x j := by
    intro x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
    simp [map_sum, mul_comm]
  rw [show (fun u => L (WithLp.toLp 2 fun j => f j u)) = fun u =>
      ∑ j, L (EuclideanSpace.single j 1) * f j u from funext fun u => key _]
  refine isTrig_sum _ _ fun j _ => ?_
  simpa using (isTrig_const (L (EuclideanSpace.single j 1))).mul (h j)

theorem isTrigV_restrict {ι : Type*} {n : ℕ} (P : Fin n → MvPolynomial ι ℝ) (D : ℕ)
    (hP : ∀ j, (P j).totalDegree ≤ D) (p : (ι → ℝ) × (ι → ℝ)) :
    IsTrigV D fun s => (WithLp.toLp 2 fun j => MvPolynomial.eval (rot s p).1 (P j) :
      EuclideanSpace ℝ (Fin n)) :=
  isTrigV_euclidean _ fun j => isTrig_restrict (P j) D (hP j) p

theorem IsTrig.isTrigV {m : ℕ} {f : ℝ → ℝ} (h : IsTrig m f) : IsTrigV m f := by
  intro L
  have : ∀ x : ℝ, L x = L 1 * x := fun x => by
    rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
  rw [show (fun u => L (f u)) = fun u => L 1 * f u from funext fun u => this _]
  simpa using (isTrig_const (L 1)).mul h

theorem IsTrigV.comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : ℝ → E} (h : IsTrigV m f)
    (T : E →L[ℝ] F) : IsTrigV m fun u => T (f u) := fun L => h (L.comp T)

theorem IsTrigV.isTrig {m : ℕ} {f : ℝ → ℝ} (h : IsTrigV m f) : IsTrig m f :=
  h (ContinuousLinearMap.id ℝ ℝ)

theorem IsTrig.continuous {m : ℕ} {f : ℝ → ℝ} (h : IsTrig m f) : Continuous f := by
  obtain ⟨p, _, he⟩ := h
  have h1 : Continuous fun u : ℝ => Complex.exp (Complex.I * u) := by fun_prop
  have h2 : Continuous fun u : ℝ =>
      p.eval (Complex.exp (Complex.I * u)) / Complex.exp (Complex.I * u) ^ m :=
    (p.continuous.comp h1).div (h1.pow m) fun u => pow_ne_zero _ (Complex.exp_ne_zero _)
  have h3 : (fun u : ℝ => (f u : ℂ)) = fun u : ℝ =>
      p.eval (Complex.exp (Complex.I * u)) / Complex.exp (Complex.I * u) ^ m := by
    funext u
    rw [← he, mul_div_assoc, div_self (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  rw [← h3] at h2
  exact Complex.continuous_re.comp h2

theorem IsTrig.periodic {m : ℕ} {f : ℝ → ℝ} (h : IsTrig m f) :
    Function.Periodic f (2 * Real.pi) := by
  obtain ⟨p, _, he⟩ := h
  intro u
  have h1 : Complex.exp (Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * u) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have h2 := he (u + 2 * Real.pi)
  rw [h1, ← he u] at h2
  exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) h2

end
end Sharp
