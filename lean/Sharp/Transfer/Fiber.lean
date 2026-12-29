import Sharp.Transfer.OneStep
import Sharp.Transfer.Spec
import Sharp.Arc.ScoreBasic

/-! The two coefficient directions H and K have the same Gaussian norm and
are orthogonal. This is the part of the comparison in which this geometry
is used. -/
namespace Sharp.Transfer
open MeasureTheory ProbabilityTheory MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] {d : ℕ}

lemma gsq_axis {H K : MvPolynomial ι ℝ} (h : gsq H = gsq K) (h0 : ip H K = 0)
    {a b : ℝ} (hab : a^2 + b^2 = 1) : gsq (a • H + b • K) = gsq H := by
  classical
  have hk : ip K K = ip H H := by rw [← gsq_eq, ← gsq_eq, h]
  rw [gsq_eq, gsq_eq, ip_add, ip_smul, ip_smul, ip_comm H, ip_comm K,
    ip_add, ip_add, ip_smul, ip_smul, ip_smul, ip_smul, ip_comm K H, h0, hk]
  linear_combination ip H H * hab

omit [Fintype ι] in
lemma deg_shift {P Q : MvPolynomial ι ℝ} (hp : P.totalDegree ≤ d)
    (hq : Q.totalDegree ≤ d) (c : ℝ) : (P + c • Q).totalDegree ≤ d :=
  (totalDegree_add _ _).trans (max_le hp ((totalDegree_smul_le _ _).trans hq))

theorem fiber (F : SliceTest) (L : ℝ) (hL : 0 ≤ L)
    (line : ∀ P H : MvPolynomial ι ℝ, P.totalDegree ≤ d → H.totalDegree ≤ d →
      Test (fun t => F (P + t • H)) (L * gnorm H ^ 3))
    (U H K : MvPolynomial ι ℝ) (hu : U.totalDegree ≤ d) (hh : H.totalDegree ≤ d)
    (hk : K.totalDegree ≤ d) (hen : gsq H = gsq K) (horth : ip H K = 0)
    (he : ∀ x y : ℝ, F (U + x • H + (-y) • K) = F (U + x • H + y • K))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 = 1) :
    |a^2 * ((F (U+H) + F (U-H))/2) + b^2 * F (U+K) -
      ∫ t, F (U + (a*t) • H + b • K) ∂gaussianReal 0 1| ≤ 39 * (L * gnorm H ^ 3) := by
  let G (x y : ℝ) := F (U + x • H + y • K)
  let M := L * gnorm H ^ 3
  have hp : 0 ≤ M := mul_nonneg hL (pow_nonneg (gnorm_nonneg H) _)
  have hx (y : ℝ) : Test (fun x => G x y) M := by
    have e : (fun x => G x y) = fun x : ℝ => F (U + y • K + x • H) := by
      funext x
      unfold G
      rw [add_right_comm]
    rw [e]
    exact line _ H (deg_shift hu hk y) hh
  have hy (x : ℝ) : Test (G x) M := by
    have hnorm : gnorm K = gnorm H := congrArg Real.sqrt hen.symm
    have hy' := line (U+x • H) K (deg_shift hu hh x) hk
    rw [hnorm] at hy'
    exact hy'
  have hd : Test (fun t => G (a*t) (b*t)) M := by
    have e : (fun t => G (a*t) (b*t)) = fun t : ℝ => F (U + t • (a • H + b • K)) := by
      funext t
      unfold G
      rw [smul_add, smul_smul, smul_smul, mul_comm t a, mul_comm t b, add_assoc]
    have hdeg := deg_shift ((totalDegree_smul_le a H).trans hh) hk b
    have hnorm : gnorm (a • H + b • K) = gnorm H :=
      congrArg Real.sqrt (gsq_axis hen horth hab)
    rw [e, show M = L * gnorm (a • H + b • K)^3 by rw [hnorm]]
    exact line _ _ hu hdeg
  simpa only [G, M, one_smul, zero_smul, add_zero, neg_smul, sub_eq_add_neg] using
    Corner.one_coordinate G ha hb hab hp he hx hy hd

end
end Sharp.Transfer
