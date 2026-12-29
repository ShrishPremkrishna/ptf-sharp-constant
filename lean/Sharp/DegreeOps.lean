import Sharp.Degree
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Sharp
open Finset MvPolynomial
noncomputable section
variable {n d : ℕ} {q r : Cube n → ℝ}

theorem HasDegree.add (hq : HasDegree d q) (hr : HasDegree d r) :
    HasDegree d (fun x => q x + r x) := by
  obtain ⟨p,hp,ep⟩ := hq
  obtain ⟨s,hs,es⟩ := hr
  exact ⟨p+s, (totalDegree_add _ _).trans (max_le hp hs), fun x => by simp [ep, es]⟩

theorem HasDegree.scale (hq : HasDegree d q) (c : ℝ) :
    HasDegree d (fun x => c * q x) := by
  obtain ⟨p,hp,ep⟩ := hq
  exact ⟨c • p, (totalDegree_smul_le c p).trans hp, fun x => by simp [ep, smul_eval]⟩

theorem HasDegree.sub (hq : HasDegree d q) (hr : HasDegree d r) :
    HasDegree d (fun x => q x - r x) := by
  simpa [sub_eq_add_neg] using hq.add (hr.scale (-1))

theorem HasDegree.div (hq : HasDegree d q) (c : ℝ) :
    HasDegree d (fun x => q x / c) := by
  simpa only [div_eq_inv_mul] using hq.scale c⁻¹

theorem HasDegree.fix (hq : HasDegree d q) (i : Fin n) (v : Bool) :
    HasDegree d (fun x => q (Function.update x i v)) := by
  apply hq.substitute (fun x => Function.update x i v)
    (fun j => if j = i then C (if v then (1:ℝ) else -1) else X j)
  · intro j
    split <;> simp
  · intro x j
    by_cases hj : j = i
    · subst j
      simp [coord]
    · simp [coord, hj]

theorem HasDegree.slope (hq : HasDegree d q) (i : Fin n) :
    HasDegree d (Sharp.slope q i) :=
  ((hq.fix i true).sub (hq.fix i false)).div 2

theorem HasDegree.linear (a : Fin n → ℝ) :
    HasDegree 1 (fun x => ∑ i, a i * coord x i) := by
  refine ⟨∑ i, a i • X i, totalDegree_finsetSum_le (fun i _ => ?_), fun x => ?_⟩
  · exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
  · simp [map_sum, smul_eval]

theorem HasDegree.polynomial (hq : HasDegree 1 q) (h : Polynomial ℝ)
    (hh : h.natDegree ≤ d) : HasDegree d (fun x => h.eval (q x)) := by
  obtain ⟨p,hp,ep⟩ := hq
  refine ⟨∑ i ∈ range (h.natDegree+1), h.coeff i • p^i, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun i hi => (totalDegree_smul_le _ _).trans ?_
    apply (totalDegree_pow p i).trans
    apply (Nat.mul_le_mul_left i hp).trans
    rw [Nat.mul_one]
    exact (Nat.le_of_lt_succ (mem_range.mp hi)).trans hh
  · intro x
    simp [Polynomial.eval_eq_sum_range, ep, smul_eval, map_sum]

end
end Sharp
