import Sharp.Coarse
import Sharp.Restriction

namespace Sharp
open Finset
open scoped BigOperators
noncomputable section
variable {n d : ℕ}

lemma coarseConstant_ge_one (hd : 1 ≤ d) : 1 ≤ coarseConstant d := by
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hu : Real.sqrt (2*Real.pi) ≤ 5 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [Real.pi_lt_four]
  unfold coarseConstant
  apply (one_le_div hp).mpr hu |>.trans
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)

theorem HasDegree.as_le {q : Cube n → ℝ} (hq : HasDegree d q) (hd : 1 ≤ d) :
    AS (signFn q) ≤ coarseConstant d * Real.sqrt n := by
  obtain ⟨p, hp, he⟩ := hq
  have h : signFn q = threshold p := by funext x; simp [signFn, threshold, he]
  rw [h]
  exact coarse hd p hp

theorem HasDegree.cost_le {q : Cube n → ℝ} (hq : HasDegree d q) (hd : 1 ≤ d)
    (S : Finset (Fin n)) : cost S (signFn q) ≤ coarseConstant d * Real.sqrt S.card := by
  have h := expect_le (s := (univ : Finset (Cube n))) univ_nonempty
    (fun z _ => (hq.restrict S z).as_le hd)
  have he (z : Cube n) : signFn (Sharp.restrict S z q) = Sharp.restrict S z (signFn q) := rfl
  simpa only [he, as_restrict, expect_cost_slice, inter_self] using h

end
end Sharp
