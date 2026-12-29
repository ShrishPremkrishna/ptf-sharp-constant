import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Projective distance can be measured by the norm of a transverse projection.
The triangle inequality below avoids a choice of orientation and acos. -/
namespace Sharp.Mesh
open Submodule
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def transverse (z : E) : E →L[ℝ] E := (ℝ ∙ z)ᗮ.starProjection

lemma transverse_sq (x z : E) :
    ‖z‖ ^ 2 * ‖transverse z x‖ ^ 2 = ‖z‖ ^ 2 * ‖x‖ ^ 2 - ⟪z, x⟫_ℝ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h := norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ z)
  rw [starProjection_singleton, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  change ‖x‖^2 = (⟪z,x⟫_ℝ / ‖z‖^2)^2 * ‖z‖^2 + ‖(ℝ ∙ z)ᗮ.starProjection x‖^2 at h
  change ‖z‖ ^ 2 * ‖(ℝ ∙ z)ᗮ.starProjection x‖ ^ 2 = _
  rw [show ‖(ℝ ∙ z)ᗮ.starProjection x‖ ^ 2 =
    ‖x‖ ^ 2 - (⟪z, x⟫_ℝ / ‖z‖ ^ 2) ^ 2 * ‖z‖ ^ 2 by linarith]
  field_simp

lemma transverse_comm (x z : E) : ‖z‖ * ‖transverse z x‖ = ‖x‖ * ‖transverse x z‖ := by
  have h : (‖z‖ * ‖transverse z x‖)^2 = (‖x‖ * ‖transverse x z‖)^2 := by
    rw [mul_pow, mul_pow, transverse_sq, transverse_sq, real_inner_comm x z, mul_comm (‖z‖^2)]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h

lemma transverse_triangle (x y z : E) (hz : z ≠ 0) :
    ‖z‖ * ‖transverse y x‖ ≤ ‖x‖ * ‖transverse y z‖ + ‖z‖ * ‖transverse z x‖ := by
  have h := starProjection_add_starProjection_orthogonal (K := ℝ ∙ z) x
  rw [starProjection_singleton] at h
  change (⟪z,x⟫_ℝ / ‖z‖^2) • z + (ℝ ∙ z)ᗮ.starProjection x = x at h
  have hz' := norm_pos_iff.mpr hz
  have h₁ : ‖z‖ * |⟪z, x⟫_ℝ / ‖z‖^2| ≤ ‖x‖ := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖z‖), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ‖z‖ * (‖z‖ * ‖x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hz'.le
      _ = _ := by ring
  calc
    _ = ‖z‖ * ‖transverse y ((⟪z,x⟫_ℝ / ‖z‖^2) • z + transverse z x)‖ := by
      unfold transverse
      rw [h]
    _ ≤ ‖z‖ * (‖(⟪z,x⟫_ℝ / ‖z‖^2) • transverse y z‖ + ‖transverse y (transverse z x)‖) := by
      rw [map_add, map_smul]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hz'.le
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((ℝ ∙ y)ᗮ.norm_starProjection_apply_le _) hz'.le)

def far (r : ℝ) (z x : E) := 0 < ‖x‖ ∧ r * ‖x‖ ≤ ‖transverse z x‖

def badPair (δ : ℝ) (x y : E) := x ≠ 0 ∧ y ≠ 0 ∧
  (δ/2) * (‖x‖^2 * ‖y‖^2) ≤ ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2

lemma far_of_bad {x y z : E} {δ : ℝ} (hd : 0 < δ) (hz : z ≠ 0) (hb : badPair δ x y) :
    far (Real.sqrt (δ/2) / 2) z x ∨ far (Real.sqrt (δ/2) / 2) z y := by
  obtain ⟨hx, hy, h⟩ := hb
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have hz' := norm_pos_iff.mpr hz
  have hxy : Real.sqrt (δ/2) * ‖x‖ * ‖y‖ ≤ ‖y‖ * ‖transverse y x‖ := by
    rw [transverse_comm]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, transverse_sq]
    simpa only [mul_assoc] using h
  by_contra hn
  simp only [far, hx', hy', true_and, not_or, not_le] at hn
  have htri := transverse_triangle x y z hz
  have hs₁ := mul_lt_mul_of_pos_left hn.1 hy'
  have hs₂ := mul_lt_mul_of_pos_left hn.2 hx'
  have hmul := mul_le_mul_of_nonneg_left htri hy'.le
  rw [mul_add, ← mul_assoc ‖y‖ ‖x‖, mul_comm ‖y‖ ‖x‖, mul_assoc ‖x‖ ‖y‖,
    transverse_comm z y] at hmul
  nlinarith only [hmul, mul_lt_mul_of_pos_left (add_lt_add hs₁ hs₂) hz',
    mul_le_mul_of_nonneg_left hxy hz'.le]

end
end Sharp.Mesh
