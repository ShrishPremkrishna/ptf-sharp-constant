import Sharp.Multiplicity.Induction
import Sharp.Lower.ClassSeq

/-! Discharge both class estimates using the uniform bounds from §§3.3–4. -/
namespace Sharp.Multiplicity

theorem bin_bounds : BinBounds := by
  intro n d h a q ha
  exact ⟨low_bound ha, match_bound ha⟩

#print axioms bin_bounds
end Sharp.Multiplicity
