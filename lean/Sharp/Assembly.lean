import Sharp.Lower.OneDimSeq
import Sharp.Lower.PlanarMean
import Sharp.Lower.TreeBound
import Sharp.Lower.RegularUpper
import Sharp.Lower.UpperMain

/-! The four inputs to the final assembly are discharged in Sharp.Result. -/
namespace Sharp

theorem sharp_of_components
    (seq : ∀ d : ℕ, 1 ≤ d → OneDimSeq d)
    (scale : Mesh.ScaleSelection)
    (transfer : SmoothTransfer)
    (influences : SliceInfluences)
    (d : ℕ) : SharpBound d := by
  rcases Nat.eq_zero_or_pos d with he|hd
  · subst d
    exact sharp_zero
  have one := oneDim_of_seq d (seq d hd)
  have planar := planar_uniform_of_oneDim d hd one
  have regular := regular_upper_of hd scale transfer influences planar
  exact sharp_of_upper (upper_of_regular hd tree_bound regular)

#print axioms sharp_of_components

end Sharp
