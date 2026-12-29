import Sharp.Assembly
import Sharp.Multiplicity.Complete
import Sharp.Transfer.Smooth
import Sharp.Mesh.Planarity
import Sharp.Supremum

/-! Fixed-degree Gotsman–Linial leading constant. All input bounds are
theorems in the imported development, including the coarse estimate. -/
namespace Sharp
open Filter Topology

/-- Uniform upper bound and matching witnesses for all fixed degrees. -/
theorem sharp (d : ℕ) : SharpBound d :=
  sharp_of_components one_dim_seq Mesh.scale_selection smooth_transfer slice_influences d

/-- The normalized supremum of average sensitivity tends to d √(2/π). -/
theorem sharp_limit (d : ℕ) :
    Tendsto (fun n : ℕ => peak d n / Real.sqrt n) atTop
      (𝓝 (d * Real.sqrt (2 / Real.pi))) :=
  limit_of_sharp (sharp d)

#print axioms sharp
#print axioms sharp_limit
end Sharp
