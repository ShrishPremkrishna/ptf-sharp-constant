import Sharp.Multiplicity.Main
import Sharp.Multiplicity.Inputs
import Sharp.Lower.FirstCorr
import Sharp.Lower.WindowAway

/-! The one-dimensional upper bound in the sequence form used by OneDim. -/
namespace Sharp
open Multiplicity

theorem one_dim_seq (d : ℕ) (hd : 1 ≤ d) : OneDimSeq d :=
  one_dim_seq_of away first_correlation bin_bounds d hd

#print axioms one_dim_seq
end Sharp
