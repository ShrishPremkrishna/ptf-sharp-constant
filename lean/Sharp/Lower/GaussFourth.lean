import Sharp.Fourth
import Sharp.Lower.Fourth

/-! The Gaussian fourth moment bound, from the sign version. -/
namespace Sharp
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `E Q⁴ ≤ 9^D (E Q²)²` for Gaussian polynomials of total degree at most `D`. -/
theorem gauss_fourth_moment : GaussFourth ι := gauss_fourth sign_fourth

#print axioms gauss_fourth_moment
end Sharp
