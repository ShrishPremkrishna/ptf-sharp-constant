import Sharp.Lower.Planar
import Sharp.Dominance

/-! §6.2 with §2.2 filled in. Only §3.7 (`OneDim`) and the choice of `β` remain as inputs. -/
namespace Sharp
noncomputable section

theorem large_mean (d : ℕ) (hd : 1 ≤ d) : LargeMean d :=
  ⟨largeConstant d, largeConstant_nonneg hd, fun _ q hq =>
    mean_sq_as hd (q := fun x => MvPolynomial.eval (coord x) q) ⟨q, hq, fun _ => rfl⟩⟩

theorem planar_uniform_of_oneDim (d : ℕ) (hd : 1 ≤ d) (h : OneDim d) : PlanarUniform d :=
  planar_uniform d hd h (large_mean d hd)

#print axioms planar_uniform_of_oneDim
end
end Sharp
