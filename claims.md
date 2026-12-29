# From the paper to the Lean statements

The paper and the Lean source both state the main result in two equivalent forms. Each row names the declaration for a statement or a step in its proof. Rows marked “proof” describe the route to a numbered claim, not an additional theorem. On December 29, 2026 a clean build of all 175 modules and the imported dependency passed with Lean 4.33.1. The declarations named here depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

Names are relative to the `Sharp` namespace unless an external namespace is given. The links in the File column point into the accompanying [Lean source](lean/). Section and lemma numbers are those of the paper. [Sharp.lean](lean/Sharp.lean) is the build target. The name check in this directory reads source files and does not compile Lean.

## The result, conventions and external input

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| Theorem | For each natural degree, the two eventual inequalities and the normalized supremum limit. Both implications between the formulations and the degree-zero case are included. | [Result](lean/Sharp/Result.lean), [Supremum](lean/Sharp/Supremum.lean), [Finish](lean/Sharp/Finish.lean) | `sharp`, `sharp_limit`, `limit_of_sharp`, `sharp_of_limit`, `peak`, `peak_zero`, `sharp_zero`, `sensitivities`, `sensitivities_nonempty`, `sensitivities_bounded` |
| Target definition | The quantifiers, real coefficient domain and degree cap, including $d=0$. This row names a proposition. | [Statement](lean/Sharp/Statement.lean) | `SharpBound` |
| Cube and signs | Sign-valued vertices, coordinate flip, positive ties, threshold of an arbitrary real polynomial, indicator of disagreement, subset cost and total influence. | [Statement](lean/Sharp/Statement.lean) | `Cube`, `coord`, `flip`, `sgn`, `threshold`, `changes`, `influence`, `cost`, `AS` |
| Input A | For $n,d\ge1$ the bound $5d\sqrt n/\sqrt{2\pi}$ is supplied by the Apache-2.0 dependency [Lebedev](https://github.com/NLebedev/ptf-sensitivity/tree/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074). The conversion to expectations and the extension to dimension zero are internal. | [Submission (external)](https://github.com/NLebedev/ptf-sensitivity/blob/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074/Submission.lean), [Coarse](lean/Sharp/Coarse.lean) | `GradingGap.polynomial_five`, `as_eq`, `coarseConstant`, `coarse` |
| Introduction | The average sensitivity is the number of cut edges divided by $2^{n-1}$ for $n\ge1$. The exact cost at the central boundaries is indexed at 8.3. | [CutEdges](lean/Sharp/CutEdges.lean) | `as_eq_cut_edges` |
| Overview | For $n=2(m+1)$ the quadratic example changes at both central boundaries. Its normalization differs from the square by $1/n$. The rest of the overview summarizes Sections 2–8. | [Lower/Quadratic](lean/Sharp/Lower/Quadratic.lean) | `quadratic_witness`, `quadratic_boundaries`, `quadratic_distance` |

## 1. Elementary estimates

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 1.1 | Expansion with $q_J=\mathbb E[q\,x_J]$, Parseval, variance and support at degree at most $d$ on the cube. | [Fourier](lean/Sharp/Fourier.lean), [Degree](lean/Sharp/Degree.lean) | `coeff`, `expansion`, `parseval`, `variance_fourier`, `HasDegree.coeff_zero` |
| 1.1 | Squared derivative norms, their sum and its bounds. Mean variance and coordinate energy under restriction. | [Influence](lean/Sharp/Influence.lean), [Projection](lean/Sharp/Projection.lean) | `energy_fourier`, `sum_energy_eq`, `HasDegree.sum_energy_le`, `variance_le_sum_energy`, `expect_energy_slice`, `expect_variance_slice` |
| 1.1 | The norm, mean, variance and coordinate energies of a multilinear polynomial agree for signs and standard Gaussians. | [Transfer/Cube](lean/Sharp/Transfer/Cube.lean) | `Transfer.second_eq`, `Transfer.mean_eq`, `Transfer.variance_eq_gvar`, `Transfer.energy_eq` |
| 1.2 | Fourth moments with factor $9^D$ for sign inputs alone and for Gaussian inputs alone. The lower tail is the cross-multiplied second-moment bound. | [Fourth](lean/Sharp/Fourth.lean), [Lower/GaussFourth](lean/Sharp/Lower/GaussFourth.lean), [Lower/Fourth](lean/Sharp/Lower/Fourth.lean) | `sign_fourth`, `gauss_fourth_moment`, `lower_tail` |
| 1.2 | Multilinear inputs mixing independent signs and standard Gaussians. Select the coefficients $(0,1)$ or $(1,0)$ in each coordinate of the blend. The squared norm agrees with the Gaussian norm squared and the fourth-moment factor is $9^D 9^D=81^D$. | [Transfer/Blend](lean/Sharp/Transfer/Blend.lean) | `Transfer.blend_second`, `Transfer.blend_fourth` |
| 1.3 | Interpolation at $2m+1$ separated nodes with factor $(2m+1)(\pi/(2s))^{2m}$, and a point of large norm in a set of positive measure. | [Arc/Interp](lean/Sharp/Arc/Interp.lean) | `arc_interp`, `exists_large_on_subset` |
| 1.4 | Gaussian small-value estimate with exponent $1/(2D)$. | [Arc/Small](lean/Sharp/Arc/Small.lean) | `gauss_small_values` |
| 1.5 | The Gaussian pair is rotation invariant. The probability of a zero on a nonidentically zero arc and the endpoint disagreement probability are each at most $D\theta/\pi$. | [Arc/Rotation](lean/Sharp/Arc/Rotation.lean), [Arc/Subst](lean/Sharp/Arc/Subst.lean) | `rotation_hit`, `rotation_disagree`, `measurePreserving_rot_gauss` |
| 1.6 | Hermite recurrence, orthogonal expansion, gradient energies and the noise operator. | [Lower/HermiteStatements](lean/Sharp/Lower/HermiteStatements.lean), [Lower/HermiteLevels](lean/Sharp/Lower/HermiteLevels.lean), [Lower/HermiteGradient](lean/Sharp/Lower/HermiteGradient.lean), [Lower/HermiteSubst](lean/Sharp/Lower/HermiteSubst.lean) | `He`, `hermite_ortho`, `hermite_expand`, `hermite_norm`, `hermite_gradient`, `hermite_noise` |

## 2. Restrictions

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 2.1 | Average costs over fixed and random free sets. The binomial weight is expressed by a finite average over subset sizes. | [Slicing](lean/Sharp/Slicing.lean), [Mask](lean/Sharp/Mask.lean) | `expect_influence_slice`, `expect_cost_slice`, `weighted_slicing`, `mask_slicing`, `normalized_slicing` |
| 2.1 | Input A on a subset of coordinates. | [Subset](lean/Sharp/Subset.lean) | `HasDegree.cost_le` |
| 2.2 | $M^2\operatorname{AS}\le L_d V\sqrt m$ and the inverse-square ratio estimate. Both use $128d^2$ blocks and $L_d=8A_d\sqrt{128d^2}$. | [Blocks](lean/Sharp/Blocks.lean), [Dominance](lean/Sharp/Dominance.lean) | `balanced_blocks`, `sum_block_variance`, `sum_block_mean_error`, `mean_sq_as`, `large_mean_bound` |
| 2.3 | The cost after $N$ rounds is bounded by $NL+G+(1-p)^N A$ on the original cube. Both proofs use $p=1/(32\cdot9^d)$. The predicate for a good restriction cross-multiplies the mean and variance test. | [Lower/TreeStatements](lean/Sharp/Lower/TreeStatements.lean), [Lower/TreeRound](lean/Sharp/Lower/TreeRound.lean), [Lower/TreeBound](lean/Sharp/Lower/TreeBound.lean) | `Good`, `TreeBound`, `tree_round`, `as_split`, `tree_bound` |

## 3. Multiplicity on the cube

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 3.1 | Bounds and convergence for the moments of a linear form. | [Lower/Moments](lean/Sharp/Lower/Moments.lean) | `cube_moments`, `moment_limit` |
| 3.1 | Uniform interval probabilities and signed correlations for arbitrary subsets. The formal correlation is uniform in the threshold as well. | [Lower/Interval](lean/Sharp/Lower/Interval.lean), [Lower/Correlation](lean/Sharp/Lower/Correlation.lean) | `interval_limit`, `correlation_limit` |
| 3.2 | Edge bound for an arbitrary sign field and the swap bound, including zero slopes. | [Edge](lean/Sharp/Edge.lean), [Exchange](lean/Sharp/Exchange.lean) | `edge_bound`, `mismatch_self`, `mismatch_exchange` |
| 3.3 | Cost on restrictions whose centers avoid the roots. | [Lower/NearRoots](lean/Sharp/Lower/NearRoots.lean) | `away_cost` |
| 3.3 | Finite mixtures under the uniform small-interval estimate at the real parts of all complex roots. The displayed limit follows from the finite bound with the width held fixed. | [Lower/NearRoots](lean/Sharp/Lower/NearRoots.lean), [Lower/ClassSeq](lean/Sharp/Lower/ClassSeq.lean) | `spread_cost`, `Multiplicity.low_bound` |
| 3.4 | Average mismatch cost in a weight class, with an unmatched bit allowed. | [Lower/ClassMismatch](lean/Sharp/Lower/ClassMismatch.lean), [Lower/ClassSeq](lean/Sharp/Lower/ClassSeq.lean) | `class_mismatch_le`, `class_bound`, `Multiplicity.match_bound` |
| 3.5 | At fixed retention probability $\kappa$, the normalized away cost has limsup at most $C_{d,h,\rho}\sqrt\kappa$. The formal bound holds eventually with every positive slack. | [Lower/WindowAway](lean/Sharp/Lower/WindowAway.lean), [Lower/FixedWindow](lean/Sharp/Lower/FixedWindow.lean) | `away_core`, `away_fixed`, `away` |
| 3.5 | At fixed $\kappa$ the correlation error has limsup at most $4\sqrt\kappa/\rho^2$, equivalently an eventual estimate with every positive slack. | [Lower/WindowCorr](lean/Sharp/Lower/WindowCorr.lean), [Lower/FirstCorr](lean/Sharp/Lower/FirstCorr.lean), [Lower/FixedWindow](lean/Sharp/Lower/FixedWindow.lean) | `corr_core`, `window_correlation`, `correlation_fixed`, `first_correlation` |
| 3.6 | Local cost with factor $2j\phi(r)$ by induction on multiplicity, for varying subsets. | [Corollaries](lean/Sharp/Corollaries.lean), [Multiplicity/Induction](lean/Sharp/Multiplicity/Induction.lean), [Multiplicity/Inputs](lean/Sharp/Multiplicity/Inputs.lean) | `multiplicity_bound`, `Multiplicity.local_induction`, `Multiplicity.bin_bounds` |
| 3.7 | Sequences approximating a fixed nonzero polynomial $h$ of one linear form, with nonnegative weights after reflection. | [Multiplicity/Main](lean/Sharp/Multiplicity/Main.lean), [Multiplicity/Complete](lean/Sharp/Multiplicity/Complete.lean) | `Multiplicity.one_dim_seq_of`, `one_dim_seq` |
| 3.7 | The fixed-$h$ uniform bound for arbitrary unit directions, after undoing the reflection. Applying it with each positive tolerance gives the sequence bound. | [Corollaries](lean/Sharp/Corollaries.lean), [Lower/OneDimSeq](lean/Sharp/Lower/OneDimSeq.lean) | `one_dim`, `oneDim_of_seq` |

## 4. Gaussian scale selection

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 4.1 | Bounded ratio with probability at most $C_d k\sqrt\eta$. The formal version uses nonzero variance and a cross-multiplied comparison. Constants have infinite ratio in the paper. | [Lower/BoundedRatio](lean/Sharp/Lower/BoundedRatio.lean) | `bounded_ratio` |
| 4.2 | Existence of a unit eigenvector, a polynomial of one variable, the eigenvalue lower bound and coordinate bound, and the squared approximation error. | [Lower/Direction](lean/Sharp/Lower/Direction.lean) | `one_direction` |
| 4.3 | Nonplanarity probability bounded by $C_d F(\arccos(1-\eta))/\delta^2$. Both arguments allow $C_d=4\cdot81^d$. | [Lower/TwoGradients](lean/Sharp/Lower/TwoGradients.lean) | `two_gradients` |
| 4.4 | The half-arc grid has an odd number $L=2l+1$ of pairs. Its expected count is $L F(t/2)$ and the probability of a positive count is at most $mt/(\pi p(\rho))$. The two Gaussian rectangles have equal mass by symmetry. | [Mesh/Separation](lean/Sharp/Mesh/Separation.lean), [Mesh/Finite](lean/Sharp/Mesh/Finite.lean), [Mesh/Average](lean/Sharp/Mesh/Average.lean), [Mesh/Rare](lean/Sharp/Mesh/Rare.lean) | `Mesh.separation_lower`, `Mesh.path_of_bad`, `Mesh.mean_card_bad`, `Mesh.mean_singlePath`, `Mesh.rectProb`, `Mesh.smallRect_eq`, `Mesh.prob_bad` |
| 4.5 | Two transverse mesh nodes and a lower bound for the expected excess of the product sign count. | [Mesh/Grid](lean/Sharp/Mesh/Grid.lean), [Mesh/Excess](lean/Sharp/Mesh/Excess.lean), [Mesh/Finite](lean/Sharp/Mesh/Finite.lean) | `Mesh.grid_detect`, `Mesh.mesh_probability`, `Mesh.excess_of_many` |
| 4.5 | Finite-grid inequality for $L=2l+1$ and nonnegative rate increment. The scale ratio is $B=2(2m+1)$, independent of $L$. | [Mesh/Finite](lean/Sharp/Mesh/Finite.lean), [Mesh/Average](lean/Sharp/Mesh/Average.lean), [Mesh/Planarity](lean/Sharp/Mesh/Planarity.lean) | `Mesh.pairExcess_nonneg`, `Mesh.finite_count`, `Mesh.mean_pairExcess`, `Mesh.finite_grid` |
| 4.6 | Uniform positive lower endpoint and existence of a suitable scale for each polynomial. | [Mesh/Scale](lean/Sharp/Mesh/Scale.lean), [Mesh/Planarity](lean/Sharp/Mesh/Planarity.lean) | `Mesh.uniform_scale`, `Mesh.scale_selection` |

## 5. Counting displaced roots

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 5.1 | Positive rescaling of the rate and score. | [Arc/ScoreBasic](lean/Sharp/Arc/ScoreBasic.lean) | `score_smul` |
| 5.1 | Complex substitution, two-sided squared norm bounds, loss from the smooth minorant and monotonicity of the unsmoothed rate under halving. | [Arc/Loss](lean/Sharp/Arc/Loss.lean) | `cval_norm`, `score_loss`, `rate_half` |
| 5.2 | Gaussian slice comparison for the rate and score, with factor $\alpha d\phi_0\sqrt\eta$. | [Arc/SliceRate](lean/Sharp/Arc/SliceRate.lean) | `rate_slice`, `score_slice` |
| 5.3 | Displacing the argument exposes the real roots counted with multiplicity, with expected weighted loss at most $C_d\sqrt\beta$. | [Arc/Displace](lean/Sharp/Arc/Displace.lean) | `displacement_pointwise`, `displacement` |
| 5.4 | Scalar crossing limit and its integral after complex displacement on a unit direction. | [Arc/Crossing](lean/Sharp/Arc/Crossing.lean), [Arc/RateLine](lean/Sharp/Arc/RateLine.lean) | `crossing_limit`, `rate_limit` |

## 6. Uniform planar bound

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 6.1 | The squared cube error is at most twice the squared Gaussian error plus $K_d\tau^2\,\mathbb E h(G)^2$. The direction is a unit vector with every coordinate of magnitude at most $\tau$. | [Lower/Ridge](lean/Sharp/Lower/Ridge.lean), [Lower/Moments](lean/Sharp/Lower/Moments.lean), [Lower/Multilinear](lean/Sharp/Lower/Multilinear.lean) | `RidgeTransfer`, `ridge_transfer`, `moment_gap`, `proj_loss`, `proj_contract` |
| 6.2 | Uniform planar control for shifts satisfying the root-count estimate with error $\xi$. The displacement bound supplies such shifts. | [Corollaries](lean/Sharp/Corollaries.lean), [Arc/Displace](lean/Sharp/Arc/Displace.lean) | `planar_uniform_final`, `displacement` |
| 6.2 | Proof. The planar estimate uses the bound in one direction and the large-mean estimate. | [Lower/PlanarMean](lean/Sharp/Lower/PlanarMean.lean), [Assembly](lean/Sharp/Assembly.lean) | `planar_uniform_of_oneDim`, `sharp_of_components` |

## 7. Comparing slices

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 7.3 | Proof. Replacement for the four tests. Lean uses cubic remainders along lines. The paper expands in the coefficient vector. | [Transfer/Smooth](lean/Sharp/Transfer/Smooth.lean) | `smooth_transfer` |
| 7.3 | Proof. Expected sum of squared slice influences. | [Transfer/Influences](lean/Sharp/Transfer/Influences.lean) | `slice_influences` |
| 7.3 | Proof. Both routes give the five bounds below. The formal tests use $\lVert x\rVert^2+a$ in the normalization. The score cutoff has width $\ell/\sqrt2$ and is bounded by the unsmoothed crossing rate. | [Arc/Tests](lean/Sharp/Arc/Tests.lean), [Lower/TestsCheck](lean/Sharp/Lower/TestsCheck.lean) | `testNorm`, `testRatio`, `testPlanar`, `testScore`, `testNorm_admissible`, `testRatio_admissible`, `testPlanar_admissible`, `testScore_admissible` |
| 7.3 | Proof. Event comparisons, reflection symmetry and bounds for the tests used by the formal argument. | [Lower/TestsEvents](lean/Sharp/Lower/TestsEvents.lean), [Lower/TestsReflect](lean/Sharp/Lower/TestsReflect.lean) | `testNorm_events`, `testRatio_events`, `testPlanar_events`, `testScore_events`, `test_reflect`, `test_bound` |
| 7.3 | Bounds for small norm, bounded ratio, nonplanarity, large influence and the mean score, in display order. | [Corollaries](lean/Sharp/Corollaries.lean) | `small_norm`, `small_ratio`, `not_planar`, `large_influence`, `score_bound` |
| 7.3 | Proof. Use of the comparison and the slice influence bound in the five estimates. | [Lower/Discard](lean/Sharp/Lower/Discard.lean) | `small_norm_of`, `small_ratio_of`, `not_planar_of`, `large_influence_of`, `score_bound_of` |

## 8. Assembly

| Paper | Claim or comparison | File | Lean |
|---|---|---|---|
| 8.1 | The uniform upper bound for all sufficiently large dimensions at fixed $d,e$ and for the chosen influence tolerance. | [Corollaries](lean/Sharp/Corollaries.lean) | `regular_upper` |
| 8.1 | Proof. Scale selection, the two transfer estimates and uniform planar control are combined in the assembly. | [Lower/RegularUpper](lean/Sharp/Lower/RegularUpper.lean), [Assembly](lean/Sharp/Assembly.lean) | `regular_upper_of`, `sharp_of_components` |
| 8.2 | The eventual upper bound for every polynomial at fixed positive degree and positive tolerance. | [Corollaries](lean/Sharp/Corollaries.lean) | `upper_bound` |
| 8.2 | Proof. Apply the cost recurrence with the regular bound. The degree-zero assertion of the theorem is handled separately. | [Lower/UpperMain](lean/Sharp/Lower/UpperMain.lean), [Finish](lean/Sharp/Finish.lean) | `upper_of_regular`, `sharp_zero` |
| 8.3 | The exact cost at $d$ central boundaries, also used in the introduction. The binomial sum holds for $n\ge d\ge1$. | [Lower/Symmetric](lean/Sharp/Lower/Symmetric.lean) | `changes_layer`, `as_witness_eq`, `as_witness_binomial`, `as_witness_central` |
| 8.3 | The contribution of each shifted central boundary divided by $\sqrt n$ tends to $\sqrt{2/\pi}$. The central witness has normalized limit $d\sqrt{2/\pi}$, giving the eventual lower bound. | [Lower/Central](lean/Sharp/Lower/Central.lean), [Lower/CentralWitness](lean/Sharp/Lower/CentralWitness.lean), [Lower/Main](lean/Sharp/Lower/Main.lean) | `central_tendsto`, `central_boundary_tendsto`, `central_witness_tendsto`, `lower_bound` |

## Comparisons with the literature

These are citations in the paper. Only Input A is a mathematical dependency of the proof. The external theorem numbers for the two Kane papers and the derivative-sign argument refer to the linked arXiv versions.

| Claim | Source |
|---|---|
| Linear maximum, symmetric proposal and examples above the finite symmetric value | O'Neil, Gotsman–Linial and Chapman, Theorem 1.1 |
| Proposed comparison with the linear maximum | Chapman, Conjecture 4.1 |
| Odd quadratic examples and the upper bound in terms of chromatic number | Kim–Maldonado–Wellens, Theorems 1.1–1.2 and Corollary 2.10 |
| Quadratic thresholds invariant under permutations of a block of all but three coordinates in even dimensions | Wu–Peng |
| Gaussian noise sensitivity and surface area, earlier cube bound | Kane, Theorems 1–2 (2009) and Theorem 2 (2012) |
| Influence of the nonzero indicator | Grebennikov, Theorem 1.7 |
| Coarse estimates | OpenAI, Theorem 1, Lebedev, Theorem 1.1(1.2), the two Lagdive–Aglave–Damre preprints, Xu, Niedbala Giraudin and Petersen |
| Fourth moments and small values | Bonami–Beckner and Paley–Zygmund arguments in 1.2, Carbery–Wright, Theorem 8 |
| Restriction and transfer methods | Diakonikolas–Raghavendra–Servedio–Tan, Sections 5–6, Diakonikolas–Servedio–Tan–Wan, Section 3, Harsha–Klivans–Meka, Section 5, Mossel–O'Donnell–Oleszkiewicz |

The Apache-2.0 dependency is [Nikita Lebedev’s development](https://github.com/NLebedev/ptf-sensitivity/tree/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074). It adapts [Max Petersen’s source](https://github.com/mvp593/math/tree/55f332d62d249f4d39a25bc1ff1b1bef1b9c608b). See the [license](lean/third_party/ptf-sensitivity/LICENSE) and [notice](lean/third_party/ptf-sensitivity/NOTICE) for the full credits.
