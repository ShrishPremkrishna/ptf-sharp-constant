import Sharp.Corollaries
import Sharp.CutEdges
import Sharp.Lower.CentralWitness
import Sharp.Lower.Quadratic
import Sharp.Lower.FixedWindow
import Sharp.Lower.PlanarBeta
import Sharp.Mesh.Rare

/-! The main statements and axiom checks for the declarations in the paper's index. -/

#check Sharp.sharp
#check Sharp.sharp_limit

-- Main result and conventions
#print axioms Sharp.sharp
#print axioms Sharp.sharp_limit
#print axioms Sharp.limit_of_sharp
#print axioms Sharp.sharp_of_limit
#print axioms Sharp.peak
#print axioms Sharp.peak_zero
#print axioms Sharp.sharp_zero
#print axioms Sharp.sensitivities
#print axioms Sharp.sensitivities_nonempty
#print axioms Sharp.sensitivities_bounded
#print axioms Sharp.SharpBound
#print axioms Sharp.Cube
#print axioms Sharp.coord
#print axioms Sharp.flip
#print axioms Sharp.sgn
#print axioms Sharp.threshold
#print axioms Sharp.changes
#print axioms Sharp.influence
#print axioms Sharp.cost
#print axioms Sharp.AS
#print axioms GradingGap.polynomial_five
#print axioms Sharp.as_eq
#print axioms Sharp.coarseConstant
#print axioms Sharp.coarse
#print axioms Sharp.as_eq_cut_edges
#print axioms Sharp.quadratic_witness
#print axioms Sharp.quadratic_boundaries
#print axioms Sharp.quadratic_distance

-- 1. Elementary estimates
#print axioms Sharp.expansion
#print axioms Sharp.parseval
#print axioms Sharp.variance_fourier
#print axioms Sharp.HasDegree.coeff_zero
#print axioms Sharp.energy_fourier
#print axioms Sharp.sum_energy_eq
#print axioms Sharp.HasDegree.sum_energy_le
#print axioms Sharp.variance_le_sum_energy
#print axioms Sharp.expect_energy_slice
#print axioms Sharp.expect_variance_slice
#print axioms Sharp.Transfer.second_eq
#print axioms Sharp.Transfer.mean_eq
#print axioms Sharp.Transfer.variance_eq_gvar
#print axioms Sharp.Transfer.energy_eq
#print axioms Sharp.sign_fourth
#print axioms Sharp.gauss_fourth_moment
#print axioms Sharp.lower_tail
#print axioms Sharp.Transfer.blend_second
#print axioms Sharp.Transfer.blend_fourth
#print axioms Sharp.arc_interp
#print axioms Sharp.exists_large_on_subset
#print axioms Sharp.gauss_small_values
#print axioms Sharp.rotation_hit
#print axioms Sharp.rotation_disagree
#print axioms Sharp.hermite_ortho
#print axioms Sharp.hermite_expand
#print axioms Sharp.hermite_norm
#print axioms Sharp.hermite_gradient
#print axioms Sharp.hermite_noise
#print axioms Sharp.coeff
#print axioms Sharp.He
#print axioms Sharp.expansion_unique
#print axioms Sharp.measurePreserving_rot_gauss

-- 2. Restrictions
#print axioms Sharp.expect_influence_slice
#print axioms Sharp.expect_cost_slice
#print axioms Sharp.weighted_slicing
#print axioms Sharp.mask_slicing
#print axioms Sharp.normalized_slicing
#print axioms Sharp.HasDegree.cost_le
#print axioms Sharp.balanced_blocks
#print axioms Sharp.sum_block_variance
#print axioms Sharp.sum_block_mean_error
#print axioms Sharp.mean_sq_as
#print axioms Sharp.large_mean_bound
#print axioms Sharp.Good
#print axioms Sharp.TreeBound
#print axioms Sharp.tree_round
#print axioms Sharp.as_split
#print axioms Sharp.tree_bound

-- 3. Multiplicity on the cube
#print axioms Sharp.cube_moments
#print axioms Sharp.moment_limit
#print axioms Sharp.interval_limit
#print axioms Sharp.correlation_limit
#print axioms Sharp.edge_bound
#print axioms Sharp.mismatch_self
#print axioms Sharp.mismatch_exchange
#print axioms Sharp.away_cost
#print axioms Sharp.spread_cost
#print axioms Sharp.Multiplicity.low_bound
#print axioms Sharp.class_mismatch_le
#print axioms Sharp.class_bound
#print axioms Sharp.Multiplicity.match_bound
#print axioms Sharp.away_core
#print axioms Sharp.away_fixed
#print axioms Sharp.away
#print axioms Sharp.corr_core
#print axioms Sharp.window_correlation
#print axioms Sharp.correlation_fixed
#print axioms Sharp.first_correlation
#print axioms Sharp.Multiplicity.local_induction
#print axioms Sharp.Multiplicity.bin_bounds
#print axioms Sharp.Multiplicity.one_dim_seq_of
#print axioms Sharp.one_dim_seq
#print axioms Sharp.oneDim_of_seq
#print axioms Sharp.moment_gap
#print axioms Sharp.multiplicity_bound
#print axioms Sharp.one_dim

-- 4. Gaussian scale selection
#print axioms Sharp.bounded_ratio
#print axioms Sharp.one_direction
#print axioms Sharp.two_gradients
#print axioms Sharp.Mesh.separation_lower
#print axioms Sharp.Mesh.path_of_bad
#print axioms Sharp.Mesh.mean_card_bad
#print axioms Sharp.Mesh.mean_singlePath
#print axioms Sharp.Mesh.rectProb
#print axioms Sharp.Mesh.smallRect_eq
#print axioms Sharp.Mesh.prob_bad
#print axioms Sharp.Mesh.grid_detect
#print axioms Sharp.Mesh.mesh_probability
#print axioms Sharp.Mesh.excess_of_many
#print axioms Sharp.Mesh.pairExcess_nonneg
#print axioms Sharp.Mesh.finite_count
#print axioms Sharp.Mesh.mean_pairExcess
#print axioms Sharp.Mesh.finite_grid
#print axioms Sharp.Mesh.uniform_scale
#print axioms Sharp.Mesh.scale_selection

-- 5. Counting displaced roots
#print axioms Sharp.score_smul
#print axioms Sharp.cval_norm
#print axioms Sharp.score_loss
#print axioms Sharp.rate_half
#print axioms Sharp.rate_slice
#print axioms Sharp.score_slice
#print axioms Sharp.displacement_pointwise
#print axioms Sharp.displacement
#print axioms Sharp.crossing_limit
#print axioms Sharp.rate_limit

-- 6. Uniform planar bound
#print axioms Sharp.proj_loss
#print axioms Sharp.proj_contract
#print axioms Sharp.RidgeTransfer
#print axioms Sharp.ridge_transfer
#print axioms Sharp.planar_uniform_of_oneDim
#print axioms Sharp.sharp_of_components
#print axioms Sharp.planar_small_beta
#print axioms Sharp.planar_uniform_final
#print axioms Sharp.ridge_transfer_seq

-- 7. Comparing slices
#print axioms Sharp.smooth_transfer
#print axioms Sharp.slice_influences
#print axioms Sharp.testNorm
#print axioms Sharp.testRatio
#print axioms Sharp.testPlanar
#print axioms Sharp.testScore
#print axioms Sharp.testNorm_admissible
#print axioms Sharp.testRatio_admissible
#print axioms Sharp.testPlanar_admissible
#print axioms Sharp.testScore_admissible
#print axioms Sharp.testNorm_events
#print axioms Sharp.testRatio_events
#print axioms Sharp.testPlanar_events
#print axioms Sharp.testScore_events
#print axioms Sharp.test_reflect
#print axioms Sharp.test_bound
#print axioms Sharp.small_norm_of
#print axioms Sharp.small_ratio_of
#print axioms Sharp.not_planar_of
#print axioms Sharp.large_influence_of
#print axioms Sharp.score_bound_of
#print axioms Sharp.regular_upper_of
#print axioms Sharp.small_norm
#print axioms Sharp.small_ratio
#print axioms Sharp.not_planar
#print axioms Sharp.large_influence
#print axioms Sharp.score_bound
#print axioms Sharp.test_measurable

-- 8. Assembly
#print axioms Sharp.upper_of_regular
#print axioms Sharp.changes_layer
#print axioms Sharp.as_witness_eq
#print axioms Sharp.as_witness_binomial
#print axioms Sharp.as_witness_central
#print axioms Sharp.central_tendsto
#print axioms Sharp.central_boundary_tendsto
#print axioms Sharp.central_witness_tendsto
#print axioms Sharp.lower_bound
#print axioms Sharp.regular_upper
#print axioms Sharp.upper_bound
