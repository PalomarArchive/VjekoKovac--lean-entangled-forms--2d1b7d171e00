import Solution
import Entangled

-- Solution.lean
#print axioms Entangled.dyadic_two_edges
#print axioms Entangled.dyadic_depth
#print axioms Entangled.continuous_window
#print axioms Entangled.continuous_two_edges
#print axioms Entangled.dyadic_from_restricted
#print axioms Entangled.continuous_from_restricted

-- Entangled/Adjacent.lean
#print axioms Entangled.triple_projection
#print axioms Entangled.row_CS
#print axioms Entangled.adjacent_integral
#print axioms Entangled.adjacent_local
#print axioms Entangled.selected_leaves
#print axioms Entangled.adjacent_bound
#print axioms Entangled.adjacent

-- Entangled/AllScales.lean
#print axioms Entangled.pair_all_scales

-- Entangled/BoxLp.lean
#print axioms Entangled.Holder.total_ennreal
#print axioms Entangled.graphProduct_integrable
#print axioms Entangled.box_edge_memLp
#print axioms Entangled.box_integrable

-- Entangled/BoxMap.lean
#print axioms Entangled.local_congr
#print axioms Entangled.local_integrable
#print axioms Entangled.vals_split
#print axioms Entangled.finite_cost
#print axioms Entangled.lp_depth_bound

-- Entangled/Boxes.lean
#print axioms Entangled.width_pos

-- Entangled/Centered.lean
#print axioms Entangled.edge_cancel
#print axioms Entangled.centered_CS

-- Entangled/Common.lean
#print axioms Entangled.absIntegral_le
#print axioms Entangled.normProduct_lt_top
#print axioms Entangled.selection_cases
#print axioms Entangled.measurable_edge
#print axioms Entangled.joint_holder

-- Entangled/Continuous.lean
#print axioms Entangled.factor_finite
#print axioms Entangled.measurable_center
#print axioms Entangled.affine_edge_map
#print axioms Entangled.shifted_holder
#print axioms Entangled.local_change
#print axioms Entangled.joint_aesm
#print axioms Entangled.continuous_scale
#print axioms Entangled.scale_mass
#print axioms Entangled.continuous_truncation
#print axioms Entangled.continuous_exhaustion
#print axioms Entangled.continuous_iff

-- Entangled/ContinuousPair.lean
#print axioms Entangled.pair_transverse
#print axioms Entangled.wavelet_integrable_lp
#print axioms Entangled.pair_local_lp
#print axioms Entangled.pair_cost_lp
#print axioms Entangled.pair_local
#print axioms Entangled.pair_cost
#print axioms Entangled.exists_pairKernel

-- Entangled/ContinuousReduction.lean
#print axioms Entangled.ContinuousReduction.inputs_rep
#print axioms Entangled.ContinuousReduction.shifted_edge_qmp
#print axioms Entangled.ContinuousReduction.slice_congr
#print axioms Entangled.ContinuousReduction.cost_congr
#print axioms Entangled.ContinuousReduction.joint_slice
#print axioms Entangled.ContinuousReduction.value_measurable
#print axioms Entangled.ContinuousReduction.integrable_slice
#print axioms Entangled.ContinuousReduction.value_norm
#print axioms Entangled.ContinuousReduction.value_memLp
#print axioms Entangled.ContinuousReduction.slice_update
#print axioms Entangled.ContinuousReduction.value_add
#print axioms Entangled.ContinuousReduction.value_smul
#print axioms Entangled.ContinuousReduction.linearized_norm
#print axioms Entangled.ContinuousReduction.linearized_bound
#print axioms Entangled.ContinuousReduction.operator_norm
#print axioms Entangled.ContinuousReduction.restricted_operator
#print axioms Entangled.ContinuousReduction.strong_of_restricted
#print axioms Entangled.ContinuousReduction.theoremTwo_of_restricted

-- Entangled/Dyadic.lean
#print axioms Entangled.mask_bound
#print axioms Entangled.measurable_mask
#print axioms Entangled.local_dyadic_le
#print axioms Entangled.average_domination
#print axioms Entangled.dyadic_level
#print axioms Entangled.dyadic_truncation
#print axioms Entangled.dyadic_iff

-- Entangled/DyadicReduction.lean
#print axioms Entangled.dyadic_reduction

-- Entangled/Energy.lean
#print axioms Entangled.level_nonneg
#print axioms Entangled.level_cauchy
#print axioms Entangled.energy_sum
#print axioms Entangled.average_ofReal

-- Entangled/Extension.lean
#print axioms Entangled.lpRestrictedToStrong

-- Entangled/Heat.lean
#print axioms Entangled.Heat.g_pos
#print axioms Entangled.Heat.g_spatial
#print axioms Entangled.Heat.g_center
#print axioms Entangled.Heat.g_center_second
#print axioms Entangled.Heat.g_variance
#print axioms Entangled.Heat.gaussian_heat
#print axioms Entangled.Heat.odd_center
#print axioms Entangled.Heat.variance_ratio
#print axioms Entangled.Heat.gaussian_comparison
#print axioms Entangled.Heat.odd_multiplier_bound
#print axioms Entangled.Heat.row_nonzero
#print axioms Entangled.Heat.row_eval
#print axioms Entangled.Heat.col_eval
#print axioms Entangled.Heat.center_motion
#print axioms Entangled.Heat.col_bound
#print axioms Entangled.Heat.absorb_error
#print axioms Entangled.Heat.mixed_row_zero
#print axioms Entangled.Heat.symbol_dilate
#print axioms Entangled.Heat.coefficient_continuous
#print axioms Entangled.Heat.coefficient_identity
#print axioms Entangled.Heat.freq_rescale
#print axioms Entangled.Heat.freq_step
#print axioms Entangled.Heat.frequency_partition
#print axioms Entangled.Heat.frequency_eventually
#print axioms Entangled.Heat.windowConstant_pos
#print axioms Entangled.Heat.g_window
#print axioms Entangled.Heat.mixture_nonneg
#print axioms Entangled.Heat.mixture_integrable
#print axioms Entangled.Heat.mixture_dominates
#print axioms Entangled.Heat.g_pdf
#print axioms Entangled.Heat.g_mass
#print axioms Entangled.Heat.g_integrable
#print axioms Entangled.Heat.g_spatial_second
#print axioms Entangled.Heat.density_slice
#print axioms Entangled.Heat.density_slice_deriv
#print axioms Entangled.Heat.density_heat
#print axioms Entangled.Heat.derivative_majorant
#print axioms Entangled.Heat.density_derivative_L1

-- Entangled/Independence.lean
#print axioms Entangled.disjoint_edge_indep
#print axioms Entangled.disjoint_edge_integral

-- Entangled/Interpolation.lean
#print axioms Entangled.finiteHolder
#print axioms Entangled.difference_le_spread
#print axioms Entangled.discreteInterpolationFinite
#print axioms Entangled.discreteInterpolation
#print axioms Entangled.levelBlock
#print axioms Entangled.levelSequenceBound
#print axioms Entangled.amplitudeInterpolation
#print axioms Entangled.restrictedGain
#print axioms Entangled.restrictedInterpolation
#print axioms Entangled.restrictedInterpolationUniform
#print axioms Entangled.finiteRestrictedToStrong

-- Entangled/Interval.lean
#print axioms Entangled.cell_probability
#print axioms Entangled.cell_unit
#print axioms Entangled.cell_split
#print axioms Entangled.measurable_digitFn
#print axioms Entangled.digitFn_on_child
#print axioms Entangled.digitFn_norm_le_one
#print axioms Entangled.cell_child
#print axioms Entangled.digitFn_mean_zero

-- Entangled/Kernel.lean
#print axioms Entangled.measurable_envelope
#print axioms Entangled.envelope_finite
#print axioms Entangled.envelope_bound

-- Entangled/Marginal.lean
#print axioms Entangled.pi_projection
#print axioms Entangled.pair_average
#print axioms Entangled.cell_pair_split
#print axioms Entangled.box_edge
#print axioms Entangled.marginal_below
#print axioms Entangled.marginal
#print axioms Entangled.interval_inside_unit
#print axioms Entangled.cell_ac
#print axioms Entangled.box_edge_ac

-- Entangled/Matching.lean
#print axioms Entangled.cost_eq
#print axioms Entangled.sum_from_energy
#print axioms Entangled.matching_bound
#print axioms Entangled.matching

-- Entangled/Matrix.lean
#print axioms Entangled.shortBand
#print axioms Entangled.longBand
#print axioms Entangled.Resolvent.node_bounds
#print axioms Entangled.Resolvent.node_pos
#print axioms Entangled.Resolvent.node_strictMono
#print axioms Entangled.Resolvent.weight_sign
#print axioms Entangled.Resolvent.interpolate_zero
#print axioms Entangled.Resolvent.moments
#print axioms Entangled.Resolvent.weight_total
#print axioms Entangled.Resolvent.weight_total_le
#print axioms Entangled.Resolvent.geometric_expansion
#print axioms Entangled.Resolvent.polynomial_part
#print axioms Entangled.Resolvent.cancellation
#print axioms Entangled.Resolvent.inverse_norm
#print axioms Entangled.Resolvent.tail_norm
#print axioms Entangled.Resolvent.steps_bounds
#print axioms Entangled.Resolvent.scaled_tail
#print axioms Entangled.Resolvent.weighted_norm_sq
#print axioms Entangled.Resolvent.recover_row
#print axioms Entangled.Spectral.integrable_entry
#print axioms Entangled.Spectral.entry_lower
#print axioms Entangled.Spectral.lower
#print axioms Entangled.Spectral.lower_hs
#print axioms Entangled.Spectral.sylvester_eq
#print axioms Entangled.Spectral.sylvester_energy
#print axioms Entangled.Spectral.factorization
#print axioms Entangled.Spectral.norm_add_three_sq
#print axioms Entangled.Spectral.weighted_entry
#print axioms Entangled.Spectral.weighted_block
#print axioms Entangled.Spectral.log_integral
#print axioms Entangled.Spectral.contraction
#print axioms Entangled.Spectral.cross_density
#print axioms Entangled.Spectral.density_transpose
#print axioms Entangled.Spectral.density_integrable
#print axioms Entangled.Spectral.hessian_density
#print axioms Entangled.Spectral.cross_bound
#print axioms Entangled.Spectral.error_bound
#print axioms Entangled.Spectral.hessian_three
#print axioms Entangled.Spectral.product_hessian
#print axioms Entangled.Spectral.gram_pos
#print axioms Entangled.Spectral.energy_trace
#print axioms Entangled.Spectral.spectrum_nonneg
#print axioms Entangled.Spectral.rotate_left
#print axioms Entangled.Spectral.rotate_right
#print axioms Entangled.Spectral.rotate_diagonal
#print axioms Entangled.Spectral.energy_left
#print axioms Entangled.Spectral.energy_sandwich
#print axioms Entangled.Spectral.spectrum_energy
#print axioms Entangled.Spectral.spectrum_bound
#print axioms Entangled.Spectral.gram_factorization
#print axioms Entangled.Spectral.dominated_self
#print axioms Entangled.Spectral.dominated_block
#print axioms Entangled.Spectral.dominated_rotate
#print axioms Entangled.Spectral.gram_product_hessian
#print axioms Entangled.Spectral.rowTensor_gram
#print axioms Entangled.Spectral.rowTensor_energy
#print axioms Entangled.Spectral.hadamard_energy
#print axioms Entangled.Spectral.gramHessian_nonneg
#print axioms Entangled.Spectral.pure_product
#print axioms Entangled.Spectral.energy_nonneg
#print axioms Entangled.Spectral.energy_transpose
#print axioms Entangled.Spectral.energy_rows
#print axioms Entangled.Spectral.energy_cols
#print axioms Entangled.Spectral.gram_lower
#print axioms Entangled.Spectral.off_diagonal_split
#print axioms Entangled.Spectral.rotated_dot
#print axioms Entangled.Spectral.direct_rotate
#print axioms Entangled.Spectral.form_cauchy
#print axioms Entangled.Spectral.form_optimizer
#print axioms Entangled.Spectral.inverse_order
#print axioms Entangled.Spectral.mixed_transpose
#print axioms Entangled.Spectral.mixed_inverse
#print axioms Entangled.Spectral.mixed_order
#print axioms Entangled.Spectral.hessian_order
#print axioms Entangled.Spectral.gap_nonneg
#print axioms Entangled.Spectral.transition_transpose
#print axioms Entangled.Spectral.transition_row
#print axioms Entangled.Spectral.transition_col
#print axioms Entangled.Spectral.diag_gram
#print axioms Entangled.Spectral.rotated_gap
#print axioms Entangled.Spectral.transition_diagonal
#print axioms Entangled.Spectral.remainder_sum
#print axioms Entangled.Spectral.klein
#print axioms Entangled.Spectral.mixed_integral_entry
#print axioms Entangled.Spectral.mixed_integrable
#print axioms Entangled.Spectral.symmetric_remainder
#print axioms Entangled.Spectral.symmetric_lower
#print axioms Entangled.Spectral.midpoint_gram
#print axioms Entangled.Spectral.midpoint_order
#print axioms Entangled.Spectral.logPair_smul
#print axioms Entangled.Spectral.hessian_smul
#print axioms Entangled.Spectral.midpoint_diff
#print axioms Entangled.Spectral.midpoint_remainder
#print axioms Entangled.Spectral.finite_change
#print axioms Entangled.Spectral.weighted_gram
#print axioms Entangled.Spectral.weighted_order
#print axioms Entangled.Spectral.row_finite_change
#print axioms Entangled.Spectral.centered_pair
#print axioms Entangled.Spectral.row_expectation

-- Entangled/Orientation.lean
#print axioms Entangled.orient_product
#print axioms Entangled.orient_left
#print axioms Entangled.orient_selected
#print axioms Entangled.orient_law
#print axioms Entangled.orient_transfer
#print axioms Entangled.two_edges_of_adjacent

-- Entangled/PairCancellation.lean
#print axioms Entangled.pair_admissible_mean
#print axioms Entangled.exists_admissible_pair

-- Entangled/Parameters.lean
#print axioms Entangled.measurable_absIntegral
#print axioms Entangled.graphProduct_aesm
#print axioms Entangled.measurable_local_cost
#print axioms Entangled.measurable_scale_cost
#print axioms Entangled.measurable_scale_integrand
#print axioms Entangled.envelope_translate
#print axioms Entangled.finite_at_every_center
#print axioms Entangled.shifted_integrable
#print axioms Entangled.localForm_integrable

-- Entangled/Phase.lean
#print axioms Entangled.sumSigned_add
#print axioms Entangled.sumSigned_smul
#print axioms Entangled.sumSigned_le
#print axioms Entangled.sumSigned_exists

-- Entangled/Row.lean
#print axioms Entangled.rectangle_memLp
#print axioms Entangled.row_slices
#print axioms Entangled.integral_row_memLp
#print axioms Entangled.row_memLp
#print axioms Entangled.rowMean_sq_integrable
#print axioms Entangled.rowPotential_le

-- Entangled/RowSum.lean
#print axioms Entangled.digit_variance
#print axioms Entangled.law_oriented
#print axioms Entangled.row_pair_average
#print axioms Entangled.row_boundary
#print axioms Entangled.row_increment
#print axioms Entangled.row_energy_sum

-- Entangled/Square.lean
#print axioms Entangled.Square.radial_bound
#print axioms Entangled.Square.cost_nonneg
#print axioms Entangled.Square.ray_estimate
#print axioms Entangled.Square.dilated_integral
#print axioms Entangled.Square.dilated_fourier
#print axioms Entangled.Square.transform_apply
#print axioms Entangled.Square.transform_fourier
#print axioms Entangled.Square.plancherel
#print axioms Entangled.Square.single_scale
#print axioms Entangled.Square.square_function
#print axioms Entangled.Square.square_plane
#print axioms Entangled.Square.pair_bound

-- Entangled/SquareLp.lean
#print axioms Entangled.Square.pair_L2

-- Entangled/Summation.lean
#print axioms Entangled.level_last
#print axioms Entangled.level_mul
#print axioms Entangled.level_add
#print axioms Entangled.level_sub
#print axioms Entangled.level_mono
#print axioms Entangled.level_project
#print axioms Entangled.paired_centering
#print axioms Entangled.tree_telescope
#print axioms Entangled.dyadic_increment
#print axioms Entangled.tilt_probability
#print axioms Entangled.tilted_row_jensen
#print axioms Entangled.row_uniform
#print axioms Entangled.row_estimate
#print axioms Entangled.budget_balance
#print axioms Entangled.dyadic_test
#print axioms Entangled.Cone.mem_region
#print axioms Entangled.Cone.Control.bounded
#print axioms Entangled.Cone.Control.bounds
#print axioms Entangled.Cone.Control.nested
#print axioms Entangled.Cone.Control.growth
#print axioms Entangled.Cone.Control.scale_difference
#print axioms Entangled.Cone.Control.lipschitz
#print axioms Entangled.Cone.Control.variation
#print axioms Entangled.Cone.Control.differential
#print axioms Entangled.heat_absorb
#print axioms Entangled.heat_increment
#print axioms Entangled.frequency_cost
#print axioms Entangled.variance_cost

-- Entangled/Transfer.lean
#print axioms Entangled.Transfer.scales_rescale
#print axioms Entangled.Transfer.scales_partition
#print axioms Entangled.Transfer.shifted_measurable
#print axioms Entangled.Transfer.mix_measurable
#print axioms Entangled.Transfer.scales_mix
#print axioms Entangled.Transfer.decayCost_le_mix
#print axioms Entangled.Transfer.positive_transfer
#print axioms Entangled.Transfer.measurable_kernel
#print axioms Entangled.Transfer.measurable_localResponse
#print axioms Entangled.Transfer.measurable_response
#print axioms Entangled.Transfer.expansion_bound
#print axioms Entangled.Transfer.continuous_of_gaussian_and_expansion

-- Entangled/Triangle.lean
#print axioms Entangled.Triangle.endpoint_sq
#print axioms Entangled.Triangle.endpoint_bound
#print axioms Entangled.Triangle.band_bound
#print axioms Entangled.Triangle.endpoint_coupling
#print axioms Entangled.Triangle.contraction_eq_band
#print axioms Entangled.Triangle.contraction_bound
#print axioms Entangled.Triangle.weighted_energy
#print axioms Entangled.Triangle.weighted_contraction
#print axioms Entangled.Triangle.telescope
#print axioms Entangled.Triangle.geom_summable
#print axioms Entangled.Triangle.short_sum

-- Entangled/TwoEdges.lean
#print axioms Entangled.two_edge_bound
#print axioms Entangled.two_edge_theorem

-- Entangled/Uniform.lean
#print axioms Entangled.box_split
#print axioms Entangled.mask_child
#print axioms Entangled.integral_mask_split

-- Entangled/Variance.lean
#print axioms Entangled.box_probability
#print axioms Entangled.uniform_law
#print axioms Entangled.mean_child_eq
#print axioms Entangled.edge_average_uniform
#print axioms Entangled.variance_uniform
#print axioms Entangled.conditional_edge
#print axioms Entangled.mean_child_average
#print axioms Entangled.variance_identity
#print axioms Entangled.sq_integral_eq
#print axioms Entangled.mean_sq_le
#print axioms Entangled.variance_sum
