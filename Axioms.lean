import Solution
import Entangled

-- Solution.lean
#print axioms Entangled.dyadic_two_edges
#print axioms Entangled.dyadic_depth
#print axioms Entangled.continuous_window
#print axioms Entangled.continuous_two_edges
#print axioms Entangled.dyadic_from_restricted
#print axioms Entangled.continuous_from_restricted
#print axioms Entangled.dyadic_two_exponents
#print axioms Entangled.dyadic_all_matchings
#print axioms Entangled.continuous_two_general
#print axioms Entangled.dyadic_all_stars
#print axioms Entangled.dyadic_from_grids
#print axioms Entangled.continuous_from_grids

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

-- Entangled/AtomPair.lean
#print axioms Entangled.Atom.exclusive
#print axioms Entangled.Atom.val_away
#print axioms Entangled.Atom.factor
#print axioms Entangled.Atom.other_le
#print axioms Entangled.Atom.pair_estimate

-- Entangled/AtomSplit.lean
#print axioms Entangled.Atom.split_one
#print axioms Entangled.Atom.split_two_field
#print axioms Entangled.Atom.split_three_field
#print axioms Entangled.Atom.split_two
#print axioms Entangled.Atom.split_three

-- Entangled/AtomTriangle.lean
#print axioms Entangled.Atom.Triangle.ends
#print axioms Entangled.Atom.Triangle.unique_side
#print axioms Entangled.Atom.Triangle.link_eq
#print axioms Entangled.Atom.Triangle.side_val
#print axioms Entangled.Atom.Triangle.val_away
#print axioms Entangled.Atom.Triangle.factor_field
#print axioms Entangled.Atom.Triangle.factor

-- Entangled/AtomTriangleData.lean
#print axioms Entangled.Atom.Triangle.le_cap
#print axioms Entangled.Atom.Triangle.rho_le
#print axioms Entangled.Atom.Triangle.marginal_le
#print axioms Entangled.Atom.Triangle.marginals
#print axioms Entangled.Atom.Triangle.link_bound
#print axioms Entangled.Atom.Triangle.mat_schur
#print axioms Entangled.Atom.Triangle.model_eq

-- Entangled/AtomTriangleExterior.lean
#print axioms Entangled.Atom.Triangle.Apart.left
#print axioms Entangled.Atom.Triangle.Apart.right
#print axioms Entangled.Atom.Triangle.coeff_le
#print axioms Entangled.Atom.Triangle.Local.value_complex
#print axioms Entangled.Atom.Triangle.Local.regular
#print axioms Entangled.Atom.Triangle.Local.exterior_control
#print axioms Entangled.Atom.Triangle.Local.exterior_weight
#print axioms Entangled.Atom.Triangle.Local.exterior_marginals
#print axioms Entangled.Atom.Triangle.Local.exterior_eq
#print axioms Entangled.Atom.Triangle.Local.exterior_bound

-- Entangled/AtomTriangleMatrix.lean
#print axioms Entangled.Atom.Triangle.contraction_matrix
#print axioms Entangled.Atom.Triangle.form_trace
#print axioms Entangled.Atom.Triangle.factor_matrix
#print axioms Entangled.Atom.Triangle.factor_matrix_complex

-- Entangled/AtomTriangleSplit.lean
#print axioms Entangled.Atom.Triangle.factor_modes
#print axioms Entangled.Atom.Triangle.rho_nonneg
#print axioms Entangled.Atom.Triangle.leftMass_nonneg
#print axioms Entangled.Atom.Triangle.marginal

-- Entangled/AtomTriangleStar.lean
#print axioms Entangled.Atom.Triangle.part_product
#print axioms Entangled.Atom.Triangle.incident_bound
#print axioms Entangled.Atom.Triangle.product_bound
#print axioms Entangled.Atom.Triangle.leftPart_bound
#print axioms Entangled.Atom.Triangle.rightPart_bound
#print axioms Entangled.Atom.Triangle.scale_bound
#print axioms Entangled.Atom.Triangle.mask

-- Entangled/AtomWeights.lean
#print axioms Entangled.Atom.reweight_left
#print axioms Entangled.Atom.reweight_right
#print axioms Entangled.Atom.reweight_other
#print axioms Entangled.Atom.change_other
#print axioms Entangled.Atom.change_norm
#print axioms Entangled.Atom.reweight_nonneg
#print axioms Entangled.Atom.total_reweight
#print axioms Entangled.Atom.mass_reweight
#print axioms Entangled.Atom.schur_row
#print axioms Entangled.Atom.schur_col
#print axioms Entangled.Atom.change_bound
#print axioms Entangled.Atom.root_pos
#print axioms Entangled.Atom.sqrt_root
#print axioms Entangled.Atom.sqrt_le_root
#print axioms Entangled.Atom.matrix_schur
#print axioms Entangled.Atom.schur_reweighted_matrix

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

-- Entangled/ContinuousCells.lean
#print axioms Entangled.ContinuousGrid.pad_symbol
#print axioms Entangled.ContinuousGrid.symbol_measurable
#print axioms Entangled.ContinuousGrid.code_measurable
#print axioms Entangled.ContinuousGrid.table_eq
#print axioms Entangled.ContinuousGrid.kernelMass_cancel
#print axioms Entangled.ContinuousGrid.kernelMass_norm
#print axioms Entangled.ContinuousGrid.table_cost

-- Entangled/ContinuousGrid.lean
#print axioms Entangled.ContinuousGrid.table_bound
#print axioms Entangled.ContinuousGrid.via_boxes
#print axioms Entangled.ContinuousGrid.strong_of_grids
#print axioms Entangled.ContinuousGrid.theoremTwo_of_grids

-- Entangled/ContinuousGridCells.lean
#print axioms Entangled.ContinuousGrid.project_mass
#print axioms Entangled.ContinuousGrid.corner_tendsto

-- Entangled/ContinuousGridCellsBase.lean
#print axioms Entangled.ContinuousGrid.box_measurable
#print axioms Entangled.ContinuousGrid.project_measurable

-- Entangled/ContinuousGridExtend.lean
#print axioms Entangled.ContinuousGrid.extend_ae
#print axioms Entangled.ContinuousGrid.eventually_mem
#print axioms Entangled.ContinuousGrid.truncation_tendsto

-- Entangled/ContinuousGridInterpolation.lean
#print axioms Entangled.ContinuousGrid.grid_interpolation
#print axioms Entangled.ContinuousGrid.via_samples

-- Entangled/ContinuousGridLimit.lean
#print axioms Entangled.ContinuousGrid.sample_memLp
#print axioms Entangled.ContinuousGrid.sample_limit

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

-- Entangled/ContinuousTwo.lean
#print axioms Entangled.leaf_bound
#print axioms Entangled.continuous_pair_general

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

-- Entangled/ExponentialDef.lean
#print axioms Entangled.Exponential.measurable_W
#print axioms Entangled.Exponential.abs_W
#print axioms Entangled.Exponential.W_le_one
#print axioms Entangled.Exponential.integrable_exp_abs
#print axioms Entangled.Exponential.integrable_W
#print axioms Entangled.Exponential.integrable_W_complex
#print axioms Entangled.Exponential.memLp_W

-- Entangled/ExponentialFourier.lean
#print axioms Entangled.Exponential.K_integrable
#print axioms Entangled.Exponential.fourier_K
#print axioms Entangled.Exponential.norm_fourier_K
#print axioms Entangled.Exponential.continuous_fourier_K
#print axioms Entangled.Exponential.ray_bound

-- Entangled/ExponentialLeaf.lean
#print axioms Entangled.Exponential.measurable_edgeWave
#print axioms Entangled.Exponential.memLp_slices
#print axioms Entangled.Exponential.edge_square
#print axioms Entangled.Exponential.leaf_square

-- Entangled/ExponentialLp.lean
#print axioms Entangled.Exponential.memLp_affine
#print axioms Entangled.Exponential.wave_integrable
#print axioms Entangled.Exponential.square_bound

-- Entangled/ExponentialSchwartz.lean
#print axioms Entangled.Exponential.integrable_D
#print axioms Entangled.Exponential.integral_D
#print axioms Entangled.Exponential.fourier_D
#print axioms Entangled.Exponential.wave_eq
#print axioms Entangled.Exponential.single_scale
#print axioms Entangled.Exponential.norm_sq_eq
#print axioms Entangled.Exponential.square_schwartz

-- Entangled/Extension.lean
#print axioms Entangled.lpRestrictedToStrong

-- Entangled/Green.lean
#print axioms Entangled.Green.integrable_P
#print axioms Entangled.Green.smooth_deriv
#print axioms Entangled.Green.odd_deriv
#print axioms Entangled.Green.smooth_difference

-- Entangled/GreenDecay.lean
#print axioms Entangled.Green.decay

-- Entangled/GreenLocal.lean
#print axioms Entangled.Green.input_continuous
#print axioms Entangled.Green.input_free
#print axioms Entangled.Green.op_input
#print axioms Entangled.Green.size_input
#print axioms Entangled.Green.dominated

-- Entangled/GreenOps.lean
#print axioms Entangled.Green.Good.mul
#print axioms Entangled.Green.Good.sub
#print axioms Entangled.Green.Good.integrable
#print axioms Entangled.Green.Good.op
#print axioms Entangled.Green.Good.smooth
#print axioms Entangled.Green.Good.wave
#print axioms Entangled.Green.Good.base
#print axioms Entangled.Green.Good.diff
#print axioms Entangled.Green.replace
#print axioms Entangled.Green.Free.op
#print axioms Entangled.Green.Free.sub
#print axioms Entangled.Green.Free.mul
#print axioms Entangled.Green.Free.base
#print axioms Entangled.Green.Free.diff
#print axioms Entangled.Green.free_base
#print axioms Entangled.Green.cancel

-- Entangled/GreenPair.lean
#print axioms Entangled.Green.diff_eq
#print axioms Entangled.Green.expand

-- Entangled/Grid.lean
#print axioms Entangled.Grid.reduction

-- Entangled/GridAtoms.lean
#print axioms Entangled.Grid.ν_nonneg
#print axioms Entangled.Grid.ν_digit
#print axioms Entangled.Grid.ν_label
#print axioms Entangled.Grid.ν_sum
#print axioms Entangled.Grid.ν_cancel
#print axioms Entangled.Grid.form_eq_total

-- Entangled/GridBounds.lean
#print axioms Entangled.Grid.Data.τ_le_one
#print axioms Entangled.Grid.Data.one_le_H
#print axioms Entangled.Grid.Data.two_le_K
#print axioms Entangled.Grid.Data.cutoff_area
#print axioms Entangled.Grid.Data.kernel_area
#print axioms Entangled.Grid.Data.M_bounds
#print axioms Entangled.Grid.Data.ρ_nonneg
#print axioms Entangled.Grid.Data.ρ_mass
#print axioms Entangled.Grid.Data.Z_real
#print axioms Entangled.Grid.Data.Z_support
#print axioms Entangled.Grid.Data.Z_other
#print axioms Entangled.Grid.Data.Z_bound
#print axioms Entangled.Grid.Data.row_bound
#print axioms Entangled.Grid.Data.col_bound
#print axioms Entangled.Grid.Data.schur
#print axioms Entangled.Grid.Data.schur_real
#print axioms Entangled.Grid.Data.budget_bound
#print axioms Entangled.Grid.Data.motion_nonneg
#print axioms Entangled.Grid.Data.motion_bound
#print axioms Entangled.Grid.Data.center
#print axioms Entangled.Grid.Data.form_real
#print axioms Entangled.Grid.Data.hs_bound
#print axioms Entangled.Grid.Data.hs_exceptional
#print axioms Entangled.Grid.Data.hs_other

-- Entangled/GridBudget.lean
#print axioms Entangled.Grid.budget_eq
#print axioms Entangled.Grid.motion_eq
#print axioms Entangled.Grid.kernel_support
#print axioms Entangled.Grid.motion_balance
#print axioms Entangled.Grid.budget_level
#print axioms Entangled.Grid.motion_sum

-- Entangled/GridCases.lean
#print axioms Entangled.Grid.Data.via_triangle
#print axioms Entangled.Grid.data_bound
#print axioms Entangled.Grid.data_tests
#print axioms Entangled.Grid.theoremOne_of_cases
#print axioms Entangled.Grid.theoremOne_no_triangle

-- Entangled/GridCells.lean
#print axioms Entangled.Grid.tag_measurable
#print axioms Entangled.Grid.project_measurable
#print axioms Entangled.Grid.tag_eq_iff
#print axioms Entangled.Grid.tag_cell
#print axioms Entangled.Grid.tag_mass
#print axioms Entangled.Grid.project_mass
#print axioms Entangled.Grid.tag_error
#print axioms Entangled.Grid.tag_tendsto
#print axioms Entangled.Grid.corner_tendsto

-- Entangled/GridData.lean
#print axioms Entangled.Grid.Data.pos
#print axioms Entangled.Grid.Data.τ_pos
#print axioms Entangled.Grid.Data.τ_le
#print axioms Entangled.Grid.Data.target_eq
#print axioms Entangled.Grid.Data.via_pair

-- Entangled/GridExterior.lean
#print axioms Entangled.Grid.Data.regularization_bounds
#print axioms Entangled.Grid.Data.regularization_log
#print axioms Entangled.Grid.Data.exteriorFactor_nonneg
#print axioms Entangled.Grid.Data.exterior_from_log
#print axioms Entangled.Grid.Data.target_mono
#print axioms Entangled.Grid.theoremOne_of_vertex_tests

-- Entangled/GridLimit.lean
#print axioms Entangled.Grid.sample_memLp
#print axioms Entangled.Grid.sample_limit
#print axioms Entangled.Grid.via_samples

-- Entangled/GridLocal.lean
#print axioms Entangled.Grid.labels_measurable
#print axioms Entangled.Grid.labels_mass
#print axioms Entangled.Grid.integral_labels
#print axioms Entangled.Grid.local_eq

-- Entangled/GridMass.lean
#print axioms Entangled.Grid.mass_eq
#print axioms Entangled.Grid.mass_nonneg
#print axioms Entangled.Grid.mass_root
#print axioms Entangled.Grid.mass_sum
#print axioms Entangled.Grid.mass_digit
#print axioms Entangled.Grid.mass_refine
#print axioms Entangled.Grid.mass_pair
#print axioms Entangled.Grid.mass_level
#print axioms Entangled.Grid.width_formula
#print axioms Entangled.Grid.base_formula
#print axioms Entangled.Grid.mass_aligned

-- Entangled/GridMatrix.lean
#print axioms Entangled.Grid.Data.signsR_eq
#print axioms Entangled.Grid.Data.inputsR_eq
#print axioms Entangled.Grid.Data.matrixCost_eq
#print axioms Entangled.Grid.theoremOne_of_rows_and_matrices

-- Entangled/GridPair.lean
#print axioms Entangled.Grid.form_pair
#print axioms Entangled.Grid.nonadjacent

-- Entangled/GridReal.lean
#print axioms Entangled.Grid.real_reduction

-- Entangled/GridRestriction.lean
#print axioms Entangled.Grid.grid_interpolation

-- Entangled/GridSchur.lean
#print axioms Entangled.Grid.leftPoint_tag
#print axioms Entangled.Grid.ν_integral
#print axioms Entangled.Grid.W_label
#print axioms Entangled.Grid.W_integral
#print axioms Entangled.Grid.kernel_left
#print axioms Entangled.Grid.kernel_right
#print axioms Entangled.Grid.kernel_unit
#print axioms Entangled.Grid.wa_mean
#print axioms Entangled.Grid.wb_mean
#print axioms Entangled.Grid.μ_sum
#print axioms Entangled.Grid.wa_row
#print axioms Entangled.Grid.wb_col
#print axioms Entangled.Grid.schur_row
#print axioms Entangled.Grid.schur_col
#print axioms Entangled.Grid.changed_bound

-- Entangled/GridSize.lean
#print axioms Entangled.Grid.density_label
#print axioms Entangled.Grid.μ_density
#print axioms Entangled.Grid.hs_labels
#print axioms Entangled.Grid.hs_majorize
#print axioms Entangled.Grid.area_fibre
#print axioms Entangled.Grid.hs_level

-- Entangled/GridTriangle.lean
#print axioms Entangled.Grid.Data.form_triangleInput
#print axioms Entangled.Grid.Data.norm_triangleInput
#print axioms Entangled.Grid.Data.cost_triangleInput
#print axioms Entangled.Grid.Data.letter_nonempty
#print axioms Entangled.Grid.Data.cost_exterior

-- Entangled/GridTriangleSum.lean
#print axioms Entangled.Grid.Data.generationLaw_integral
#print axioms Entangled.Grid.Data.treeLaw_integral
#print axioms Entangled.Grid.Data.stars_nonneg
#print axioms Entangled.Grid.Data.exterior_estimate

-- Entangled/GridWeights.lean
#print axioms Entangled.Grid.wa_pos
#print axioms Entangled.Grid.wb_pos
#print axioms Entangled.Grid.normalizer_pos
#print axioms Entangled.Grid.μ_nonneg
#print axioms Entangled.Grid.changed_other
#print axioms Entangled.Grid.form_changed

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

-- Entangled/LargeBand.lean
#print axioms Entangled.Modes.form_rotate
#print axioms Entangled.Modes.form_sub
#print axioms Entangled.Modes.Mask.symm
#print axioms Entangled.Modes.Mask.bound
#print axioms Entangled.Modes.keep_left
#print axioms Entangled.Modes.keep_right
#print axioms Entangled.Modes.band_annihilates
#print axioms Entangled.Modes.move_high
#print axioms Entangled.Modes.band_identity
#print axioms Entangled.Modes.band_pointwise
#print axioms Entangled.Modes.exceptional_pointwise
#print axioms Entangled.Modes.total_rotate
#print axioms Entangled.Modes.total_sub
#print axioms Entangled.Modes.total_estimate
#print axioms Entangled.Modes.weighted_band
#print axioms Entangled.Modes.weighted_exceptional

-- Entangled/LargeBound.lean
#print axioms Entangled.Modes.TriangleData.mass_nonneg
#print axioms Entangled.Modes.Incidence.signs
#print axioms Entangled.Modes.Incidence.as_joint
#print axioms Entangled.Modes.Incidence.scaled
#print axioms Entangled.Modes.Incidence.first
#print axioms Entangled.Modes.Incidence.second
#print axioms Entangled.Modes.Incidence.pointwise
#print axioms Entangled.Modes.incident_bound

-- Entangled/LargeComplement.lean
#print axioms Entangled.Modes.blocks_apply
#print axioms Entangled.Modes.blocks_energy
#print axioms Entangled.Modes.blocks_mul
#print axioms Entangled.Modes.blocks_sub
#print axioms Entangled.Modes.blocks_attach
#print axioms Entangled.Modes.row_zero
#print axioms Entangled.Modes.weighted_nonneg
#print axioms Entangled.Modes.weighted_unwrap
#print axioms Entangled.Modes.weighted_contract
#print axioms Entangled.Modes.weighted_cut
#print axioms Entangled.Modes.blocks_cut
#print axioms Entangled.Modes.outside_eq
#print axioms Entangled.Modes.outside_source
#print axioms Entangled.Modes.outside_weighted
#print axioms Entangled.Modes.outside_error
#print axioms Entangled.Modes.complement_eq
#print axioms Entangled.Modes.split_pair
#print axioms Entangled.Modes.complement

-- Entangled/LargeEndpoint.lean
#print axioms Entangled.Modes.col_energy
#print axioms Entangled.Modes.block_energy
#print axioms Entangled.Modes.diag_energy
#print axioms Entangled.Modes.add_estimate
#print axioms Entangled.Modes.high_energy
#print axioms Entangled.Modes.block_mul
#print axioms Entangled.Modes.col_attach
#print axioms Entangled.Modes.block_split
#print axioms Entangled.Modes.high_low_cell
#print axioms Entangled.Modes.sum_split
#print axioms Entangled.Modes.endpoint_weighted

-- Entangled/LargeMeeting.lean
#print axioms Entangled.Modes.adjoint_form
#print axioms Entangled.Modes.pair_blocks
#print axioms Entangled.Modes.joint_pair
#print axioms Entangled.Modes.source_bound
#print axioms Entangled.Modes.weighted_vanishes
#print axioms Entangled.Modes.compensated_bound
#print axioms Entangled.Modes.meeting

-- Entangled/LargeProjection.lean
#print axioms Entangled.Modes.pair_left
#print axioms Entangled.Modes.pair_right
#print axioms Entangled.Modes.pair_symmetric
#print axioms Entangled.Modes.pair_transpose
#print axioms Entangled.Modes.pair_self
#print axioms Entangled.Modes.pair_add
#print axioms Entangled.Modes.pair_sub
#print axioms Entangled.Modes.pair_smul
#print axioms Entangled.Modes.pair_estimate
#print axioms Entangled.Modes.sub_estimate
#print axioms Entangled.Modes.energy_smul
#print axioms Entangled.Modes.right_gram
#print axioms Entangled.Modes.product_energy
#print axioms Entangled.Modes.small_symmetric
#print axioms Entangled.Modes.small_left
#print axioms Entangled.Modes.small_idempotent
#print axioms Entangled.Modes.small_energy
#print axioms Entangled.Modes.energy_small
#print axioms Entangled.Modes.cut_energy
#print axioms Entangled.Modes.low_bound
#print axioms Entangled.Modes.high_bound
#print axioms Entangled.Modes.nested
#print axioms Entangled.Modes.cut_nested
#print axioms Entangled.Modes.cut_zero
#print axioms Entangled.Modes.intertwine
#print axioms Entangled.Modes.cut_transpose

-- Entangled/LargeSchur.lean
#print axioms Entangled.Modes.schur_normalized
#print axioms Entangled.Modes.Schur.square
#print axioms Entangled.Modes.Schur.spec_le
#print axioms Entangled.Modes.Schur.cut_eq

-- Entangled/LargeSum.lean
#print axioms Entangled.Modes.TriangleData.step
#print axioms Entangled.Modes.TriangleData.terminal
#print axioms Entangled.Modes.short_modes

-- Entangled/LeafEnergy.lean
#print axioms Entangled.Exponential.leafWave_energy
#print axioms Entangled.Exponential.leafSize_energy
#print axioms Entangled.Exponential.leafSize_pair

-- Entangled/LeafEnergyDef.lean
#print axioms Entangled.Exponential.leafWave_measurable
#print axioms Entangled.Exponential.leafShift_measurable
#print axioms Entangled.Exponential.leafSize_measurable

-- Entangled/LeafReduction.lean
#print axioms Entangled.LeafBound.extend
#print axioms Entangled.orient_transverse
#print axioms Entangled.LeafBound.unorient
#print axioms Entangled.orient_pair
#print axioms Entangled.selected_leaf
#print axioms Entangled.leaf_reduction

-- Entangled/LeafTonelli.lean
#print axioms Entangled.Exponential.leaf_tonelli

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

-- Entangled/Maximal.lean
#print axioms Entangled.Maximal.UnitBound.swap
#print axioms Entangled.Maximal.UnitBound.integrable
#print axioms Entangled.Maximal.prob
#print axioms Entangled.Maximal.row_meas
#print axioms Entangled.Maximal.row_nonneg
#print axioms Entangled.Maximal.row_le
#print axioms Entangled.Maximal.W_meas
#print axioms Entangled.Maximal.W_dom
#print axioms Entangled.Maximal.W_mono
#print axioms Entangled.Maximal.W_lo
#print axioms Entangled.Maximal.W_hi
#print axioms Entangled.Maximal.W_pos
#print axioms Entangled.Maximal.W_int
#print axioms Entangled.Maximal.J_nonneg
#print axioms Entangled.Maximal.J_upper
#print axioms Entangled.Maximal.log_cost
#print axioms Entangled.Maximal.R_int
#print axioms Entangled.Maximal.R_formula
#print axioms Entangled.Maximal.row_int
#print axioms Entangled.Maximal.R_row_int
#print axioms Entangled.Maximal.J_le_R
#print axioms Entangled.Maximal.R_step
#print axioms Entangled.Maximal.R_initial
#print axioms Entangled.Maximal.split_pair
#print axioms Entangled.Maximal.conditional_pair
#print axioms Entangled.Maximal.conditional_cell
#print axioms Entangled.Maximal.J_step
#print axioms Entangled.Maximal.R_super

-- Entangled/MaximalBudget.lean
#print axioms Entangled.Maximal.reverse
#print axioms Entangled.Maximal.A_nonneg
#print axioms Entangled.Maximal.A_le_D
#print axioms Entangled.Maximal.D_initial
#print axioms Entangled.Maximal.m_mono
#print axioms Entangled.Maximal.m_lo
#print axioms Entangled.Maximal.m_hi
#print axioms Entangled.Maximal.m_dom
#print axioms Entangled.Maximal.W_mean_le_m
#print axioms Entangled.Maximal.W_swap_mean_le_m
#print axioms Entangled.Maximal.localMax_le
#print axioms Entangled.Maximal.m_cost
#print axioms Entangled.Maximal.budget_nonneg
#print axioms Entangled.Maximal.budget_le_potential
#print axioms Entangled.Maximal.potential_initial
#print axioms Entangled.Maximal.H_ge_one
#print axioms Entangled.Maximal.expect_le_initial
#print axioms Entangled.Maximal.A_step
#print axioms Entangled.Maximal.D_step
#print axioms Entangled.Maximal.potential_step
#print axioms Entangled.Maximal.budget_bound

-- Entangled/MaximalMotion.lean
#print axioms Entangled.Maximal.unit_norm
#print axioms Entangled.Maximal.integral_support
#print axioms Entangled.Maximal.change_nonneg
#print axioms Entangled.Maximal.motion_nonneg
#print axioms Entangled.Maximal.budget_support
#print axioms Entangled.Maximal.change_balance
#print axioms Entangled.Maximal.motion_balance
#print axioms Entangled.Maximal.motion_sum
#print axioms Entangled.Maximal.dyadic_telescope

-- Entangled/MaximalSchur.lean
#print axioms Entangled.Maximal.m_pos
#print axioms Entangled.Maximal.norm_S
#print axioms Entangled.Maximal.S_meas
#print axioms Entangled.Maximal.S_bound
#print axioms Entangled.Maximal.γ_pos
#print axioms Entangled.Maximal.excess_nonneg
#print axioms Entangled.Maximal.γ_int
#print axioms Entangled.Maximal.excess_int
#print axioms Entangled.Maximal.γ_mass
#print axioms Entangled.Maximal.γ_cutoff
#print axioms Entangled.Maximal.cancel_S
#print axioms Entangled.Maximal.cancel_norm
#print axioms Entangled.Maximal.schur_row
#print axioms Entangled.Maximal.schur_col

-- Entangled/MaximalSegment.lean
#print axioms Entangled.Maximal.child_le
#print axioms Entangled.Maximal.row_parent
#print axioms Entangled.Maximal.W_parent
#print axioms Entangled.Maximal.blend_mono
#print axioms Entangled.Maximal.blend_ge
#print axioms Entangled.Maximal.blend_le
#print axioms Entangled.Maximal.row_segment
#print axioms Entangled.Maximal.W_segment_aux
#print axioms Entangled.Maximal.W_segment
#print axioms Entangled.Maximal.W_swap_segment
#print axioms Entangled.Maximal.schur_integrable
#print axioms Entangled.Maximal.density_variation
#print axioms Entangled.Maximal.density_variation_sum

-- Entangled/MaximalSize.lean
#print axioms Entangled.Maximal.square_bound
#print axioms Entangled.Maximal.hs_int
#print axioms Entangled.Maximal.excess_mean
#print axioms Entangled.Maximal.excess_pair
#print axioms Entangled.Maximal.hs_local
#print axioms Entangled.Maximal.joined_ne
#print axioms Entangled.Maximal.square_size
#print axioms Entangled.Maximal.hs_level
#print axioms Entangled.Maximal.hs_restricted

-- Entangled/MaximalWeak.lean
#print axioms Entangled.Maximal.W_cutoff_mono
#print axioms Entangled.Maximal.m_cutoff_mono
#print axioms Entangled.Maximal.row_weak
#print axioms Entangled.Maximal.normalizer_weak

-- Entangled/Mixed.lean
#print axioms Entangled.Spectral.rowLen_bound
#print axioms Entangled.Spectral.weight_bound
#print axioms Entangled.Spectral.mixed_add_left
#print axioms Entangled.Spectral.mixed_add_right
#print axioms Entangled.Spectral.abs_hs_CS
#print axioms Entangled.Spectral.single_error
#print axioms Entangled.Spectral.double_error
#print axioms Entangled.Spectral.abs_three
#print axioms Entangled.Spectral.mixed_flip
#print axioms Entangled.Spectral.single_error_flip
#print axioms Entangled.Spectral.nine_terms
#print axioms Entangled.Spectral.convenient_factor
#print axioms Entangled.Spectral.mixed_trace

-- Entangled/MixedBlock.lean
#print axioms Entangled.Spectral.hsNorm_nonneg
#print axioms Entangled.Spectral.rowLen_nonneg
#print axioms Entangled.Spectral.hsNorm_sq
#print axioms Entangled.Spectral.rowLen_sq
#print axioms Entangled.Spectral.row_cross
#print axioms Entangled.Spectral.rows_CS
#print axioms Entangled.Spectral.hs_CS
#print axioms Entangled.Spectral.triple_row
#print axioms Entangled.Spectral.triple_row_bound
#print axioms Entangled.Spectral.triple_energy
#print axioms Entangled.Spectral.triple_energy'
#print axioms Entangled.Spectral.mixed_comm
#print axioms Entangled.Spectral.mixed_transpose_eq
#print axioms Entangled.Spectral.triple_cross
#print axioms Entangled.Spectral.mixed_as_cross
#print axioms Entangled.Spectral.opposite_sides
#print axioms Entangled.Spectral.same_side

-- Entangled/MixedColumn.lean
#print axioms Entangled.Spectral.word_expand
#print axioms Entangled.Spectral.low_terms
#print axioms Entangled.Spectral.logPair_finset
#print axioms Entangled.Spectral.logPair_sub
#print axioms Entangled.Spectral.logPair_add
#print axioms Entangled.Spectral.edgeCost_nonneg
#print axioms Entangled.Spectral.edgeCost_pair
#print axioms Entangled.Spectral.higher_bound
#print axioms Entangled.Spectral.column_pairing
#print axioms Entangled.Spectral.changed_gram
#print axioms Entangled.Spectral.finite_density_bound
#print axioms Entangled.Spectral.column_lower
#print axioms Entangled.Spectral.twoBlocks_row
#print axioms Entangled.Spectral.column_lower_two

-- Entangled/MixedDyadic.lean
#print axioms Entangled.Spectral.larger_pos
#print axioms Entangled.Spectral.child_sq
#print axioms Entangled.Spectral.child_norm
#print axioms Entangled.Spectral.child_log
#print axioms Entangled.Spectral.child_block
#print axioms Entangled.Spectral.loss_budget
#print axioms Entangled.Spectral.conditional_block
#print axioms Entangled.Spectral.frozen_step

-- Entangled/MixedExpectation.lean
#print axioms Entangled.Spectral.rotated_gram
#print axioms Entangled.Spectral.trace_flip
#print axioms Entangled.Spectral.potential_transpose
#print axioms Entangled.Spectral.corr_center
#print axioms Entangled.Spectral.linear_center
#print axioms Entangled.Spectral.average_increment
#print axioms Entangled.Spectral.column_expectation
#print axioms Entangled.Spectral.column_expectation_two

-- Entangled/MixedInterpolation.lean
#print axioms Entangled.Spectral.hs_energy_mul
#print axioms Entangled.Spectral.hs_energy_sub
#print axioms Entangled.Spectral.hs_energy_smul
#print axioms Entangled.Spectral.weighted_energy
#print axioms Entangled.Spectral.gram_contraction
#print axioms Entangled.Spectral.gram_power
#print axioms Entangled.Spectral.node_energy
#print axioms Entangled.Spectral.tail_energy

-- Entangled/MixedLog.lean
#print axioms Entangled.Spectral.rowSq_nonneg
#print axioms Entangled.Spectral.rowSq_eq
#print axioms Entangled.Spectral.one_le_logSize
#print axioms Entangled.Spectral.log_sq_le_four
#print axioms Entangled.Spectral.spectralLog_nonneg
#print axioms Entangled.Spectral.spectralLog_le
#print axioms Entangled.Spectral.logMatrix_symm
#print axioms Entangled.Spectral.logMatrix_entry
#print axioms Entangled.Spectral.logPair_sum
#print axioms Entangled.Spectral.row_expansion
#print axioms Entangled.Spectral.logMatrix_op
#print axioms Entangled.Spectral.logMatrix_block
#print axioms Entangled.Spectral.logMatrix_row
#print axioms Entangled.Spectral.logMatrix_diag
#print axioms Entangled.Spectral.logMatrix_point

-- Entangled/MixedPolar.lean
#print axioms Entangled.Spectral.density_quadratic
#print axioms Entangled.Spectral.hessian_quadratic
#print axioms Entangled.Spectral.gram_quadratic
#print axioms Entangled.Spectral.polarization_bound
#print axioms Entangled.Spectral.polarized_bound
#print axioms Entangled.Spectral.mixed_coefficient
#print axioms Entangled.Spectral.different_blocks

-- Entangled/MixedRareColumn.lean
#print axioms Entangled.Spectral.jump_symm
#print axioms Entangled.Spectral.jump_aux
#print axioms Entangled.Spectral.jump_eq
#print axioms Entangled.Spectral.jump_quadratic
#print axioms Entangled.Spectral.sandwich_energy
#print axioms Entangled.Spectral.hsDot_quadratic
#print axioms Entangled.Spectral.quadratic_lower
#print axioms Entangled.Spectral.rare_remainder

-- Entangled/MixedRareFinite.lean
#print axioms Entangled.Spectral.allocation_bounds
#print axioms Entangled.Spectral.rare_V_bound
#print axioms Entangled.Spectral.rare_column_aux
#print axioms Entangled.Spectral.exceptional_bound
#print axioms Entangled.Spectral.rare_column

-- Entangled/MixedRareHessian.lean
#print axioms Entangled.Spectral.sandwich_symm
#print axioms Entangled.Spectral.rare_pure
#print axioms Entangled.Spectral.rare_ordinary_pair
#print axioms Entangled.Spectral.rare_ordinary_sum
#print axioms Entangled.Spectral.rare_exceptional_sum
#print axioms Entangled.Spectral.rare_hessian

-- Entangled/MixedRareHigher.lean
#print axioms Entangled.Spectral.hsDot_finset
#print axioms Entangled.Spectral.edgeCost_single
#print axioms Entangled.Spectral.rare_two
#print axioms Entangled.Spectral.rare_higher
#print axioms Entangled.Spectral.rare_high_bound

-- Entangled/MixedRareKernel.lean
#print axioms Entangled.Spectral.kernelEnergy_flip
#print axioms Entangled.Spectral.kernel_main
#print axioms Entangled.Spectral.kernel_error
#print axioms Entangled.Spectral.kernel_three
#print axioms Entangled.Spectral.kernel_bound
#print axioms Entangled.Spectral.kernel_pair

-- Entangled/MixedRareLinear.lean
#print axioms Entangled.Spectral.hsDot_young
#print axioms Entangled.Spectral.hsDot_young_error
#print axioms Entangled.Spectral.hsDot_transpose
#print axioms Entangled.Spectral.energy_gram_eq
#print axioms Entangled.Spectral.rare_factor_pair
#print axioms Entangled.Spectral.rare_factor_tensor
#print axioms Entangled.Spectral.rare_single
#print axioms Entangled.Spectral.rare_single_sum

-- Entangled/MixedRareRow.lean
#print axioms Entangled.Spectral.action_sub
#print axioms Entangled.Spectral.action_symm
#print axioms Entangled.Spectral.action_form
#print axioms Entangled.Spectral.energy_sub_scaled
#print axioms Entangled.Spectral.action_lower
#print axioms Entangled.Spectral.optimizer_eq
#print axioms Entangled.Spectral.optimizer_action
#print axioms Entangled.Spectral.rare_eq
#print axioms Entangled.Spectral.rare_nonneg
#print axioms Entangled.Spectral.square_completion
#print axioms Entangled.Spectral.weighted_product
#print axioms Entangled.Spectral.weighted_action
#print axioms Entangled.Spectral.rare_support
#print axioms Entangled.Spectral.rareLinear_neg
#print axioms Entangled.Spectral.rare_midpoint
#print axioms Entangled.Spectral.hsDot_upper
#print axioms Entangled.Spectral.rare_upper
#print axioms Entangled.Spectral.rare_col
#print axioms Entangled.Spectral.rare_size

-- Entangled/MixedRareSchur.lean
#print axioms Entangled.Spectral.abs_product
#print axioms Entangled.Spectral.row_product
#print axioms Entangled.Spectral.gram_schur
#print axioms Entangled.Spectral.gram_point
#print axioms Entangled.Spectral.product_eq
#print axioms Entangled.Spectral.product_row
#print axioms Entangled.Spectral.product_schur
#print axioms Entangled.Spectral.product_point
#print axioms Entangled.Spectral.product_kernel

-- Entangled/MixedRecover.lean
#print axioms Entangled.Spectral.steps_rate
#print axioms Entangled.Spectral.scaled_tail_energy
#print axioms Entangled.Spectral.gram_cancellation
#print axioms Entangled.Spectral.scaled_edge
#print axioms Entangled.Spectral.recovery_error
#print axioms Entangled.Spectral.recover_row_energy
#print axioms Entangled.Spectral.exceptional_row_cost
#print axioms Entangled.Spectral.recover_midpoint

-- Entangled/MixedResolvent.lean
#print axioms Entangled.Spectral.hsDot_sum
#print axioms Entangled.Spectral.hsDot_self
#print axioms Entangled.Spectral.hsDot_comm
#print axioms Entangled.Spectral.hsDot_cs
#print axioms Entangled.Spectral.hsDot_left
#print axioms Entangled.Spectral.hsDot_right
#print axioms Entangled.Spectral.hsDot_sub
#print axioms Entangled.Spectral.hsDot_add
#print axioms Entangled.Spectral.hsDot_smul
#print axioms Entangled.Spectral.hsDot_sub'
#print axioms Entangled.Spectral.hsDot_add'
#print axioms Entangled.Spectral.hsDot_smul'
#print axioms Entangled.Spectral.opSq.mul
#print axioms Entangled.Spectral.schurBound.flip
#print axioms Entangled.Spectral.schurBound.op
#print axioms Entangled.Spectral.small_of_op
#print axioms Entangled.Spectral.res_symm
#print axioms Entangled.Spectral.res_left
#print axioms Entangled.Spectral.res_right
#print axioms Entangled.Spectral.res_eq
#print axioms Entangled.Spectral.product_comm
#print axioms Entangled.Spectral.product_symm
#print axioms Entangled.Spectral.res_energy

-- Entangled/MixedRow.lean
#print axioms Entangled.Spectral.potential_jensen
#print axioms Entangled.Spectral.weighted_jensen
#print axioms Entangled.Spectral.weightedRows_entry
#print axioms Entangled.Spectral.weightedRows_sq
#print axioms Entangled.Spectral.split_lower
#print axioms Entangled.Spectral.split_upper
#print axioms Entangled.Spectral.split_tilt
#print axioms Entangled.Spectral.tilted_bound
#print axioms Entangled.Spectral.row_split

-- Entangled/MixedStep.lean
#print axioms Entangled.Spectral.conditional_nonneg
#print axioms Entangled.Spectral.conditional_mass
#print axioms Entangled.Spectral.conditional_center
#print axioms Entangled.Spectral.conditional_lift
#print axioms Entangled.Spectral.conditional_increase
#print axioms Entangled.Spectral.edge_column_budget

-- Entangled/MixedTensor.lean
#print axioms Entangled.Spectral.gram_quad
#print axioms Entangled.Spectral.dominated_congr
#print axioms Entangled.Spectral.dominated_right
#print axioms Entangled.Spectral.dominated_half
#print axioms Entangled.Spectral.corr_entry
#print axioms Entangled.Spectral.corr_one
#print axioms Entangled.Spectral.corr_symm
#print axioms Entangled.Spectral.corr_add
#print axioms Entangled.Spectral.grouped_cross
#print axioms Entangled.Spectral.block_gram
#print axioms Entangled.Spectral.grouped_row
#print axioms Entangled.Spectral.grouped_unit
#print axioms Entangled.Spectral.block_row
#print axioms Entangled.Spectral.word_two
#print axioms Entangled.Spectral.triple_gram
#print axioms Entangled.Spectral.one_gram

-- Entangled/MixedTree.lean
#print axioms Entangled.Spectral.potential_bounds
#print axioms Entangled.Spectral.sum_increment
#print axioms Entangled.Spectral.Forest.sum_one
#print axioms Entangled.Spectral.Forest.sum_two

-- Entangled/MixedTwo.lean
#print axioms Entangled.Spectral.child_two
#print axioms Entangled.Spectral.conditional_two
#print axioms Entangled.Spectral.frozen_step_two

-- Entangled/MixedWord.lean
#print axioms Entangled.Spectral.grouped_symm
#print axioms Entangled.Spectral.scale_row
#print axioms Entangled.Spectral.half_triple
#print axioms Entangled.Spectral.word_mixed
#print axioms Entangled.Spectral.word_one
#print axioms Entangled.Spectral.word_pure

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

-- Entangled/Path.lean
#print axioms Entangled.PathDigits.simple_mem
#print axioms Entangled.PathDigits.test_int
#print axioms Entangled.PathDigits.q_ge_one
#print axioms Entangled.PathDigits.ψ_nonneg
#print axioms Entangled.PathDigits.ψ_upper
#print axioms Entangled.PathDigits.ψ_int
#print axioms Entangled.PathDigits.conditional_step
#print axioms Entangled.PathDigits.box_le
#print axioms Entangled.PathDigits.terminal
#print axioms Entangled.PathDigits.weighted
#print axioms Entangled.adjacent_restricted
#print axioms Entangled.adjacent_all

-- Entangled/PathDigits.lean
#print axioms Entangled.PathDigits.prob
#print axioms Entangled.PathDigits.split
#print axioms Entangled.PathDigits.integrate
#print axioms Entangled.PathDigits.cond_nonneg
#print axioms Entangled.PathDigits.cond_leaf
#print axioms Entangled.PathDigits.cond_sum
#print axioms Entangled.PathDigits.cond_prob
#print axioms Entangled.PathDigits.recombine
#print axioms Entangled.PathDigits.cond_integrate
#print axioms Entangled.PathDigits.leaf_int
#print axioms Entangled.PathDigits.density_nonneg
#print axioms Entangled.PathDigits.density_le
#print axioms Entangled.PathDigits.mean_le
#print axioms Entangled.PathDigits.density_child_le
#print axioms Entangled.PathDigits.modulated_variance
#print axioms Entangled.PathDigits.density_meas
#print axioms Entangled.PathDigits.mean_meas
#print axioms Entangled.PathDigits.density_int
#print axioms Entangled.PathDigits.square_prob
#print axioms Entangled.PathDigits.density_level
#print axioms Entangled.PathDigits.integral_telescope

-- Entangled/PathMatching.lean
#print axioms Entangled.matching_integral
#print axioms Entangled.matching_prod_vertices
#print axioms Entangled.many_factor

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

-- Entangled/Scalar.lean
#print axioms Entangled.measurable_scalarPotential
#print axioms Entangled.scalar_log
#print axioms Entangled.scalar_lower
#print axioms Entangled.scalar_upper
#print axioms Entangled.scalar_step

-- Entangled/ScalarBudget.lean
#print axioms Entangled.scalar_restrict

-- Entangled/ScalarLeaf.lean
#print axioms Entangled.edgeResponse_le
#print axioms Entangled.edgeResponse_variance

-- Entangled/ScalarMany.lean
#print axioms Entangled.active_outside
#print axioms Entangled.many_restricted
#print axioms Entangled.dyadic_matching_all

-- Entangled/ScalarMatching.lean
#print axioms Entangled.scalar_tree
#print axioms Entangled.matching_local_CS
#print axioms Entangled.matching_restricted
#print axioms Entangled.matching_all_p

-- Entangled/ScalarProduct.lean
#print axioms Entangled.scalar_product

-- Entangled/ScalarProductWeight.lean
#print axioms Entangled.scalar_product_weighted

-- Entangled/ScalarWide.lean
#print axioms Entangled.wide_tree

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

-- Entangled/Star.lean
#print axioms Entangled.Star.selected_elsewhere
#print axioms Entangled.Star.conditional_bound
#print axioms Entangled.Star.support_bound
#print axioms Entangled.Star.restricted
#print axioms Entangled.star_theorem

-- Entangled/StarDisintegrate.lean
#print axioms Entangled.Star.digit_ae
#print axioms Entangled.Star.disintegrate

-- Entangled/StarFactor.lean
#print axioms Entangled.Star.leaf_ne
#print axioms Entangled.Star.leaf_injective
#print axioms Entangled.Star.projection
#print axioms Entangled.Star.prod_vertices
#print axioms Entangled.Star.response_le
#print axioms Entangled.Star.response_int
#print axioms Entangled.Star.charge_le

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

-- Entangled/TwoAll.lean
#print axioms Entangled.dyadic_two_all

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
