module

import Solution
import Entangled

-- Solution.lean
#print axioms Entangled.continuous_graph_bound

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

-- Entangled/Boxes.lean
#print axioms Entangled.width_pos

-- Entangled/Common.lean
#print axioms Entangled.absIntegral_le
#print axioms Entangled.normProduct_lt_top
#print axioms Entangled.selection_cases
#print axioms Entangled.measurable_edge
#print axioms Entangled.joint_holder

-- Entangled/ConeVariation.lean
#print axioms Entangled.Cone.gradientSize_nonneg
#print axioms Entangled.Cone.measurable_gradientSize
#print axioms Entangled.Cone.Control.gradientSize_bound
#print axioms Entangled.Cone.Control.gradientSize_interval
#print axioms Entangled.Cone.Control.gradientSize_window
#print axioms Entangled.Cone.Control.gradientSize_global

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

-- Entangled/Division.lean
#print axioms Entangled.Transfer.divideAt_smooth
#print axioms Entangled.Transfer.division_near
#print axioms Entangled.Transfer.division_coordinate

-- Entangled/DivisionFar.lean
#print axioms Entangled.Transfer.division_far

-- Entangled/DivisionLine.lean
#print axioms Entangled.Transfer.shrink_apply
#print axioms Entangled.Transfer.shrink_diag
#print axioms Entangled.Transfer.shrink_off
#print axioms Entangled.Transfer.shrink_continuous
#print axioms Entangled.Transfer.shrink_norm
#print axioms Entangled.Transfer.shrink_weight
#print axioms Entangled.Transfer.divideAt_spec

-- Entangled/EdgeVariation.lean
#print axioms Entangled.ContinuousGrid.enlargedMass_measurable
#print axioms Entangled.ContinuousGrid.enlargedMass_projection
#print axioms Entangled.ContinuousGrid.endpointMotion_measurable
#print axioms Entangled.ContinuousGrid.endpointMotion_projection
#print axioms Entangled.ContinuousGrid.endpointMotion_window
#print axioms Entangled.ContinuousGrid.normalMotion_measurable
#print axioms Entangled.ContinuousGrid.normalMotion_window
#print axioms Entangled.ContinuousGrid.allEndpointMotion_window
#print axioms Entangled.ContinuousGrid.affine_motion_eq
#print axioms Entangled.ContinuousGrid.affine_motion_window

-- Entangled/EnlargedCells.lean
#print axioms Entangled.ContinuousGrid.cellDirection_mul
#print axioms Entangled.ContinuousGrid.gaussianCell_le_enlarged
#print axioms Entangled.ContinuousGrid.gaussianCell_direction_sq
#print axioms Entangled.ContinuousGrid.gaussianCell_second_le_enlarged
#print axioms Entangled.ContinuousGrid.enlargedMass_cell
#print axioms Entangled.ContinuousGrid.gaussianCell_direction_sq_grid
#print axioms Entangled.ContinuousGrid.gaussianCell_second_le_enlarged_grid

-- Entangled/EnlargedDensity.lean
#print axioms Entangled.Heat.enlarged_pos
#print axioms Entangled.Heat.enlarged_measurable
#print axioms Entangled.Heat.enlarged_rescale
#print axioms Entangled.Heat.enlarged_integrable
#print axioms Entangled.Heat.enlarged_mass
#print axioms Entangled.Heat.enlarged_scale
#print axioms Entangled.Heat.gaussian_moment_le_enlarged
#print axioms Entangled.Heat.gaussian_le_enlarged

-- Entangled/EnlargedExcess.lean
#print axioms Entangled.Heat.excess_of_weak
#print axioms Entangled.Heat.enlarged_excess

-- Entangled/EnlargedWeak.lean
#print axioms Entangled.Heat.enlarged_of_ball_bounds
#print axioms Entangled.Heat.weak_balls
#print axioms Entangled.Heat.enlarged_weak

-- Entangled/ExponentialDef.lean
#print axioms Entangled.Exponential.measurable_W
#print axioms Entangled.Exponential.abs_W
#print axioms Entangled.Exponential.W_le_one
#print axioms Entangled.Exponential.integrable_exp_abs
#print axioms Entangled.Exponential.integrable_W
#print axioms Entangled.Exponential.integrable_W_complex
#print axioms Entangled.Exponential.memLp_W

-- Entangled/Extension.lean
#print axioms Entangled.lpRestrictedToStrong

-- Entangled/FrequencyLimit.lean
#print axioms Entangled.Transfer.ae_hasSum_of_fourier
#print axioms Entangled.Transfer.piFourier_convolution
#print axioms Entangled.Transfer.ae_hasSum_of_piFourier
#print axioms Entangled.Transfer.spatialSeries_of_symbols

-- Entangled/GeneralKernels.lean
#print axioms Entangled.Transfer.spatialSeries_controlled
#print axioms Entangled.Transfer.expansion_bounded
#print axioms Entangled.ContinuousGrid.theoremTwo_of_real_windows

-- Entangled/GraphArms.lean
#print axioms Entangled.ContinuousGrid.WindowData.armsCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.cost_test

-- Entangled/GraphArmsBlock.lean
#print axioms Entangled.ContinuousGrid.Arms.chosen_touch
#print axioms Entangled.ContinuousGrid.Arms.other_injective
#print axioms Entangled.ContinuousGrid.Arms.other_touch
#print axioms Entangled.ContinuousGrid.Arms.other_ne
#print axioms Entangled.ContinuousGrid.Arms.other_none
#print axioms Entangled.ContinuousGrid.Arms.other_some
#print axioms Entangled.ContinuousGrid.Arms.disjoint

-- Entangled/GraphArmsCost.lean
#print axioms Entangled.Atom.Triangle.mat_transpose

-- Entangled/GraphArmsMarginal.lean
#print axioms Entangled.ContinuousGrid.Arms.left_other
#print axioms Entangled.ContinuousGrid.Arms.right_other
#print axioms Entangled.ContinuousGrid.Arms.left_bound
#print axioms Entangled.ContinuousGrid.Arms.right_bound

-- Entangled/GraphArmsOrder.lean
#print axioms Entangled.ContinuousGrid.WindowData.gram_left
#print axioms Entangled.ContinuousGrid.WindowData.gram_right
#print axioms Entangled.ContinuousGrid.WindowData.cost_bound

-- Entangled/GraphArmsOutside.lean
#print axioms Entangled.ContinuousGrid.WindowData.arm_side_kernel
#print axioms Entangled.ContinuousGrid.WindowData.arm_insertion
#print axioms Entangled.ContinuousGrid.WindowData.arm_product
#print axioms Entangled.ContinuousGrid.WindowData.arm_op
#print axioms Entangled.ContinuousGrid.WindowData.gram_group
#print axioms Entangled.ContinuousGrid.WindowData.gram_outside

-- Entangled/GraphBands.lean
#print axioms Entangled.ContinuousGrid.WindowData.normal_entry
#print axioms Entangled.ContinuousGrid.WindowData.outside_entry
#print axioms Entangled.ContinuousGrid.WindowData.six_bands
#print axioms Entangled.ContinuousGrid.WindowData.exterior_test

-- Entangled/GraphBudget.lean
#print axioms Entangled.ContinuousGrid.highCost_nonneg
#print axioms Entangled.ContinuousGrid.high_majorant
#print axioms Entangled.ContinuousGrid.WindowData.cap_pos
#print axioms Entangled.ContinuousGrid.WindowData.bandCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.shortCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.six_loss
#print axioms Entangled.ContinuousGrid.WindowData.short_loss

-- Entangled/GraphCharge.lean
#print axioms Entangled.ContinuousGrid.WindowData.incidentCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.complementary_test
#print axioms Entangled.ContinuousGrid.WindowData.incident_test

-- Entangled/GraphCompletion.lean
#print axioms Entangled.evaluation_set
#print axioms Entangled.AdmissibleAE.version
#print axioms Entangled.scaleCost_ae_eq
#print axioms Entangled.AdmissibleAE.measurable_centers
#print axioms Entangled.AdmissibleAE.measurable_scales
#print axioms Entangled.theoremTwoAE_of_theoremTwo

-- Entangled/GraphConclusion.lean
#print axioms Entangled.ContinuousGrid.WindowData.graphCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.graph_tests
#print axioms Entangled.ContinuousGrid.real_graph_windows
#print axioms Entangled.ContinuousGrid.gaussian_bound

-- Entangled/GraphGram.lean
#print axioms Entangled.Spectral.gramOrder.join
#print axioms Entangled.Spectral.inverse_normal
#print axioms Entangled.Spectral.row_inverse_le
#print axioms Entangled.Spectral.row_inverse_eq
#print axioms Entangled.Spectral.row_inverse_order
#print axioms Entangled.Spectral.rowDensity_transpose
#print axioms Entangled.Spectral.rowDensity_inverse
#print axioms Entangled.Spectral.rowDensity_order
#print axioms Entangled.Spectral.rowHessian_gramOrder

-- Entangled/GraphHigh.lean
#print axioms Entangled.ContinuousGrid.WindowData.highA_test
#print axioms Entangled.ContinuousGrid.WindowData.highC_test

-- Entangled/GraphHighBase.lean
#print axioms Entangled.ContinuousGrid.WindowData.highA_eq
#print axioms Entangled.ContinuousGrid.WindowData.highC_eq
#print axioms Entangled.ContinuousGrid.WindowData.highA_measurable
#print axioms Entangled.ContinuousGrid.WindowData.highC_measurable
#print axioms Entangled.ContinuousGrid.WindowData.highA_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.highC_nonneg

-- Entangled/GraphHighFactor.lean
#print axioms Entangled.Atom.Triangle.High.outside_weight
#print axioms Entangled.Atom.Triangle.High.cycle
#print axioms Entangled.Atom.Triangle.High.left_cycle
#print axioms Entangled.Atom.Triangle.High.starA_eq
#print axioms Entangled.Atom.Triangle.High.starC_eq

-- Entangled/GraphHighIdent.lean
#print axioms Entangled.Atom.Triangle.Local.high_first
#print axioms Entangled.Atom.Triangle.Local.high_third

-- Entangled/GraphHighMeasure.lean
#print axioms Entangled.Atom.Triangle.High.two_mass
#print axioms Entangled.Atom.Triangle.High.split_mass
#print axioms Entangled.Atom.Triangle.High.outer_two
#print axioms Entangled.Atom.Triangle.High.outer_block

-- Entangled/GraphHighRows.lean
#print axioms Entangled.ContinuousGrid.WindowData.high_outer
#print axioms Entangled.ContinuousGrid.WindowData.high_omitted
#print axioms Entangled.ContinuousGrid.WindowData.high_away

-- Entangled/GraphHighStar.lean
#print axioms Entangled.Atom.Triangle.High.side_flip
#print axioms Entangled.Atom.Triangle.High.mat_flip
#print axioms Entangled.Atom.Triangle.High.row_edges
#print axioms Entangled.Atom.Triangle.High.row_expand
#print axioms Entangled.Atom.Triangle.High.row_product
#print axioms Entangled.Atom.Triangle.High.row_square

-- Entangled/GraphInc.lean
#print axioms Entangled.Atom.Triangle.Local.incidence_x
#print axioms Entangled.Atom.Triangle.Local.incidence_z
#print axioms Entangled.Atom.Triangle.Local.incidence_F
#print axioms Entangled.Atom.Triangle.Local.incidence_J
#print axioms Entangled.Atom.Triangle.Local.incidence_W
#print axioms Entangled.Atom.Triangle.Local.normal_sum
#print axioms Entangled.Atom.Triangle.Local.incidence_eq

-- Entangled/GraphIncData.lean
#print axioms Entangled.Atom.Triangle.Local.normal_bound
#print axioms Entangled.Atom.Triangle.Local.normal_control
#print axioms Entangled.Atom.Triangle.Local.normal_weight
#print axioms Entangled.Atom.Triangle.Local.inside_left_mass
#print axioms Entangled.Atom.Triangle.Local.inside_right_mass
#print axioms Entangled.Atom.Triangle.Local.inside_marginals

-- Entangled/GraphIncScale.lean
#print axioms Entangled.Atom.Triangle.Local.normal_restore
#print axioms Entangled.Atom.Triangle.Local.normal_except
#print axioms Entangled.Atom.Triangle.Local.normal_mat
#print axioms Entangled.Atom.Triangle.Local.normal_link_restore
#print axioms Entangled.Atom.Triangle.Local.normal_third
#print axioms Entangled.Atom.Triangle.Local.normal_multiplier_restore
#print axioms Entangled.Atom.Triangle.Local.normal_block_restore
#print axioms Entangled.Atom.Triangle.Local.normal_block_third

-- Entangled/GraphIncWeight.lean
#print axioms Entangled.Atom.Triangle.Local.normal_schur
#print axioms Entangled.Atom.Triangle.Local.incWeight_le
#print axioms Entangled.Atom.Triangle.Local.incWeight_mask
#print axioms Entangled.Atom.Triangle.Local.incU_bound
#print axioms Entangled.Atom.Triangle.Local.incWeight_marginal
#print axioms Entangled.Atom.Triangle.Local.incWeight_sum

-- Entangled/GraphMain.lean
#print axioms Entangled.ContinuousGrid.WindowData.main_test

-- Entangled/GraphMainAttach.lean
#print axioms Entangled.Spectral.gram_attach

-- Entangled/GraphMainBudget.lean
#print axioms Entangled.ContinuousGrid.WindowData.mainCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.main_join_majorant

-- Entangled/GraphMainMass.lean
#print axioms Entangled.Atom.Triangle.Local.inside_marginal

-- Entangled/GraphMainPoint.lean
#print axioms Entangled.ContinuousGrid.WindowData.main_disjoint
#print axioms Entangled.ContinuousGrid.WindowData.gram_main_attached
#print axioms Entangled.ContinuousGrid.WindowData.main_point

-- Entangled/GraphMainSingle.lean
#print axioms Entangled.ContinuousGrid.main_arm_exists
#print axioms Entangled.ContinuousGrid.WindowData.main_arm_kernel
#print axioms Entangled.ContinuousGrid.WindowData.gram_main_arm

-- Entangled/GraphMajorant.lean
#print axioms Entangled.ContinuousGrid.Majorant.of_diagonal
#print axioms Entangled.ContinuousGrid.Majorant.mono
#print axioms Entangled.ContinuousGrid.Majorant.le
#print axioms Entangled.ContinuousGrid.Majorant.add
#print axioms Entangled.ContinuousGrid.Majorant.mul
#print axioms Entangled.ContinuousGrid.Majorant.ennreal

-- Entangled/GraphPair.lean
#print axioms Entangled.ContinuousGrid.WindowData.exteriorFlag_ok
#print axioms Entangled.ContinuousGrid.WindowData.row_outer
#print axioms Entangled.ContinuousGrid.WindowData.pair_omit
#print axioms Entangled.ContinuousGrid.WindowData.pair_row
#print axioms Entangled.ContinuousGrid.WindowData.pair_test

-- Entangled/GraphPairLocal.lean
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_plain
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_remove
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_left
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_right
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_cross

-- Entangled/GraphPairMarginal.lean
#print axioms Entangled.ContinuousGrid.PairMass.marginal_bound
#print axioms Entangled.ContinuousGrid.PairMass.replaced_total
#print axioms Entangled.ContinuousGrid.PairMass.remove_weight

-- Entangled/GraphPairOuter.lean
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_measurable

-- Entangled/GraphPairRows.lean
#print axioms Entangled.ContinuousGrid.WindowData.pairCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_majorant
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_integral

-- Entangled/GraphPairStar.lean
#print axioms Entangled.ContinuousGrid.IncidentBlock.full_whole
#print axioms Entangled.ContinuousGrid.IncidentBlock.inhabited
#print axioms Entangled.ContinuousGrid.IncidentBlock.whole_product
#print axioms Entangled.ContinuousGrid.WindowData.arm_updated
#print axioms Entangled.ContinuousGrid.WindowData.whole_star_eq
#print axioms Entangled.ContinuousGrid.WindowData.outerMass_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.outerMass_total
#print axioms Entangled.ContinuousGrid.WindowData.outerMass_eq
#print axioms Entangled.ContinuousGrid.WindowData.outerRow_sum

-- Entangled/GraphPairWeight.lean
#print axioms Entangled.ContinuousGrid.weighted_peel
#print axioms Entangled.ContinuousGrid.WindowData.squareAt_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.weighted_starSquare

-- Entangled/GraphReorder.lean
#print axioms Entangled.Joined.flip
#print axioms Entangled.Atom.Triangle.reorder

-- Entangled/GraphScale.lean
#print axioms Entangled.ContinuousGrid.WindowData.K_one
#print axioms Entangled.ContinuousGrid.WindowData.bandScale_bounds
#print axioms Entangled.ContinuousGrid.WindowData.exterior_band
#print axioms Entangled.ContinuousGrid.WindowData.high_band
#print axioms Entangled.ContinuousGrid.WindowData.bandScale_log
#print axioms Entangled.ContinuousGrid.WindowData.band_loss
#print axioms Entangled.ContinuousGrid.WindowData.area_ge_zero
#print axioms Entangled.ContinuousGrid.WindowData.fifth_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.high_loss

-- Entangled/GraphShort.lean
#print axioms Entangled.Modes.short_majorized
#print axioms Entangled.Modes.incident_majorized

-- Entangled/GraphSix.lean
#print axioms Entangled.ContinuousGrid.Arms.model_six
#print axioms Entangled.ContinuousGrid.Arms.model_last
#print axioms Entangled.ContinuousGrid.Arms.six_majorant

-- Entangled/GraphWindows.lean
#print axioms Entangled.ContinuousGrid.WindowData.inside_last
#print axioms Entangled.ContinuousGrid.WindowData.inside_six
#print axioms Entangled.ContinuousGrid.WindowData.exterior_six
#print axioms Entangled.ContinuousGrid.WindowData.sum_exterior
#print axioms Entangled.ContinuousGrid.WindowData.sum_incident

-- Entangled/Green.lean
#print axioms Entangled.Green.integrable_P
#print axioms Entangled.Green.smooth_deriv
#print axioms Entangled.Green.odd_deriv
#print axioms Entangled.Green.smooth_difference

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

-- Entangled/GridTransfer.lean
#print axioms Entangled.ContinuousGrid.values_measurable
#print axioms Entangled.ContinuousGrid.values_le
#print axioms Entangled.ContinuousGrid.values_inputs
#print axioms Entangled.ContinuousGrid.scales_of_windows
#print axioms Entangled.ContinuousGrid.tests_of_shift
#print axioms Entangled.ContinuousGrid.theoremTwo_of_shift_tests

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

-- Entangled/MixedDivision.lean
#print axioms Entangled.Transfer.fourier_factor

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

-- Entangled/MixedWord.lean
#print axioms Entangled.Spectral.grouped_symm
#print axioms Entangled.Spectral.scale_row
#print axioms Entangled.Spectral.half_triple
#print axioms Entangled.Spectral.word_mixed
#print axioms Entangled.Spectral.word_one
#print axioms Entangled.Spectral.word_pure

-- Entangled/MoveAxis.lean
#print axioms Entangled.Motion.Axis.nonneg
#print axioms Entangled.Motion.Axis.mass
#print axioms Entangled.Motion.Axis.second
#print axioms Entangled.Motion.Axis.travel
#print axioms Entangled.Motion.Axis.joint
#print axioms Entangled.Motion.Axis.insert_cost

-- Entangled/MoveBlock.lean
#print axioms Entangled.Motion.Block.control

-- Entangled/MoveCone.lean
#print axioms Entangled.Motion.along_deriv
#print axioms Entangled.Motion.slope_bound
#print axioms Entangled.Motion.slope_relative
#print axioms Entangled.Motion.Velocity.bound
#print axioms Entangled.Motion.cone_motion
#print axioms Entangled.Motion.cone_speed

-- Entangled/MoveEdge.lean
#print axioms Entangled.ContinuousGrid.varianceMass_fibre
#print axioms Entangled.ContinuousGrid.varianceMass_nonneg
#print axioms Entangled.ContinuousGrid.varianceMass_sum
#print axioms Entangled.ContinuousGrid.varianceMass_le_enlarged
#print axioms Entangled.ContinuousGrid.varianceMass_two
#print axioms Entangled.ContinuousGrid.ShiftWeights.massAt_two
#print axioms Entangled.ContinuousGrid.ShiftWeights.massAt_nonneg
#print axioms Entangled.ContinuousGrid.ShiftWeights.boundedAt_le
#print axioms Entangled.ContinuousGrid.ShiftWeights.edgeHS_eq
#print axioms Entangled.ContinuousGrid.cone_massAt_total

-- Entangled/MoveEdgeBudget.lean
#print axioms Entangled.ContinuousGrid.cone_excess_le
#print axioms Entangled.ContinuousGrid.edgeHS_cone
#print axioms Entangled.ContinuousGrid.edgeBudget_finite
#print axioms Entangled.ContinuousGrid.edgeHS_budget
#print axioms Entangled.ContinuousGrid.boundedHS_budget

-- Entangled/MoveEdgeCurve.lean
#print axioms Entangled.ContinuousGrid.IncidentBlock.other_ne_row
#print axioms Entangled.ContinuousGrid.IncidentBlock.endpoints
#print axioms Entangled.ContinuousGrid.IncidentBlock.other_injective
#print axioms Entangled.ContinuousGrid.IncidentBlock.raw_bound
#print axioms Entangled.ContinuousGrid.IncidentBlock.mark_eq_some
#print axioms Entangled.ContinuousGrid.IncidentBlock.kernel_coneCurve

-- Entangled/MoveEdgeIntegral.lean
#print axioms Entangled.Spectral.measurable_potential_of_entries
#print axioms Entangled.ContinuousGrid.WindowData.star_measurable
#print axioms Entangled.ContinuousGrid.WindowData.star_integral
#print axioms Entangled.ContinuousGrid.WindowData.join_integral

-- Entangled/MoveEdgeLocal.lean
#print axioms Entangled.ContinuousGrid.varianceHS_nonneg
#print axioms Entangled.ContinuousGrid.varianceHS_le
#print axioms Entangled.ContinuousGrid.ShiftWeights.test_change
#print axioms Entangled.ContinuousGrid.ShiftWeights.edgeHS_local

-- Entangled/MoveEdgeProjection.lean
#print axioms Entangled.ContinuousGrid.variance_product_projection
#print axioms Entangled.ContinuousGrid.varianceHS_bound

-- Entangled/MoveEdgeStar.lean
#print axioms Entangled.ContinuousGrid.starCoeff_pos
#print axioms Entangled.ContinuousGrid.starLog_nonneg
#print axioms Entangled.ContinuousGrid.IncidentBlock.kernel_bound
#print axioms Entangled.ContinuousGrid.IncidentBlock.oriented_energy
#print axioms Entangled.ContinuousGrid.IncidentBlock.energy_le
#print axioms Entangled.ContinuousGrid.IncidentBlock.energy_edge
#print axioms Entangled.ContinuousGrid.IncidentBlock.potential_edge
#print axioms Entangled.ContinuousGrid.IncidentBlock.join_edge
#print axioms Entangled.ContinuousGrid.WindowData.edge_components_measurable
#print axioms Entangled.ContinuousGrid.WindowData.bounded_edge_measurable
#print axioms Entangled.ContinuousGrid.WindowData.star_endpoint
#print axioms Entangled.ContinuousGrid.WindowData.join_endpoint

-- Entangled/MoveEdgeWindow.lean
#print axioms Entangled.ContinuousGrid.allEdgeBudget_finite
#print axioms Entangled.ContinuousGrid.WindowData.area_cutoff_half
#print axioms Entangled.ContinuousGrid.WindowData.area_cutoff
#print axioms Entangled.ContinuousGrid.WindowData.cutoff_half
#print axioms Entangled.ContinuousGrid.WindowData.H_ge_one
#print axioms Entangled.ContinuousGrid.WindowData.log_cost
#print axioms Entangled.ContinuousGrid.WindowData.edge_cost_le
#print axioms Entangled.ContinuousGrid.WindowData.bounded_edge

-- Entangled/MoveFactor.lean
#print axioms Entangled.Motion.Weights.radius_sq
#print axioms Entangled.Motion.Weights.scaled_le
#print axioms Entangled.Motion.Weights.scaledFactor_identity

-- Entangled/MoveLog.lean
#print axioms Entangled.Spectral.potential_bounds
#print axioms Entangled.Spectral.logSize_budget
#print axioms Entangled.Spectral.potential_size
#print axioms Entangled.Spectral.logMatrix_column
#print axioms Entangled.Spectral.LogControl.row
#print axioms Entangled.Spectral.LogControl.col
#print axioms Entangled.Spectral.LogControl.size
#print axioms Entangled.Spectral.LogControl.row_abs
#print axioms Entangled.Spectral.LogControl.col_abs
#print axioms Entangled.Spectral.LogControl.pairing
#print axioms Entangled.Spectral.LogControl.plain_pairing
#print axioms Entangled.Spectral.LogControl.mixed_pairing
#print axioms Entangled.Spectral.LogControl.first_pairing
#print axioms Entangled.Spectral.LogControl.variation_energy

-- Entangled/MoveLogBounds.lean
#print axioms Entangled.Spectral.logPair_hs
#print axioms Entangled.Spectral.logPair_symmetric
#print axioms Entangled.Spectral.logPair_gramMove
#print axioms Entangled.Spectral.gramHessian_gramMove
#print axioms Entangled.Spectral.logPair_corr
#print axioms Entangled.Spectral.logPair_corrMove
#print axioms Entangled.Spectral.LogControl.plain_coeff
#print axioms Entangled.Spectral.LogControl.polar_coeff
#print axioms Entangled.Spectral.LogControl.mixed_coeff

-- Entangled/MoveLogCalc.lean
#print axioms Entangled.Spectral.gramMove_deriv
#print axioms Entangled.Spectral.corrMove_deriv
#print axioms Entangled.Spectral.log_motion_deriv
#print axioms Entangled.Spectral.log_motion_mixed_deriv
#print axioms Entangled.Spectral.LogControl.plain_motion
#print axioms Entangled.Spectral.LogControl.mixed_motion

-- Entangled/MoveLogSize.lean
#print axioms Entangled.Spectral.massBlock_energy
#print axioms Entangled.Spectral.matrixOf_energy
#print axioms Entangled.Spectral.massBlock_size
#print axioms Entangled.Spectral.massBlock_edge
#print axioms Entangled.Spectral.potential_budget
#print axioms Entangled.Spectral.massBlock_potential
#print axioms Entangled.Spectral.massBlock_join_potential

-- Entangled/MoveLogVariation.lean
#print axioms Entangled.Spectral.polarization_self
#print axioms Entangled.Spectral.weightedColumns_zero
#print axioms Entangled.Spectral.gramMeasure_near
#print axioms Entangled.Spectral.potential_measure_first
#print axioms Entangled.Spectral.potential_measure_second
#print axioms Entangled.Spectral.LogControl.mixed_motion_deriv

-- Entangled/MovePathAxes.lean
#print axioms Entangled.ContinuousGrid.pathSlice_allowed
#print axioms Entangled.ContinuousGrid.pathAux_r
#print axioms Entangled.ContinuousGrid.pathAux_none
#print axioms Entangled.ContinuousGrid.pathAux_some

-- Entangled/MovePathBound.lean
#print axioms Entangled.Spectral.moveDual_decompose
#print axioms Entangled.Spectral.move_path_bound

-- Entangled/MovePathCone.lean
#print axioms Entangled.ContinuousGrid.insertion_direction
#print axioms Entangled.ContinuousGrid.insertion_zero
#print axioms Entangled.ContinuousGrid.cone_path_schur
#print axioms Entangled.ContinuousGrid.cone_path_insertions
#print axioms Entangled.ContinuousGrid.cone_path_move

-- Entangled/MovePathCurve.lean
#print axioms Entangled.ContinuousGrid.coneCurve_mass
#print axioms Entangled.ContinuousGrid.coneCurve_massAt
#print axioms Entangled.ContinuousGrid.coneCurve_radius

-- Entangled/MovePathEntries.lean
#print axioms Entangled.ContinuousGrid.pathMatrix_eq_normEdge
#print axioms Entangled.ContinuousGrid.massBlock_eq_normBlock
#print axioms Entangled.ContinuousGrid.IncidentBlock.ordinary_vertices
#print axioms Entangled.ContinuousGrid.IncidentBlock.op_eq_normBlock

-- Entangled/MovePathIntegral.lean
#print axioms Entangled.ContinuousGrid.WindowData.pathError_le
#print axioms Entangled.ContinuousGrid.WindowData.resolvent_cone_errors
#print axioms Entangled.ContinuousGrid.WindowData.resolvent_cone_errors_sup

-- Entangled/MovePathMass.lean
#print axioms Entangled.ContinuousGrid.cellMeasure_ne_zero
#print axioms Entangled.ContinuousGrid.varianceMass_pos
#print axioms Entangled.ContinuousGrid.direction_mass_le
#print axioms Entangled.ContinuousGrid.ShiftWeights.massAt_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.path_entry
#print axioms Entangled.ContinuousGrid.cone_path_row
#print axioms Entangled.ContinuousGrid.cone_path_col

-- Entangled/MovePathMotion.lean
#print axioms Entangled.ContinuousGrid.coneCurve_aux
#print axioms Entangled.ContinuousGrid.cone_resolvent_motion

-- Entangled/MovePathSize.lean
#print axioms Entangled.Spectral.rare_size_scaled
#print axioms Entangled.Spectral.rowSq_from_mass
#print axioms Entangled.ContinuousGrid.path_mass_cancel
#print axioms Entangled.ContinuousGrid.path_size_local
#print axioms Entangled.ContinuousGrid.path_projection
#print axioms Entangled.ContinuousGrid.path_size_bound

-- Entangled/MovePathWindow.lean
#print axioms Entangled.Spectral.massBlock_path_entry
#print axioms Entangled.Spectral.massBlock_path_row
#print axioms Entangled.ContinuousGrid.WindowData.resolvent_endpoint

-- Entangled/MoveResolvent.lean
#print axioms Entangled.Spectral.MoveDual.density_deriv
#print axioms Entangled.Spectral.MoveDual.density_pos
#print axioms Entangled.Spectral.MoveDual.measure_unit_near
#print axioms Entangled.Motion.Weights.movingRare_eq
#print axioms Entangled.Motion.Weights.movingRare_deriv
#print axioms Entangled.Motion.Weights.movingRare_mixed_deriv
#print axioms Entangled.Motion.Weights.movingRare_bound
#print axioms Entangled.Motion.Weights.movingRare_mixed_bound

-- Entangled/MoveResolventBound.lean
#print axioms Entangled.Spectral.MoveDual.velocity_bound
#print axioms Entangled.Spectral.MoveDual.mixed_bound

-- Entangled/MoveResolventCalc.lean
#print axioms Entangled.Spectral.MoveDual.entry
#print axioms Entangled.Spectral.MoveDual.of_entry
#print axioms Entangled.Spectral.MoveDual.dot
#print axioms Entangled.Spectral.MoveDual.product
#print axioms Entangled.Spectral.MoveDual.left
#print axioms Entangled.Spectral.MoveDual.right
#print axioms Entangled.Spectral.MoveDual.diag
#print axioms Entangled.Spectral.MoveDual.inverse

-- Entangled/MoveResolventChange.lean
#print axioms Entangled.Motion.Weights.scaledEdge_eq
#print axioms Entangled.Motion.Weights.scaledBlock_eq
#print axioms Entangled.Motion.Weights.movingRare_entries

-- Entangled/MoveResolventCone.lean
#print axioms Entangled.Motion.Weights.movingRare_insert
#print axioms Entangled.ContinuousGrid.cone_resolvent_entries

-- Entangled/MoveResolventDual.lean
#print axioms Entangled.Spectral.MoveDual.solve_deriv
#print axioms Entangled.Spectral.MoveDual.solve_fixed
#print axioms Entangled.Spectral.MoveDual.quad_deriv
#print axioms Entangled.Spectral.MoveDual.dot_fixed
#print axioms Entangled.Spectral.MoveDual.motion_deriv
#print axioms Entangled.Spectral.MoveDual.mixed_deriv

-- Entangled/MoveResolventModel.lean
#print axioms Entangled.Spectral.MoveDual.measure_zero
#print axioms Entangled.Spectral.MoveDual.normal_symm
#print axioms Entangled.Spectral.MoveDual.insertion_symm
#print axioms Entangled.Spectral.MoveDual.unit_normal
#print axioms Entangled.Spectral.MoveDual.inv_normal
#print axioms Entangled.Spectral.MoveDual.opt
#print axioms Entangled.Spectral.MoveDual.value_base
#print axioms Entangled.Spectral.MoveDual.adjoint
#print axioms Entangled.Spectral.MoveDual.d_normal
#print axioms Entangled.Spectral.MoveDual.d_insertion
#print axioms Entangled.Spectral.MoveDual.first_spec

-- Entangled/MoveResolventScale.lean
#print axioms Entangled.Spectral.MoveDual.res_left_unit
#print axioms Entangled.Spectral.MoveDual.optimizer_action_unit
#print axioms Entangled.Spectral.MoveDual.scale

-- Entangled/MoveResolventVariation.lean
#print axioms Entangled.Spectral.MoveDual.value_deriv
#print axioms Entangled.Spectral.MoveDual.first_deriv

-- Entangled/MoveResolventWeights.lean
#print axioms Entangled.Motion.Weights.inverseRatio_zero
#print axioms Entangled.Motion.Weights.directRatio_zero
#print axioms Entangled.Motion.Weights.inverseRatio_deriv
#print axioms Entangled.Motion.Weights.directRatio_deriv
#print axioms Entangled.Motion.Weights.logDot_le
#print axioms Entangled.Motion.Weights.unit_near
#print axioms Entangled.Motion.Weights.resolvent_deriv
#print axioms Entangled.Motion.Weights.resolvent_mixed_deriv
#print axioms Entangled.Motion.Weights.resolvent_bound
#print axioms Entangled.Motion.Weights.resolvent_mixed_bound

-- Entangled/MoveScalar.lean
#print axioms Entangled.ContinuousGrid.Reference.scalar_size
#print axioms Entangled.ContinuousGrid.Reference.scalar_nonneg
#print axioms Entangled.ContinuousGrid.Reference.scalar_eq_triple
#print axioms Entangled.ContinuousGrid.Reference.scalarTriple_le
#print axioms Entangled.ContinuousGrid.Reference.scalarTriple_deriv
#print axioms Entangled.ContinuousGrid.Reference.scalar_first_variation
#print axioms Entangled.ContinuousGrid.Reference.scalarTriple_motion
#print axioms Entangled.ContinuousGrid.Reference.scalar_motion
#print axioms Entangled.ContinuousGrid.Reference.scalar_mixed_motion

-- Entangled/MoveScalarBudget.lean
#print axioms Entangled.ContinuousGrid.scalarEdge_budget
#print axioms Entangled.ContinuousGrid.scalarEdge_original

-- Entangled/MoveScalarCone.lean
#print axioms Entangled.ContinuousGrid.WindowData.massAlong_zero
#print axioms Entangled.ContinuousGrid.WindowData.densityAlong_mass
#print axioms Entangled.ContinuousGrid.WindowData.cone_path_ae
#print axioms Entangled.ContinuousGrid.WindowData.scalar_cone_ae
#print axioms Entangled.ContinuousGrid.WindowData.scalar_cone_errors_sup
#print axioms Entangled.ContinuousGrid.WindowData.scalar_cone_errors

-- Entangled/MoveScalarGrid.lean
#print axioms Entangled.ContinuousGrid.Reference.signed_cell_le
#print axioms Entangled.ContinuousGrid.Reference.scalar_grid_motion

-- Entangled/MoveScalarIntegral.lean
#print axioms Entangled.ContinuousGrid.integrate_motion_sup
#print axioms Entangled.ContinuousGrid.integrate_motion_bound
#print axioms Entangled.ContinuousGrid.scalarMotionError_le
#print axioms Entangled.ContinuousGrid.scalarMotion_integral

-- Entangled/MoveScalarRegular.lean
#print axioms Entangled.Motion.regular_ae
#print axioms Entangled.Motion.regular_shift_ae

-- Entangled/MoveScalarSize.lean
#print axioms Entangled.ContinuousGrid.ShiftWeights.scalarEdge_nonneg
#print axioms Entangled.ContinuousGrid.ShiftWeights.scalarEdge_le
#print axioms Entangled.ContinuousGrid.cone_scalar_edge

-- Entangled/MoveScalarWeights.lean
#print axioms Entangled.Motion.Weights.scalar_motion

-- Entangled/MoveScalarWindow.lean
#print axioms Entangled.ContinuousGrid.WindowData.scalar_endpoint
#print axioms Entangled.ContinuousGrid.WindowData.motion_cost_le
#print axioms Entangled.ContinuousGrid.WindowData.scalar_errors

-- Entangled/MoveStar.lean
#print axioms Entangled.Motion.Weights.star_eq
#print axioms Entangled.Motion.Weights.star_near
#print axioms Entangled.Motion.Weights.columns_speed
#print axioms Entangled.Motion.Block.plain
#print axioms Entangled.Motion.Block.mixed

-- Entangled/MoveStarError.lean
#print axioms Entangled.Motion.Test.Q_nonneg
#print axioms Entangled.Motion.Test.differentiable
#print axioms Entangled.Motion.Test.plain
#print axioms Entangled.Motion.Test.mixed
#print axioms Entangled.Motion.Test.absorb
#print axioms Entangled.Motion.Test.error_le

-- Entangled/MoveStarGrid.lean
#print axioms Entangled.Motion.Within.flip
#print axioms Entangled.Motion.Within.join
#print axioms Entangled.Motion.gridStar_val
#print axioms Entangled.Motion.gridStar_within
#print axioms Entangled.ContinuousGrid.IncidentBlock.moving_zero
#print axioms Entangled.ContinuousGrid.IncidentBlock.moving_within

-- Entangled/MoveStarWindow.lean
#print axioms Entangled.ContinuousGrid.WindowData.log_cone_errors_sup

-- Entangled/MoveTrace.lean
#print axioms Entangled.Spectral.logPair_hasDerivAt
#print axioms Entangled.Spectral.potential_hasFDerivAt
#print axioms Entangled.Spectral.potential_fderiv
#print axioms Entangled.Spectral.potential_hasDerivAt

-- Entangled/MoveTraceCone.lean
#print axioms Entangled.ContinuousGrid.MovingTrace.join
#print axioms Entangled.ContinuousGrid.MovingTrace.A_Q_row
#print axioms Entangled.ContinuousGrid.MovingTrace.A_Q_column
#print axioms Entangled.ContinuousGrid.pathAux_columnZ
#print axioms Entangled.ContinuousGrid.gridStar_trace
#print axioms Entangled.ContinuousGrid.IncidentBlock.moving_trace

-- Entangled/MoveTraceD.lean
#print axioms Entangled.Spectral.entryMass_tendsto
#print axioms Entangled.Spectral.logResolvent_continuousAt
#print axioms Entangled.Spectral.hsDot_logResolvent
#print axioms Entangled.Spectral.logDifferential_pair
#print axioms Entangled.Spectral.logCoeff_continuousAt
#print axioms Entangled.Spectral.logCoeff_sum
#print axioms Entangled.Spectral.polarization_continuousAt
#print axioms Entangled.Spectral.weighted_increment
#print axioms Entangled.Spectral.logMatrix_hasFDerivAt
#print axioms Entangled.Spectral.logMatrix_hasDerivAt

-- Entangled/MoveTraceFrechet.lean
#print axioms Entangled.Spectral.logMatrix_contDiffAt
#print axioms Entangled.Spectral.potential_contDiffAt
#print axioms Entangled.Spectral.potential_eventually_differentiableAt
#print axioms Entangled.Spectral.potential_fderiv_differentiableAt
#print axioms Entangled.Spectral.potential_fderiv_fderiv

-- Entangled/MoveTraceKernel.lean
#print axioms Entangled.Spectral.logResolvent_entry
#print axioms Entangled.Spectral.logResolvent_left
#print axioms Entangled.Spectral.logResolvent_right
#print axioms Entangled.Spectral.logResolvent_sub
#print axioms Entangled.Spectral.logResolvent_abs
#print axioms Entangled.Spectral.entryMass_nonneg
#print axioms Entangled.Spectral.logResolvent_bound
#print axioms Entangled.Spectral.logResolvent_integrable
#print axioms Entangled.Spectral.logMatrix_sub

-- Entangled/MoveTraceMotion.lean
#print axioms Entangled.Motion.Test.identifies_column
#print axioms Entangled.Motion.Test.identifies_row
#print axioms Entangled.Motion.Test.Identifies.differentiable
#print axioms Entangled.Motion.Test.Identifies.plain_eq
#print axioms Entangled.Motion.Test.Identifies.mixed_eq
#print axioms Entangled.Motion.Test.Identifies.mixed
#print axioms Entangled.Motion.Test.Identifies.absorb

-- Entangled/MoveTraceShift.lean
#print axioms Entangled.Spectral.potential_weightedRows
#print axioms Entangled.Spectral.potential_line_fderiv
#print axioms Entangled.Spectral.potential_row_line_fderiv
#print axioms Entangled.ContinuousGrid.Reference.A_Q_potential_column
#print axioms Entangled.ContinuousGrid.Reference.A_Q_potential_row

-- Entangled/MoveTraceStar.lean
#print axioms Entangled.ContinuousGrid.Reference.mass_line
#print axioms Entangled.ContinuousGrid.Reference.columnZ_sqrt
#print axioms Entangled.ContinuousGrid.Reference.traceBlock_massBlock
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.join
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.contDiffAt
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.A_Q_row
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.A_Q_column

-- Entangled/MoveTraceWindow.lean
#print axioms Entangled.ContinuousGrid.WindowData.starFamily_column
#print axioms Entangled.ContinuousGrid.WindowData.starFamily_row
#print axioms Entangled.ContinuousGrid.WindowData.joinFamily_column
#print axioms Entangled.ContinuousGrid.WindowData.joinFamily_row

-- Entangled/MoveWeights.lean
#print axioms Entangled.Motion.Weights.pos
#print axioms Entangled.Motion.Weights.wpos
#print axioms Entangled.Motion.Weights.γpos
#print axioms Entangled.Motion.Weights.spend_nonneg
#print axioms Entangled.Motion.Weights.e_nonneg
#print axioms Entangled.Motion.Weights.me
#print axioms Entangled.Motion.Weights.dM_le
#print axioms Entangled.Motion.Weights.speed_nonneg
#print axioms Entangled.Motion.Weights.γ_deriv
#print axioms Entangled.Motion.Weights.mass
#print axioms Entangled.Motion.Weights.spend_le
#print axioms Entangled.Motion.Weights.weighted_log
#print axioms Entangled.Motion.Weights.speed_mass
#print axioms Entangled.Motion.Weights.dγ_le
#print axioms Entangled.Motion.Weights.motion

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

-- Entangled/PlaneAdmissible.lean
#print axioms Entangled.ContinuousGrid.measurable_regular
#print axioms Entangled.ContinuousGrid.WindowData.regular_scaled
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.good
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.regularity

-- Entangled/PlaneBalance.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.integrand_eq
#print axioms Entangled.ContinuousGrid.Transport.Model.residual
#print axioms Entangled.ContinuousGrid.Transport.Model.FiniteWindow.div_integrable
#print axioms Entangled.ContinuousGrid.Transport.Model.balance

-- Entangled/PlaneBoundedPair.lean
#print axioms Entangled.ContinuousGrid.WindowData.tailDelta_weight
#print axioms Entangled.ContinuousGrid.WindowData.bounded_pair_test
#print axioms Entangled.ContinuousGrid.WindowData.exterior_pair_test

-- Entangled/PlaneCharge.lean
#print axioms Entangled.ContinuousGrid.WindowData.MotionBound.excess
#print axioms Entangled.ContinuousGrid.WindowData.cost_finite
#print axioms Entangled.ContinuousGrid.WindowData.MotionBound.charge

-- Entangled/PlaneColumn.lean
#print axioms Entangled.ContinuousGrid.Column.cancel
#print axioms Entangled.ContinuousGrid.Column.heat_le
#print axioms Entangled.ContinuousGrid.Column.heat_le_graph
#print axioms Entangled.ContinuousGrid.Column.diagonal_split
#print axioms Entangled.ContinuousGrid.Column.single

-- Entangled/PlaneColumnAdmissible.lean
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_smooth
#print axioms Entangled.ContinuousGrid.WindowData.admissible_star
#print axioms Entangled.ContinuousGrid.WindowData.admissible_join

-- Entangled/PlaneColumnChain.lean
#print axioms Entangled.ContinuousGrid.Column.Jet.compose
#print axioms Entangled.ContinuousGrid.Column.log_compose

-- Entangled/PlaneColumnDom.lean
#print axioms Entangled.ContinuousGrid.WindowData.dominated_of_roots
#print axioms Entangled.ContinuousGrid.WindowData.log_domination

-- Entangled/PlaneColumnEndpoint.lean
#print axioms Entangled.ContinuousGrid.WindowData.starKernel_data
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_data
#print axioms Entangled.ContinuousGrid.WindowData.star_endpoint_model
#print axioms Entangled.ContinuousGrid.WindowData.join_endpoint_model

-- Entangled/PlaneColumnField.lean
#print axioms Entangled.ContinuousGrid.Reference.fieldCost_nonneg
#print axioms Entangled.ContinuousGrid.Reference.velocityCost_one
#print axioms Entangled.ContinuousGrid.Reference.field_split
#print axioms Entangled.ContinuousGrid.Reference.field_bound
#print axioms Entangled.ContinuousGrid.Reference.velocity_bound
#print axioms Entangled.ContinuousGrid.Reference.velocity_pair_bound

-- Entangled/PlaneColumnGrowth.lean
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_jet

-- Entangled/PlaneColumnImage.lean
#print axioms Entangled.ContinuousGrid.Reference.corr_image
#print axioms Entangled.ContinuousGrid.Reference.columnZ_absent
#print axioms Entangled.ContinuousGrid.Reference.columnZ_image
#print axioms Entangled.ContinuousGrid.Reference.columnZ_image_pair
#print axioms Entangled.ContinuousGrid.Reference.star_words

-- Entangled/PlaneColumnInactive.lean
#print axioms Entangled.ContinuousGrid.Reference.inactive_of_ignore
#print axioms Entangled.ContinuousGrid.WindowData.data_coeff_pos
#print axioms Entangled.ContinuousGrid.WindowData.model_mass_pos
#print axioms Entangled.ContinuousGrid.WindowData.data_mass

-- Entangled/PlaneColumnIntegral.lean
#print axioms Entangled.ContinuousGrid.Column.Diagonal.total
#print axioms Entangled.ContinuousGrid.Column.Diagonal.of_majorant
#print axioms Entangled.ContinuousGrid.Column.Budget.single_edge
#print axioms Entangled.ContinuousGrid.Column.Budget.absorb

-- Entangled/PlaneColumnJet.lean
#print axioms Entangled.ContinuousGrid.Column.Jet.mono
#print axioms Entangled.ContinuousGrid.Column.Jet.const
#print axioms Entangled.ContinuousGrid.Column.Jet.mul
#print axioms Entangled.ContinuousGrid.Column.Jet.prod
#print axioms Entangled.ContinuousGrid.Column.Jet.root
#print axioms Entangled.ContinuousGrid.Column.Jet.matrix

-- Entangled/PlaneColumnLocation.lean
#print axioms Entangled.ContinuousGrid.Column.Words.join
#print axioms Entangled.ContinuousGrid.Reference.join_words

-- Entangled/PlaneColumnLog.lean
#print axioms Entangled.ContinuousGrid.Column.log_columns
#print axioms Entangled.ContinuousGrid.Column.Budget.log_row
#print axioms Entangled.ContinuousGrid.Column.log_coefficient

-- Entangled/PlaneColumnModel.lean
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_frozen
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_ignore

-- Entangled/PlaneColumnNorm.lean
#print axioms Entangled.ContinuousGrid.WindowData.op_rowSq
#print axioms Entangled.ContinuousGrid.WindowData.join_rowSq
#print axioms Entangled.ContinuousGrid.WindowData.arm_rowSq

-- Entangled/PlaneColumnProduct.lean
#print axioms Entangled.ContinuousGrid.Column.productSize_nonneg
#print axioms Entangled.ContinuousGrid.Column.pair_le_one
#print axioms Entangled.ContinuousGrid.Column.pair_root
#print axioms Entangled.ContinuousGrid.Column.product_entry
#print axioms Entangled.ContinuousGrid.Column.product_jet_noedge
#print axioms Entangled.ContinuousGrid.Column.product_jet
#print axioms Entangled.ContinuousGrid.Column.Jet.join

-- Entangled/PlaneColumnRare.lean
#print axioms Entangled.ContinuousGrid.Column.rare_columns
#print axioms Entangled.ContinuousGrid.Column.Diagonal.add
#print axioms Entangled.ContinuousGrid.Column.Budget.rare_row

-- Entangled/PlaneColumnScalar.lean
#print axioms Entangled.ContinuousGrid.Reference.scalar_Q_mixed
#print axioms Entangled.ContinuousGrid.Reference.scalar_heat
#print axioms Entangled.ContinuousGrid.Column.Budget.scalar

-- Entangled/PlaneColumnScale.lean
#print axioms Entangled.Spectral.enlarged_edge
#print axioms Entangled.Spectral.block_enlarge
#print axioms Entangled.Spectral.word_enlarge
#print axioms Entangled.Spectral.row_enlarge
#print axioms Entangled.Spectral.edgeCost_enlarge

-- Entangled/PlaneColumnTrace.lean
#print axioms Entangled.Spectral.log_column_deriv
#print axioms Entangled.Spectral.corr_join
#print axioms Entangled.Spectral.corr_zero
#print axioms Entangled.Spectral.polarization_flip
#print axioms Entangled.ContinuousGrid.Reference.Joint.join
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.Q_mixed
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.Q_nonneg

-- Entangled/PlaneColumnWord.lean
#print axioms Entangled.ContinuousGrid.Column.enlarged_edge_uniform
#print axioms Entangled.ContinuousGrid.Column.Words.pure
#print axioms Entangled.ContinuousGrid.Column.Words.pair_log
#print axioms Entangled.ContinuousGrid.Column.Words.mixed

-- Entangled/PlaneDensity.lean
#print axioms Entangled.ContinuousGrid.shiftDensity_eq

-- Entangled/PlaneFinite.lean
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.finite

-- Entangled/PlaneGridHeat.lean
#print axioms Entangled.ContinuousGrid.WindowData.grid_heat

-- Entangled/PlaneGrowth.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.current_le
#print axioms Entangled.ContinuousGrid.Transport.Model.excess_le_time
#print axioms Entangled.ContinuousGrid.Transport.Model.excess_le_space
#print axioms Entangled.ContinuousGrid.Transport.Model.rate_bound
#print axioms Entangled.ContinuousGrid.Transport.Model.flow_bound
#print axioms Entangled.ContinuousGrid.Transport.Model.heat_bound

-- Entangled/PlaneHeat.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.endpoint_bound
#print axioms Entangled.ContinuousGrid.Transport.Model.integrated_heat

-- Entangled/PlaneIBP.lean
#print axioms Entangled.ContinuousGrid.absCont_translate
#print axioms Entangled.ContinuousGrid.translate_measure
#print axioms Entangled.ContinuousGrid.ae_translate
#print axioms Entangled.ContinuousGrid.integral_direction_zero

-- Entangled/PlaneIBPAC.lean
#print axioms Entangled.ContinuousGrid.time_primitive
#print axioms Entangled.ContinuousGrid.integral_time_regular

-- Entangled/PlaneIBPBalance.lean
#print axioms Entangled.ContinuousGrid.integral_flux_zero
#print axioms Entangled.ContinuousGrid.integral_plane_balance

-- Entangled/PlaneIBPEntries.lean
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.weightedQ_integrable
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.originalQ_integrable

-- Entangled/PlaneIBPEnvelope.lean
#print axioms Entangled.ContinuousGrid.boundedPair_scaled_measurable
#print axioms Entangled.ContinuousGrid.boundedPair_current
#print axioms Entangled.ContinuousGrid.boundedPair_window

-- Entangled/PlaneIBPIntegrated.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.integral_boundary_ac

-- Entangled/PlaneIBPMeasurable.lean
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.energy_continuous
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.current_continuous
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.change_aesm
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.current_aesm
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.flow_aesm

-- Entangled/PlaneIBPPair.lean
#print axioms Entangled.ContinuousGrid.boundedPair_nonneg
#print axioms Entangled.ContinuousGrid.boundedPair_comm
#print axioms Entangled.ContinuousGrid.enlargedMass_time_measurable
#print axioms Entangled.ContinuousGrid.boundedPair_measurable
#print axioms Entangled.ContinuousGrid.boundedPair_projection
#print axioms Entangled.ContinuousGrid.boundedPair_budget

-- Entangled/PlaneIBPPairBounds.lean
#print axioms Entangled.ContinuousGrid.enlargedMass_product_le_boundedPair
#print axioms Entangled.ContinuousGrid.boundedPair_pos
#print axioms Entangled.ContinuousGrid.boundedPair_le_one

-- Entangled/PlaneIBPProfile.lean
#print axioms Entangled.ContinuousGrid.scaled_aesm_of_continuous
#print axioms Entangled.ContinuousGrid.scaled_deriv_aesm
#print axioms Entangled.ContinuousGrid.Transport.Model.spatial_measurable

-- Entangled/PlaneIBPQ.lean
#print axioms Entangled.ContinuousGrid.WeightData.Q_continuousAt
#print axioms Entangled.ContinuousGrid.WindowData.data_ctsAt
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.Q_continuous
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.weightedQ_aesm
#print axioms Entangled.ContinuousGrid.WindowData.Admissible.heat_aesm

-- Entangled/PlaneIBPRare.lean
#print axioms Entangled.ContinuousGrid.WindowData.rare_row_bound

-- Entangled/PlaneIBPRareEdge.lean
#print axioms Entangled.ContinuousGrid.RareStar.raw_bound
#print axioms Entangled.ContinuousGrid.RareStar.special_edge
#print axioms Entangled.ContinuousGrid.RareStar.special_other
#print axioms Entangled.ContinuousGrid.RareStar.special_scaled
#print axioms Entangled.ContinuousGrid.RareStar.ordinary_kernel
#print axioms Entangled.ContinuousGrid.RareStar.special_functional

-- Entangled/PlaneIBPRarePoint.lean
#print axioms Entangled.ContinuousGrid.RareStar.assigned_special
#print axioms Entangled.ContinuousGrid.RareStar.assigned_ordinary
#print axioms Entangled.ContinuousGrid.RareStar.comparison_assigned

-- Entangled/PlaneIBPRareUniform.lean
#print axioms Entangled.ContinuousGrid.WindowData.rare_row_uniform

-- Entangled/PlaneIBPResidual.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.integrable_of_error

-- Entangled/PlaneIBPShift.lean
#print axioms Entangled.ContinuousGrid.shiftDensity_smooth
#print axioms Entangled.ContinuousGrid.shiftDensity_locallyLipschitz
#print axioms Entangled.ContinuousGrid.shiftDensity_direction
#print axioms Entangled.ContinuousGrid.integral_direction_shift

-- Entangled/PlaneIBPTime.lean
#print axioms Entangled.ContinuousGrid.integral_derivative_time
#print axioms Entangled.ContinuousGrid.derivative_time_swap
#print axioms Entangled.ContinuousGrid.integral_derivative_time_ae
#print axioms Entangled.ContinuousGrid.integral_derivative_time_pos

-- Entangled/PlaneIdentity.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.time_identity
#print axioms Entangled.ContinuousGrid.Transport.Model.space_identity
#print axioms Entangled.ContinuousGrid.Transport.Model.space_hasDerivAt
#print axioms Entangled.ContinuousGrid.Transport.Model.rate_hasDerivAt
#print axioms Entangled.ContinuousGrid.Transport.Model.pointwise

-- Entangled/PlaneJet.lean
#print axioms Entangled.ContinuousGrid.WindowData.jet_first
#print axioms Entangled.ContinuousGrid.WindowData.jet_second

-- Entangled/PlaneModel.lean
#print axioms Entangled.ContinuousGrid.WindowData.data_pos

-- Entangled/PlanePeel.lean
#print axioms Entangled.ContinuousGrid.rowSum_peel
#print axioms Entangled.ContinuousGrid.rowSum_single

-- Entangled/PlaneRareBound.lean
#print axioms Entangled.Spectral.kernelBound.enlarge
#print axioms Entangled.ContinuousGrid.RareStar.pairs
#print axioms Entangled.ContinuousGrid.RareStar.comparison

-- Entangled/PlaneRareCalc.lean
#print axioms Entangled.Spectral.PlaneRare.unit_of_small
#print axioms Entangled.Spectral.PlaneRare.R_gram
#print axioms Entangled.Spectral.PlaneRare.P_gram
#print axioms Entangled.Spectral.PlaneRare.R_eq
#print axioms Entangled.Spectral.PlaneRare.matrix_smooth
#print axioms Entangled.Spectral.PlaneRare.entry_smooth
#print axioms Entangled.Spectral.PlaneRare.gram_smooth
#print axioms Entangled.Spectral.PlaneRare.smooth
#print axioms Entangled.Spectral.PlaneRare.R_deriv
#print axioms Entangled.Spectral.PlaneRare.P_deriv
#print axioms Entangled.Spectral.PlaneRare.sandwich_deriv

-- Entangled/PlaneRareColumn.lean
#print axioms Entangled.Spectral.PlaneRare.gramAt_deriv
#print axioms Entangled.Spectral.PlaneRare.gramAt_unit
#print axioms Entangled.Spectral.PlaneRare.dot_right
#print axioms Entangled.Spectral.PlaneRare.distinguished_curve
#print axioms Entangled.ContinuousGrid.Reference.A_Q_rare_exceptional
#print axioms Entangled.ContinuousGrid.Reference.A_Q_rare_ordinary

-- Entangled/PlaneRareCompose.lean
#print axioms Entangled.Spectral.PlaneRare.compose

-- Entangled/PlaneRareData.lean
#print axioms Entangled.ContinuousGrid.RareStar.smooth_joint
#print axioms Entangled.ContinuousGrid.RareStar.E_eq_of_same
#print axioms Entangled.ContinuousGrid.RareStar.inactive

-- Entangled/PlaneRareDual.lean
#print axioms Entangled.Spectral.PlaneRare.dual_deriv
#print axioms Entangled.Spectral.PlaneRare.dual_second
#print axioms Entangled.Spectral.PlaneRare.dual_curve
#print axioms Entangled.Spectral.PlaneRare.dual_unit
#print axioms Entangled.Spectral.PlaneRare.dual_opt
#print axioms Entangled.Spectral.PlaneRare.dual_value
#print axioms Entangled.Spectral.PlaneRare.dual_lower

-- Entangled/PlaneRareEndpoint.lean
#print axioms Entangled.ContinuousGrid.RareStar.endpoint

-- Entangled/PlaneRareEstimate.lean
#print axioms Entangled.ContinuousGrid.RareStar.ballSize_one
#print axioms Entangled.ContinuousGrid.RareStar.estimate

-- Entangled/PlaneRareGrowth.lean
#print axioms Entangled.ContinuousGrid.RareStar.domination

-- Entangled/PlaneRareJet.lean
#print axioms Entangled.ContinuousGrid.Column.Jet.divide
#print axioms Entangled.ContinuousGrid.Column.Jet.pair
#print axioms Entangled.ContinuousGrid.Column.Jet.compose_scaled

-- Entangled/PlaneRareJoint.lean
#print axioms Entangled.ContinuousGrid.Reference.sqrt_mass_plane
#print axioms Entangled.ContinuousGrid.Reference.joint_block
#print axioms Entangled.ContinuousGrid.Reference.joint_edge

-- Entangled/PlaneRareLine.lean
#print axioms Entangled.Spectral.PlaneRare.hessian_plane
#print axioms Entangled.Spectral.PlaneRare.hessian_line
#print axioms Entangled.Spectral.PlaneRare.gram_line
#print axioms Entangled.ContinuousGrid.Reference.rare_smooth
#print axioms Entangled.ContinuousGrid.Reference.line_Q
#print axioms Entangled.ContinuousGrid.Reference.plane_Q
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.row_eq
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.col_eq

-- Entangled/PlaneRareMixed.lean
#print axioms Entangled.ContinuousGrid.Reference.Q_rare_mixed

-- Entangled/PlaneRareModel.lean
#print axioms Entangled.ContinuousGrid.RareStar.joined_special
#print axioms Entangled.ContinuousGrid.RareStar.S_path
#print axioms Entangled.ContinuousGrid.RareStar.op
#print axioms Entangled.ContinuousGrid.RareStar.admissible

-- Entangled/PlaneRareMotion.lean
#print axioms Entangled.ContinuousGrid.RareStar.avoids
#print axioms Entangled.ContinuousGrid.RareStar.change_bound
#print axioms Entangled.ContinuousGrid.RareStar.motion

-- Entangled/PlaneRarePath.lean
#print axioms Entangled.ContinuousGrid.RareStar.varied_apply
#print axioms Entangled.ContinuousGrid.RareStar.varied_edge
#print axioms Entangled.ContinuousGrid.RareStar.varied_block
#print axioms Entangled.ContinuousGrid.RareStar.derivative_near

-- Entangled/PlaneRareRaw.lean
#print axioms Entangled.ContinuousGrid.RareStar.reweighted_left
#print axioms Entangled.ContinuousGrid.RareStar.reweighted_right
#print axioms Entangled.ContinuousGrid.RareStar.reweighted_bound

-- Entangled/PlaneRareRow.lean
#print axioms Entangled.Spectral.PlaneRare.dual_affine
#print axioms Entangled.Spectral.PlaneRare.row_curve
#print axioms Entangled.ContinuousGrid.Reference.A_Q_rare_row
#print axioms Entangled.ContinuousGrid.Reference.Q_rare_row

-- Entangled/PlaneRareStar.lean
#print axioms Entangled.ContinuousGrid.RareStar.ordinary_ne_row
#print axioms Entangled.ContinuousGrid.RareStar.ordinary_ne_exceptional
#print axioms Entangled.ContinuousGrid.RareStar.C_eq
#print axioms Entangled.ContinuousGrid.RareStar.special_zero
#print axioms Entangled.ContinuousGrid.RareStar.special_self
#print axioms Entangled.ContinuousGrid.RareStar.ordinary_zero
#print axioms Entangled.ContinuousGrid.RareStar.trace_S
#print axioms Entangled.ContinuousGrid.RareStar.trace_C
#print axioms Entangled.ContinuousGrid.RareStar.smooth
#print axioms Entangled.ContinuousGrid.RareStar.symmetric
#print axioms Entangled.ContinuousGrid.RareStar.Q_ordinary
#print axioms Entangled.ContinuousGrid.RareStar.Q_special
#print axioms Entangled.ContinuousGrid.RareStar.Q_pair
#print axioms Entangled.ContinuousGrid.RareStar.Q_ordinary_pair
#print axioms Entangled.ContinuousGrid.RareStar.Q_special_pair
#print axioms Entangled.ContinuousGrid.RareStar.Q_missing
#print axioms Entangled.ContinuousGrid.RareStar.Q_support
#print axioms Entangled.ContinuousGrid.RareStar.Q_nonneg

-- Entangled/PlaneRareWeighted.lean
#print axioms Entangled.ContinuousGrid.RareStar.weighted_schur
#print axioms Entangled.ContinuousGrid.RareStar.weighted_exceptional
#print axioms Entangled.ContinuousGrid.RareStar.comparison_weighted

-- Entangled/PlaneRareWord.lean
#print axioms Entangled.Spectral.corr_block
#print axioms Entangled.Spectral.massBlock_eq_block
#print axioms Entangled.ContinuousGrid.Reference.columnZ_prod
#print axioms Entangled.ContinuousGrid.Reference.columnZ_pair
#print axioms Entangled.Spectral.corr_weighted_near

-- Entangled/PlaneRecovery.lean
#print axioms Entangled.ContinuousGrid.WindowData.switched_rare
#print axioms Entangled.ContinuousGrid.WindowData.exceptional_test

-- Entangled/PlaneRegular.lean
#print axioms Entangled.ContinuousGrid.coneData_line
#print axioms Entangled.ContinuousGrid.coneData_reference
#print axioms Entangled.ContinuousGrid.coneData_lipschitz
#print axioms Entangled.ContinuousGrid.coneData_diff

-- Entangled/PlaneRegularCell.lean
#print axioms Entangled.ContinuousGrid.WeightData.mass_C1
#print axioms Entangled.ContinuousGrid.WeightData.first_C1

-- Entangled/PlaneRegularCompact.lean
#print axioms Entangled.Spectral.quadratic_compact
#print axioms Entangled.Spectral.potential_compact

-- Entangled/PlaneRegularFourth.lean
#print axioms Entangled.Heat.gaussian_fourth_le_enlarged
#print axioms Entangled.ContinuousGrid.gaussianCell_higher_moments

-- Entangled/PlaneRegularGaussian.lean
#print axioms Entangled.ContinuousGrid.sum_cellMass
#print axioms Entangled.ContinuousGrid.sum_cellFirst
#print axioms Entangled.ContinuousGrid.cellMass_C1
#print axioms Entangled.ContinuousGrid.cellFirst_C1

-- Entangled/PlaneRegularJet.lean
#print axioms Entangled.ContinuousGrid.edge_jet

-- Entangled/PlaneRegularModel.lean
#print axioms Entangled.ContinuousGrid.WindowData.scalar_admissible
#print axioms Entangled.ContinuousGrid.WindowData.scalar_model_bounds

-- Entangled/PlaneRegularMoment.lean
#print axioms Entangled.ContinuousGrid.rootCost_nonneg
#print axioms Entangled.ContinuousGrid.coneData_roots

-- Entangled/PlaneRegularMotion.lean
#print axioms Entangled.ContinuousGrid.WindowData.scalar_motion
#print axioms Entangled.ContinuousGrid.WindowData.scalarKernel_bound
#print axioms Entangled.ContinuousGrid.WindowData.scalarKernel_left
#print axioms Entangled.ContinuousGrid.WindowData.scalarKernel_right
#print axioms Entangled.ContinuousGrid.WindowData.scalar_joined
#print axioms Entangled.ContinuousGrid.WindowData.scalar_endpoint_model

-- Entangled/PlaneRegularProfile.lean
#print axioms Entangled.ContinuousGrid.WeightData.energy_C1
#print axioms Entangled.ContinuousGrid.WeightData.current_C1

-- Entangled/PlaneRegularScalar.lean
#print axioms Entangled.ContinuousGrid.coneData_weight_bounds
#print axioms Entangled.ContinuousGrid.coneData_density_bounds
#print axioms Entangled.ContinuousGrid.Reference.scalar_bound
#print axioms Entangled.ContinuousGrid.coneData_scalar_bound

-- Entangled/PlaneRegularTransport.lean
#print axioms Entangled.ContinuousGrid.Transport.pull_diff
#print axioms Entangled.ContinuousGrid.Transport.point_C1
#print axioms Entangled.ContinuousGrid.Transport.pull_lip
#print axioms Entangled.ContinuousGrid.Transport.pull_continuousOn
#print axioms Entangled.ContinuousGrid.Transport.pull_ac

-- Entangled/PlaneRegularTriple.lean
#print axioms Entangled.ContinuousGrid.Reference.scalar_second_variation
#print axioms Entangled.ContinuousGrid.Reference.scalarTriple_pair
#print axioms Entangled.ContinuousGrid.Reference.scalar_dom

-- Entangled/PlaneReindex.lean
#print axioms Entangled.ContinuousGrid.WindowData.asRare_fits
#print axioms Entangled.ContinuousGrid.WindowData.asRare_raw
#print axioms Entangled.ContinuousGrid.WindowData.asRare_ordinary
#print axioms Entangled.ContinuousGrid.WindowData.asRare_gram
#print axioms Entangled.ContinuousGrid.WindowData.asRare_functional

-- Entangled/PlaneRemainder.lean
#print axioms Entangled.ContinuousGrid.WindowData.tail_row

-- Entangled/PlaneResolvent.lean
#print axioms Entangled.ContinuousGrid.WindowData.rare_heat
#print axioms Entangled.ContinuousGrid.WindowData.rare_heat_law

-- Entangled/PlaneRowAssign.lean
#print axioms Entangled.ContinuousGrid.WindowData.assignedKernel_eq
#print axioms Entangled.ContinuousGrid.WindowData.assignedKernel_bound
#print axioms Entangled.ContinuousGrid.WindowData.assignedCost_eq
#print axioms Entangled.ContinuousGrid.WindowData.assignedCost_bound

-- Entangled/PlaneRowBase.lean
#print axioms Entangled.Spectral.SameColumns.join
#print axioms Entangled.Spectral.SameColumns.smul
#print axioms Entangled.Spectral.RowSwitch.order
#print axioms Entangled.Spectral.RowSwitch.signed_product
#print axioms Entangled.Spectral.RowSwitch.energy_eq
#print axioms Entangled.Spectral.RowSwitch.hessian

-- Entangled/PlaneRowBound.lean
#print axioms Entangled.ContinuousGrid.Column.Diagonal.lintegral_mono
#print axioms Entangled.ContinuousGrid.WindowData.weighted_Q
#print axioms Entangled.ContinuousGrid.WindowData.integrated_recovery

-- Entangled/PlaneRowColumns.lean
#print axioms Entangled.Spectral.marginal_prod
#print axioms Entangled.Spectral.massBlock_col
#print axioms Entangled.Spectral.weighted_massBlock_col

-- Entangled/PlaneRowEdge.lean
#print axioms Entangled.ContinuousGrid.Reference.trace_edge

-- Entangled/PlaneRowExterior.lean
#print axioms Entangled.ContinuousGrid.WindowData.weighted_columns
#print axioms Entangled.ContinuousGrid.WindowData.exterior_point
#print axioms Entangled.ContinuousGrid.WindowData.exterior_of_join

-- Entangled/PlaneRowGain.lean
#print axioms Entangled.ContinuousGrid.Reference.TraceBlock.scale
#print axioms Entangled.ContinuousGrid.Reference.recover_rows
#print axioms Entangled.ContinuousGrid.cone_recover_rows

-- Entangled/PlaneRowGrid.lean
#print axioms Entangled.ContinuousGrid.rowVariance_self
#print axioms Entangled.ContinuousGrid.rowVariance_other
#print axioms Entangled.ContinuousGrid.rowVariance_mem
#print axioms Entangled.ContinuousGrid.ShiftWeights.multiplier_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.massAt_multiplier
#print axioms Entangled.ContinuousGrid.ShiftWeights.μ_multiplier
#print axioms Entangled.ContinuousGrid.ShiftWeights.rowReference_mass
#print axioms Entangled.ContinuousGrid.ShiftWeights.massAt_other
#print axioms Entangled.ContinuousGrid.ShiftWeights.switch
#print axioms Entangled.ContinuousGrid.ShiftWeights.unit_switch
#print axioms Entangled.ContinuousGrid.ShiftWeights.same_edge
#print axioms Entangled.ContinuousGrid.ShiftWeights.same_block
#print axioms Entangled.ContinuousGrid.IncidentBlock.same
#print axioms Entangled.ContinuousGrid.IncidentBlock.switch_hessian

-- Entangled/PlaneRowIntegral.lean
#print axioms Entangled.ContinuousGrid.WindowData.originalQ_aesm
#print axioms Entangled.ContinuousGrid.WindowData.originalQ_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.absorb_log

-- Entangled/PlaneRowLaw.lean
#print axioms Entangled.ContinuousGrid.parameterEquiv_pos
#print axioms Entangled.ContinuousGrid.parameterEquiv_map
#print axioms Entangled.ContinuousGrid.scaled_transfer
#print axioms Entangled.ContinuousGrid.scaled_transfer_diagonal

-- Entangled/PlaneRowMixed.lean
#print axioms Entangled.ContinuousGrid.WindowData.op_energy
#print axioms Entangled.ContinuousGrid.WindowData.mixedCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.star_mixed
#print axioms Entangled.ContinuousGrid.WindowData.join_mixed

-- Entangled/PlaneRowModel.lean
#print axioms Entangled.ContinuousGrid.WindowData.weightedQ_eq
#print axioms Entangled.ContinuousGrid.WindowData.weighted_heat_eq
#print axioms Entangled.ContinuousGrid.WindowData.budget_law
#print axioms Entangled.ContinuousGrid.WindowData.diagonal_law

-- Entangled/PlaneRowOriginal.lean
#print axioms Entangled.ContinuousGrid.WindowData.columnCost_eq
#print axioms Entangled.ContinuousGrid.WindowData.auxiliary_column
#print axioms Entangled.ContinuousGrid.WindowData.starOperator_original
#print axioms Entangled.ContinuousGrid.WindowData.star_row_scaled
#print axioms Entangled.ContinuousGrid.WindowData.join_row_scaled

-- Entangled/PlaneRowPath.lean
#print axioms Entangled.ContinuousGrid.matrixOf_size
#print axioms Entangled.ContinuousGrid.ShiftWeights.path_scaled_eq
#print axioms Entangled.ContinuousGrid.ShiftWeights.pathOp_massAt
#print axioms Entangled.ContinuousGrid.ShiftWeights.path_ne
#print axioms Entangled.ContinuousGrid.ShiftWeights.path_same
#print axioms Entangled.ContinuousGrid.ShiftWeights.path_scaled_size
#print axioms Entangled.ContinuousGrid.pathOp_estimates

-- Entangled/PlaneRowRecovery.lean
#print axioms Entangled.Spectral.RowSwitch.unit_energy
#print axioms Entangled.Spectral.RowSwitch.unit_recover

-- Entangled/PlaneRowScalar.lean
#print axioms Entangled.ContinuousGrid.WindowData.data_multiplier
#print axioms Entangled.ContinuousGrid.WindowData.model_row_reference
#print axioms Entangled.ContinuousGrid.WindowData.originalQ_switch
#print axioms Entangled.ContinuousGrid.WindowData.switched_diagonal
#print axioms Entangled.ContinuousGrid.WindowData.scalar_row_budget

-- Entangled/PlaneRowSingle.lean
#print axioms Entangled.Spectral.potential_eq_gram
#print axioms Entangled.Spectral.potential_unit
#print axioms Entangled.ContinuousGrid.Reference.single_off
#print axioms Entangled.ContinuousGrid.WindowData.single_functional
#print axioms Entangled.ContinuousGrid.WindowData.single_edge_diagonal

-- Entangled/PlaneRowStars.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_diagonal_bound
#print axioms Entangled.ContinuousGrid.WindowData.join_diagonal_bound
#print axioms Entangled.ContinuousGrid.WindowData.star_row_budget
#print axioms Entangled.ContinuousGrid.WindowData.join_row_budget

-- Entangled/PlaneRowSteps.lean
#print axioms Entangled.ContinuousGrid.WindowData.K_ge_two
#print axioms Entangled.ContinuousGrid.WindowData.log_K
#print axioms Entangled.ContinuousGrid.WindowData.interpolation_steps
#print axioms Entangled.ContinuousGrid.WindowData.interpolation_rate
#print axioms Entangled.ContinuousGrid.WindowData.tailDelta_bounds
#print axioms Entangled.ContinuousGrid.WindowData.tailDelta_log

-- Entangled/PlaneRowTrace.lean
#print axioms Entangled.ContinuousGrid.ShiftWeights.rowReference_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.scalar_unit_Q
#print axioms Entangled.ContinuousGrid.ShiftWeights.trace_unit_Q
#print axioms Entangled.ContinuousGrid.IncidentBlock.heatOp_trace
#print axioms Entangled.ContinuousGrid.IncidentBlock.heatOp_same
#print axioms Entangled.ContinuousGrid.IncidentBlock.unit_Q
#print axioms Entangled.ContinuousGrid.IncidentBlock.join_unit_Q

-- Entangled/PlaneRowTwo.lean
#print axioms Entangled.Spectral.pairEnergy_transpose
#print axioms Entangled.Spectral.pairEnergy_aux
#print axioms Entangled.Spectral.pairEnergy_three
#print axioms Entangled.Spectral.pairEnergy_hessian
#print axioms Entangled.Spectral.plain_pair_hessian

-- Entangled/PlaneRowWindow.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_row
#print axioms Entangled.ContinuousGrid.WindowData.join_row
#print axioms Entangled.ContinuousGrid.WindowData.scalar_row_test
#print axioms Entangled.ContinuousGrid.WindowData.exceptional_row

-- Entangled/PlaneScalar.lean
#print axioms Entangled.ContinuousGrid.WindowData.scalar_heat
#print axioms Entangled.ContinuousGrid.WindowData.scalar_test

-- Entangled/PlaneScale.lean
#print axioms Entangled.ContinuousGrid.shiftDensity_pos
#print axioms Entangled.ContinuousGrid.shiftDensity_measurable
#print axioms Entangled.ContinuousGrid.shiftDensity_integrable
#print axioms Entangled.ContinuousGrid.shiftDensity_mass
#print axioms Entangled.ContinuousGrid.shiftDensity_lintegral
#print axioms Entangled.ContinuousGrid.shiftDensity_moment
#print axioms Entangled.ContinuousGrid.shiftForce_nonneg
#print axioms Entangled.ContinuousGrid.shiftForce_integral
#print axioms Entangled.ContinuousGrid.shiftForce_lintegral
#print axioms Entangled.ContinuousGrid.shiftForce_cost
#print axioms Entangled.ContinuousGrid.density_scale
#print axioms Entangled.ContinuousGrid.integral_density_scale
#print axioms Entangled.ContinuousGrid.lintegral_density_scale

-- Entangled/PlaneScaleAreas.lean
#print axioms Entangled.ContinuousGrid.WindowData.row_log_one
#print axioms Entangled.ContinuousGrid.WindowData.cost_eq
#print axioms Entangled.ContinuousGrid.WindowData.cost_two_eq
#print axioms Entangled.ContinuousGrid.WindowData.cost_four_eq

-- Entangled/PlaneScaleBound.lean
#print axioms Entangled.ContinuousGrid.shiftLoss_bound
#print axioms Entangled.ContinuousGrid.shiftForce_measurable
#print axioms Entangled.ContinuousGrid.plane_weight_lintegral
#print axioms Entangled.ContinuousGrid.plane_endpoint_lintegral
#print axioms Entangled.ContinuousGrid.plane_force_lintegral
#print axioms Entangled.ContinuousGrid.plane_force_window
#print axioms Entangled.ContinuousGrid.plane_endpoint_integral
#print axioms Entangled.ContinuousGrid.plane_force_integral

-- Entangled/PlaneScaleCompact.lean
#print axioms Entangled.Spectral.PlaneRare.partial_derivative
#print axioms Entangled.Spectral.PlaneRare.compact_fiber
#print axioms Entangled.Spectral.PlaneRare.res_bound
#print axioms Entangled.Spectral.PlaneRare.Ψ_bound

-- Entangled/PlaneScaleCost.lean
#print axioms Entangled.ContinuousGrid.shiftLoss_lintegral
#print axioms Entangled.ContinuousGrid.scaled_cost_of_majorant
#print axioms Entangled.ContinuousGrid.WindowData.scaled_cost

-- Entangled/PlaneScaleIntegrable.lean
#print axioms Entangled.ContinuousGrid.scaled_cost_finite
#print axioms Entangled.ContinuousGrid.WindowData.scaled_cost_integrable

-- Entangled/PlaneScaleLog.lean
#print axioms Entangled.ContinuousGrid.IncidentBlock.limit_le
#print axioms Entangled.ContinuousGrid.IncidentBlock.limit_double
#print axioms Entangled.ContinuousGrid.IncidentBlock.limit_pair
#print axioms Entangled.ContinuousGrid.WindowData.logBase_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.logBase_mono
#print axioms Entangled.ContinuousGrid.WindowData.logBase_growth
#print axioms Entangled.ContinuousGrid.WindowData.logCost_growth
#print axioms Entangled.ContinuousGrid.WindowData.logCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.log_total_le
#print axioms Entangled.ContinuousGrid.WindowData.star_total_le
#print axioms Entangled.ContinuousGrid.WindowData.join_total_le

-- Entangled/PlaneScaleMotion.lean
#print axioms Entangled.ContinuousGrid.scaled_error_window
#print axioms Entangled.ContinuousGrid.scaled_motion_window
#print axioms Entangled.ContinuousGrid.scaled_force_window

-- Entangled/PlaneScalePsi.lean
#print axioms Entangled.Spectral.PlaneRare.scaled_gram
#print axioms Entangled.Spectral.PlaneRare.Ψ_scale
#print axioms Entangled.Spectral.PlaneRare.Ψ_smooth
#print axioms Entangled.Spectral.PlaneRare.Ψ_scale_near

-- Entangled/PlaneScaleRare.lean
#print axioms Entangled.ContinuousGrid.WindowData.rareMixed_growth
#print axioms Entangled.ContinuousGrid.WindowData.rareColumnCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.rareColumnCost_le
#print axioms Entangled.ContinuousGrid.WindowData.rareRowCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.rare_row_coeff_bound

-- Entangled/PlaneScaleRecovery.lean
#print axioms Entangled.ContinuousGrid.WindowData.recoveryCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.recovery_coeff_bound

-- Entangled/PlaneScaleResidual.lean
#print axioms Entangled.ContinuousGrid.Transport.Model.integral_residual_le

-- Entangled/PlaneScaleRowCost.lean
#print axioms Entangled.ContinuousGrid.WindowData.mixedBase_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.rowCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.log_row_coeff_bound
#print axioms Entangled.ContinuousGrid.WindowData.log_row_tail_bound

-- Entangled/PlaneScaleRows.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_row_uniform
#print axioms Entangled.ContinuousGrid.WindowData.join_row_uniform
#print axioms Entangled.ContinuousGrid.WindowData.star_row_tail
#print axioms Entangled.ContinuousGrid.WindowData.join_row_tail
#print axioms Entangled.ContinuousGrid.WindowData.log_row_test_bound
#print axioms Entangled.ContinuousGrid.WindowData.star_test
#print axioms Entangled.ContinuousGrid.WindowData.join_test

-- Entangled/PlaneScaleTest.lean
#print axioms Entangled.Motion.logCost_nonneg
#print axioms Entangled.Motion.starLimit_nonneg
#print axioms Entangled.Motion.Test.Identifies.time_cost
#print axioms Entangled.Motion.Test.Identifies.space_cost
#print axioms Entangled.ContinuousGrid.WindowData.curve_data_zero
#print axioms Entangled.ContinuousGrid.WindowData.curve_model_Q

-- Entangled/PlaneScaleTotal.lean
#print axioms Entangled.ContinuousGrid.WindowData.heatCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.shiftLoss_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.restrictedCost_two_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.total_le
#print axioms Entangled.ContinuousGrid.WindowData.scalarCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.scalar_total_le

-- Entangled/PlaneScaleTrace.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_motion
#print axioms Entangled.ContinuousGrid.WindowData.join_motion

-- Entangled/PlaneScaleUniform.lean
#print axioms Entangled.ContinuousGrid.WindowData.pathCost_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.pathCost_bound
#print axioms Entangled.ContinuousGrid.WindowData.rareCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.rare_total_le

-- Entangled/PlaneScaleVelocity.lean
#print axioms Entangled.ContinuousGrid.shiftForce_one
#print axioms Entangled.ContinuousGrid.shiftForce_pos
#print axioms Entangled.ContinuousGrid.coord_le_shiftForce
#print axioms Entangled.ContinuousGrid.WindowData.normalized_component
#print axioms Entangled.ContinuousGrid.WindowData.velocityBound
#print axioms Entangled.ContinuousGrid.WindowData.time_weight
#print axioms Entangled.ContinuousGrid.WindowData.space_weight

-- Entangled/PlaneScaleWindow.lean
#print axioms Entangled.ContinuousGrid.toParameter_measurable
#print axioms Entangled.ContinuousGrid.shifted_scaled
#print axioms Entangled.ContinuousGrid.window_scaled
#print axioms Entangled.ContinuousGrid.scaledWeight_measurable
#print axioms Entangled.ContinuousGrid.scaledWeight_finite
#print axioms Entangled.ContinuousGrid.scaledBase_pos
#print axioms Entangled.ContinuousGrid.scaled_map
#print axioms Entangled.ContinuousGrid.scaled_integrable_iff
#print axioms Entangled.ContinuousGrid.scaled_integral

-- Entangled/PlaneSquare.lean
#print axioms Entangled.Spectral.arm_square
#print axioms Entangled.Spectral.arm_relabel
#print axioms Entangled.ContinuousGrid.IncidentBlock.rest_disjoint
#print axioms Entangled.ContinuousGrid.IncidentBlock.rest_unmarked

-- Entangled/PlaneStarCost.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_heat_of_growth
#print axioms Entangled.ContinuousGrid.WindowData.join_heat_of_growth
#print axioms Entangled.ContinuousGrid.WindowData.rare_heat_of_growth

-- Entangled/PlaneStarSum.lean
#print axioms Entangled.ContinuousGrid.WindowData.arm_bounded
#print axioms Entangled.ContinuousGrid.WindowData.arm_raw
#print axioms Entangled.ContinuousGrid.WindowData.peel_energy
#print axioms Entangled.ContinuousGrid.WindowData.op_single
#print axioms Entangled.ContinuousGrid.WindowData.op_rest
#print axioms Entangled.ContinuousGrid.WindowData.starSquare_bounded
#print axioms Entangled.ContinuousGrid.WindowData.starSquare_exceptional

-- Entangled/PlaneStars.lean
#print axioms Entangled.ContinuousGrid.WindowData.star_heat
#print axioms Entangled.ContinuousGrid.WindowData.join_heat
#print axioms Entangled.ContinuousGrid.WindowData.auxiliary_bound

-- Entangled/PlaneTransport.lean
#print axioms Entangled.ContinuousGrid.Transport.weight_line
#print axioms Entangled.ContinuousGrid.Transport.mass_line
#print axioms Entangled.ContinuousGrid.Transport.weight_scaled
#print axioms Entangled.ContinuousGrid.Transport.time_deriv
#print axioms Entangled.ContinuousGrid.Transport.time_scaled
#print axioms Entangled.ContinuousGrid.Transport.point_direction
#print axioms Entangled.ContinuousGrid.Transport.space_deriv
#print axioms Entangled.ContinuousGrid.Transport.frozen_time
#print axioms Entangled.ContinuousGrid.Transport.frozen_space

-- Entangled/PlaneVertex.lean
#print axioms Entangled.ContinuousGrid.WindowData.single_arm_test
#print axioms Entangled.ContinuousGrid.WindowData.vertex_test

-- Entangled/PlaneVertexCost.lean
#print axioms Entangled.ContinuousGrid.WindowData.vertexCoeff_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.cost_five_eq
#print axioms Entangled.ContinuousGrid.WindowData.vertex_cost

-- Entangled/RealShift.lean
#print axioms Entangled.ContinuousGrid.complex_shift_of_real

-- Entangled/RealWindows.lean
#print axioms Entangled.ContinuousGrid.shift_of_real_windows

-- Entangled/SegmentAverage.lean
#print axioms Entangled.Transfer.segmentAverage_iterated
#print axioms Entangled.Transfer.segmentAverage_smooth
#print axioms Entangled.Transfer.segmentAverage_norm

-- Entangled/ShiftAxis.lean
#print axioms Entangled.ContinuousGrid.axis_control
#print axioms Entangled.ContinuousGrid.endpoint_measurable
#print axioms Entangled.ContinuousGrid.normal_measurable
#print axioms Entangled.ContinuousGrid.axis_measurable
#print axioms Entangled.ContinuousGrid.axis_bounds
#print axioms Entangled.ContinuousGrid.endpoint_excess
#print axioms Entangled.ContinuousGrid.normal_sub_le_axes
#print axioms Entangled.ContinuousGrid.axis_excess

-- Entangled/ShiftBudget.lean
#print axioms Entangled.ContinuousGrid.tableMass_swap
#print axioms Entangled.ContinuousGrid.tableMass_le_areas
#print axioms Entangled.ContinuousGrid.endpoint_excess_nonneg
#print axioms Entangled.ContinuousGrid.endpoint_excess_zero
#print axioms Entangled.ContinuousGrid.lintegral_endpoints
#print axioms Entangled.ContinuousGrid.lintegral_axis
#print axioms Entangled.ContinuousGrid.lintegral_normal
#print axioms Entangled.ContinuousGrid.axisBudget_measurable
#print axioms Entangled.ContinuousGrid.coneBudget_measurable
#print axioms Entangled.ContinuousGrid.axisBudget_bound
#print axioms Entangled.ContinuousGrid.coneBudget_bound
#print axioms Entangled.ContinuousGrid.coneMotion_measurable
#print axioms Entangled.ContinuousGrid.coneMotion_bound
#print axioms Entangled.ContinuousGrid.shiftBudget_bound
#print axioms Entangled.ContinuousGrid.shiftMotion_bound
#print axioms Entangled.ContinuousGrid.shiftMotion_global

-- Entangled/ShiftCells.lean
#print axioms Entangled.ContinuousGrid.shiftFactor_bound
#print axioms Entangled.ContinuousGrid.shiftFactor_integrable
#print axioms Entangled.ContinuousGrid.kernel_integrable
#print axioms Entangled.ContinuousGrid.shiftFactor_cancel
#print axioms Entangled.ContinuousGrid.fibre_integrable
#print axioms Entangled.ContinuousGrid.sum_fibre
#print axioms Entangled.ContinuousGrid.shiftMass_nonneg
#print axioms Entangled.ContinuousGrid.shiftMass_sum
#print axioms Entangled.ContinuousGrid.shiftWeight_bound
#print axioms Entangled.ContinuousGrid.shiftMask_outside
#print axioms Entangled.ContinuousGrid.shiftMask_bound
#print axioms Entangled.ContinuousGrid.shiftMass_mul_mask
#print axioms Entangled.ContinuousGrid.shiftMask_cancel
#print axioms Entangled.ContinuousGrid.shiftTable_integral
#print axioms Entangled.ContinuousGrid.shiftTable_eq
#print axioms Entangled.ContinuousGrid.shiftTable_scales
#print axioms Entangled.ContinuousGrid.unitShiftMask_bound
#print axioms Entangled.ContinuousGrid.unitShiftMask_cancel
#print axioms Entangled.ContinuousGrid.shiftTable_unit
#print axioms Entangled.ContinuousGrid.unitShiftTable_scales
#print axioms Entangled.ContinuousGrid.shiftMass_measurable
#print axioms Entangled.ContinuousGrid.shiftWeight_measurable
#print axioms Entangled.ContinuousGrid.shiftMask_measurable
#print axioms Entangled.ContinuousGrid.unitShiftMask_measurable

-- Entangled/ShiftChain.lean
#print axioms Entangled.ContinuousGrid.Reference.mass_center
#print axioms Entangled.ContinuousGrid.Reference.first_center
#print axioms Entangled.ContinuousGrid.Reference.mass_time
#print axioms Entangled.ContinuousGrid.Reference.center_direction
#print axioms Entangled.ContinuousGrid.Reference.center_A_direction
#print axioms Entangled.ContinuousGrid.Reference.center_E
#print axioms Entangled.ContinuousGrid.Reference.center_A
#print axioms Entangled.ContinuousGrid.Reference.time_E
#print axioms Entangled.ContinuousGrid.Reference.Q_symmetric
#print axioms Entangled.ContinuousGrid.Reference.cancel_P
#print axioms Entangled.ContinuousGrid.Reference.cancel_star
#print axioms Entangled.ContinuousGrid.Reference.covector_eval
#print axioms Entangled.ContinuousGrid.Reference.edge_det
#print axioms Entangled.ContinuousGrid.Reference.joined_det
#print axioms Entangled.ContinuousGrid.Reference.velocity_pair
#print axioms Entangled.ContinuousGrid.Reference.velocity_path
#print axioms Entangled.ContinuousGrid.Reference.cancel_plane

-- Entangled/ShiftCone.lean
#print axioms Entangled.Cone.Control.continuousAt_envelope
#print axioms Entangled.Cone.Control.ae_differentiable_envelope
#print axioms Entangled.Cone.Control.ae_envelope_gradient
#print axioms Entangled.ContinuousGrid.enlargedMass_nonneg
#print axioms Entangled.ContinuousGrid.enlargedMass_sum
#print axioms Entangled.ContinuousGrid.enlargedMass_scale
#print axioms Entangled.ContinuousGrid.enlargedMass_sum_mul
#print axioms Entangled.ContinuousGrid.endpoint_control
#print axioms Entangled.ContinuousGrid.endpoint_bounds
#print axioms Entangled.ContinuousGrid.endpointMean_scale
#print axioms Entangled.ContinuousGrid.normal_control
#print axioms Entangled.ContinuousGrid.normal_bounds
#print axioms Entangled.ContinuousGrid.marginal_le_endpoint
#print axioms Entangled.ContinuousGrid.endpointMean_le_normal
#print axioms Entangled.ContinuousGrid.reference_bounds
#print axioms Entangled.ContinuousGrid.shiftMass_le_enlargedMass
#print axioms Entangled.ContinuousGrid.endpoint_variation
#print axioms Entangled.ContinuousGrid.normal_variation
#print axioms Entangled.ContinuousGrid.reference_bounds_right

-- Entangled/ShiftCutoff.lean
#print axioms Entangled.Transfer.cutoff_near
#print axioms Entangled.Transfer.cutoff_one
#print axioms Entangled.Transfer.cutoff_zero
#print axioms Entangled.Transfer.cutoff_smooth
#print axioms Entangled.Transfer.cutoff_compact
#print axioms Entangled.Transfer.cutoffFactor_smooth
#print axioms Entangled.Transfer.cutoffFactor_raw_support
#print axioms Entangled.Transfer.cutoffFactor_apply
#print axioms Entangled.Transfer.cutoffFactor_support
#print axioms Entangled.Transfer.cutoffFactor_pos
#print axioms Entangled.Transfer.cutoffFactor_zero
#print axioms Entangled.Transfer.cutoffFactor_deriv_zero

-- Entangled/ShiftDecay.lean
#print axioms Entangled.Transfer.partScale_pos
#print axioms Entangled.Transfer.taper_nonneg
#print axioms Entangled.Transfer.taper_dilate
#print axioms Entangled.Transfer.taper_integrable
#print axioms Entangled.Transfer.integral_taper
#print axioms Entangled.Transfer.summable_of_taper
#print axioms Entangled.Transfer.measurable_rescaledCoeff
#print axioms Entangled.Transfer.integral_norm_rescaledCoeff
#print axioms Entangled.Transfer.taperConstant_nonneg
#print axioms Entangled.Transfer.rescaledCoeff_bound
#print axioms Entangled.Transfer.piFourier_piInverse
#print axioms Entangled.Transfer.piInverse_finite_order
#print axioms Entangled.Transfer.inverse_pieces

-- Entangled/ShiftForward.lean
#print axioms Entangled.Transfer.piForward_apply
#print axioms Entangled.Transfer.clm_finite_order
#print axioms Entangled.Transfer.piForward_zero

-- Entangled/ShiftGrowth.lean
#print axioms Entangled.ContinuousGrid.cellMeasure_bounded
#print axioms Entangled.ContinuousGrid.gaussianCellFirst_bound
#print axioms Entangled.ContinuousGrid.gaussianCellSecond_bound
#print axioms Entangled.ContinuousGrid.gaussianCell_decay
#print axioms Entangled.ContinuousGrid.root_first
#print axioms Entangled.ContinuousGrid.root_second
#print axioms Entangled.ContinuousGrid.root_scale
#print axioms Entangled.ContinuousGrid.rootFirst_bound
#print axioms Entangled.ContinuousGrid.rootSecond_bound
#print axioms Entangled.ContinuousGrid.root_scale_bound

-- Entangled/ShiftHeat.lean
#print axioms Entangled.ContinuousGrid.gaussianCell_first
#print axioms Entangled.ContinuousGrid.gaussianCell_second
#print axioms Entangled.ContinuousGrid.gaussianCell_variance
#print axioms Entangled.ContinuousGrid.gaussianCell_scale
#print axioms Entangled.ContinuousGrid.gaussianCell_heat
#print axioms Entangled.ContinuousGrid.gaussianCell_positive
#print axioms Entangled.ContinuousGrid.gaussianCell_continuousAt
#print axioms Entangled.ContinuousGrid.gaussianCellFirst_continuousAt
#print axioms Entangled.ContinuousGrid.gaussianCellSecond_continuousAt
#print axioms Entangled.ContinuousGrid.shiftMass_cell
#print axioms Entangled.ContinuousGrid.shiftWeight_cell
#print axioms Entangled.ContinuousGrid.shiftMass_heat
#print axioms Entangled.ContinuousGrid.shiftMask_center
#print axioms Entangled.ContinuousGrid.shiftMass_comparison
#print axioms Entangled.ContinuousGrid.shiftMass_continuousAt
#print axioms Entangled.ContinuousGrid.shiftWeight_continuousAt
#print axioms Entangled.ContinuousGrid.shiftMask_continuousAt
#print axioms Entangled.ContinuousGrid.unitShiftMask_continuousAt

-- Entangled/ShiftProjection.lean
#print axioms Entangled.ContinuousGrid.fibre_projection
#print axioms Entangled.ContinuousGrid.symbol_pair_area
#print axioms Entangled.ContinuousGrid.edge_projection
#print axioms Entangled.ContinuousGrid.fibre_pair_projection
#print axioms Entangled.ContinuousGrid.shiftMass_projection
#print axioms Entangled.ContinuousGrid.shiftMass_support_projection
#print axioms Entangled.ContinuousGrid.shiftMass_hs_projection
#print axioms Entangled.ContinuousGrid.shiftMass_hs_bound

-- Entangled/ShiftReweight.lean
#print axioms Entangled.ContinuousGrid.shiftInput_bound
#print axioms Entangled.ContinuousGrid.shiftInput_real
#print axioms Entangled.ContinuousGrid.unitShiftTable_reweight
#print axioms Entangled.ContinuousGrid.ShiftWeights.left_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.right_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.mass_pos
#print axioms Entangled.ContinuousGrid.ShiftWeights.nonneg
#print axioms Entangled.ContinuousGrid.ShiftWeights.total_mass
#print axioms Entangled.ContinuousGrid.ShiftWeights.row_bound
#print axioms Entangled.ContinuousGrid.ShiftWeights.col_bound
#print axioms Entangled.ContinuousGrid.ShiftWeights.F_real
#print axioms Entangled.ContinuousGrid.ShiftWeights.matrix_schur
#print axioms Entangled.ContinuousGrid.ShiftWeights.unit_eq
#print axioms Entangled.ContinuousGrid.shiftEnvelope_bounds
#print axioms Entangled.ContinuousGrid.unitShiftTable_cone

-- Entangled/ShiftScalar.lean
#print axioms Entangled.ContinuousGrid.Reference.scalar_smooth
#print axioms Entangled.ContinuousGrid.Reference.ray_quadratic
#print axioms Entangled.ContinuousGrid.Reference.scalar_row
#print axioms Entangled.ContinuousGrid.Reference.scalar_column
#print axioms Entangled.ContinuousGrid.Reference.scalar_Q_column
#print axioms Entangled.ContinuousGrid.Reference.scalar_Q_row
#print axioms Entangled.ContinuousGrid.Reference.scalar_Q_shift
#print axioms Entangled.ContinuousGrid.Reference.scalar_plane

-- Entangled/ShiftSymbol.lean
#print axioms Entangled.Heat.fourier_g
#print axioms Entangled.Heat.fourier_h
#print axioms Entangled.Transfer.piFourier_prod
#print axioms Entangled.Transfer.piFourier_kernel
#print axioms Entangled.Transfer.piFourier_dilate

-- Entangled/SpatialSeries.lean
#print axioms Entangled.Transfer.kernel_complex_integrable
#print axioms Entangled.Transfer.kernel_norm_integral_le
#print axioms Entangled.Transfer.piece_integrable
#print axioms Entangled.Transfer.piece_norm_integral_le
#print axioms Entangled.Transfer.pair_piece
#print axioms Entangled.Transfer.pair_series
#print axioms Entangled.Transfer.expansion_of_spatialSeries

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

-- Entangled/SymbolBounds.lean
#print axioms Entangled.Transfer.symbolBounds_of_controlled

-- Entangled/SymbolPiece.lean
#print axioms Entangled.Transfer.symbolStretch_smooth
#print axioms Entangled.Transfer.symbolPiece_apply
#print axioms Entangled.Transfer.symbolPiece_bounds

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

-- Entangled/WindowEntries.lean
#print axioms Entangled.ContinuousGrid.WindowData.graph_μ_measurable
#print axioms Entangled.ContinuousGrid.WindowData.graph_σ_measurable
#print axioms Entangled.ContinuousGrid.WindowData.graph_F_measurable
#print axioms Entangled.ContinuousGrid.WindowData.graph_bounded_measurable
#print axioms Entangled.ContinuousGrid.WindowData.graph_op_measurable

-- Entangled/WindowGraph.lean
#print axioms Entangled.ContinuousGrid.WindowData.mass_measurable
#print axioms Entangled.ContinuousGrid.WindowData.integral_eq
#print axioms Entangled.ContinuousGrid.WindowData.pair_cost
#print axioms Entangled.ContinuousGrid.WindowData.bound
#print axioms Entangled.ContinuousGrid.realWindows_of_vertex_tests

-- Entangled/WindowHessian.lean
#print axioms Entangled.Spectral.continuous_rowHessian_entries
#print axioms Entangled.Spectral.measurable_rowHessian_of_entries

-- Entangled/WindowMeasure.lean
#print axioms Entangled.ContinuousGrid.positiveScale_pos
#print axioms Entangled.ContinuousGrid.positiveScale_measurable
#print axioms Entangled.ContinuousGrid.measurable_windowDensity
#print axioms Entangled.ContinuousGrid.window_lintegral
#print axioms Entangled.ContinuousGrid.window_lintegral_reweight
#print axioms Entangled.ContinuousGrid.unitShiftTable_measurable

-- Entangled/WindowTriangle.lean
#print axioms Entangled.ContinuousGrid.WindowData.regularization_bounds
#print axioms Entangled.ContinuousGrid.WindowData.regularization_log
#print axioms Entangled.ContinuousGrid.WindowData.exterior_from_log

-- Entangled/WindowVertex.lean
#print axioms Entangled.ContinuousGrid.Column.Diagonal.of_lintegral
#print axioms Entangled.ContinuousGrid.WindowData.starSquare_measurable
#print axioms Entangled.ContinuousGrid.WindowData.starSquare_nonneg
#print axioms Entangled.ContinuousGrid.WindowData.star_hessian_measurable
#print axioms Entangled.ContinuousGrid.WindowData.join_hessian_measurable
#print axioms Entangled.ContinuousGrid.WindowData.vertex_integral
#print axioms Entangled.ContinuousGrid.WindowData.star_hessian_integral
#print axioms Entangled.ContinuousGrid.WindowData.join_hessian_integral
