"""Check the reconstructed endpoints against an already built October submission."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


DECLARATIONS = {
    "OctoberRunningSecants": ("finite_secant", "extracted_secants"),
    "OctoberFinal": ("public_of_final", "public_of_analytic_existence"),
    "OctoberSelection": ("select_wilson_run", "source_run_selection", "source_run_selection_eq",
                         "native_bill_on_history"),
    "OctoberRefinement": ("funded_refinements",),
    "OctoberAcceptance": ("finite_law_and_mass", "accepted_from_source_witness"),
    "OctoberConstruction": ("analytic_at_order", "analytic_existence", "detailed_construction"),
    "OctoberEndpoints": ("from_construction_run", "combined", "joint", "ope"),
    "SU2Dimension": ("su2_lie_dimension", "su2_trace_color_factor", "su2_trace_limit_of_color",
                     "su2_casimir", "su2_slope_constant"),
    "OctoberSU2": ("su2_funded_observables", "su2_theory"),
    "OctoberEndpointAudit": (),
}
PUBLIC_WILSON_DECLARATIONS = {
    name: DECLARATIONS[name] for name in (
        "OctoberRunningSecants", "OctoberFinal", "OctoberSelection", "OctoberRefinement",
        "OctoberAcceptance", "OctoberConstruction", "OctoberEndpoints",
    )
} | {
    "OctoberWilsonLatticeBridge": ("square_transport", "finite_wilson_energy", "finite_wilson_law", "finite_wilson_moment", "finite_wilson_smear", "ordered_wilson_limit", "projected_wilson_limit"),
    "OctoberWilsonLimitUniqueness": ("public_wilson_limit_unique",),
    "OctoberWilsonLimitDiagonal": ("public_wilson_diagonal",),
    "OctoberPublicWilsonExtraction": ("public_wilson_common_moments", "public_wilson_diagonal_ope"),
    "OctoberWilsonPointTest": ("public_wilson_point_test",),
    "OctoberWilsonMovingPoints": ("public_wilson_moving_points",),
    "OctoberWilsonLatticeProbes": ("projected_lattice_probes", "physical_lattice_probes"),
    "OctoberPublicWilsonReplay": (),
    "OctoberWilsonRawSiteBounds": ("raw_lattice_lipschitz", "raw_rows_oscillate", "raw_rows_meet", "raw_grid_uniform"),
    "OctoberWilsonRawSites": ("projected_raw_sites", "physical_moving_raw_sites", "funded_raw_wilson_compacts"),
    "OctoberWilsonDirectionEstimate": ("directional_step",),
    "OctoberWilsonRawDerivatives": ("raw_derivative_rows_meet",),
    "OctoberWilsonDifferentiatedSites": ("projected_differentiated_sites", "funded_differentiated_sites"),
    "OctoberWeightedWilsonProbes": ("weighted_lattice_probes",),
    "ScalarOPEWithSpectators": ("grade_three_packet_scalar", "grade_three_truncated", "grade_three_factorization"),
    "OctoberScalarSpectatorTransfer": ("crossed_spectator_remainder", "spectator_vacuum_remainder"),
    "SU2Dimension": DECLARATIONS["SU2Dimension"],
    "OctoberUnselectedTraceTransfer": ("su2_wilson_trace_measurements", "grade_four_two_view_bound",
        "trace_limit_in_viewer", "two_trace_centerings", "connected_trace_limit_in_viewer", "su2_unselected_trace_limit"),
    "OctoberWilsonCeilingSites": ("projected_ceiling_sites", "weighted_ceiling_sites"),
    "OctoberWilsonTraceSites": ("su2_raw_trace_sites", "funded_su2_raw_trace_sites"),
    "OctoberWilsonReflectedSiteGram": ("raw_site_gram", "sharp_reflected_probe_bound"),
    "OctoberTraceSpectatorBounds": ("pair_width_room", "selected_trace_pair", "trace_pair_spectator_error"),
    "OctoberTraceWeight": ("trace_weighted_product",),
    "OctoberTraceSpectatorSites": ("trace_with_cleared_word",),
    "OctoberRawSpectatorTrace": ("raw_spectator_trace",),
    "TwoClusterOPE": ("two_cluster_remainder", "hilbert_finite_grade_remainder"),
    "OctoberTraceWordGram": ("separated_word_gram_remainder",),
}
PAIRS = {
    "joint": "YangMills.jointExistence",
    "combined": "YMReview.Acceptance.combined_acceptance",
    "ope": "YMReview.OPE.constructed",
    "analytic_existence": "YM.Nonperturbative.existence",
    "detailed_construction": "YangMills.constructed",
    "su2_theory": "YangMills.su2Theory",
}
FULL_DECLARATIONS = {
    "OctoberObjectEquality": (),
    "OctoberProofGraph": (),
    "OctoberKernelReplacement": (),
    "OctoberContinuum": ("continuum_with_position_tests", "continuum", "celestial", "core_point",
                        "regulator_comparison"),
    "SU2Ideal": ("SU2.matrix_double_commutator", "SU2.ideal_of_nonzero", "SU2.defining_lie_simple"),
    "OctoberSU2Simple": ("su2_simple",),
    "OctoberPositionParity": ("finite_leading", "low_read", "parity_board_on", "funded_position_parity",
                             "normalized_four", "parityEndpoint"),
    "SharpGramRoots": ("Sharp.inlet_zero_power", "Sharp.inlet_fixed", "Sharp.inlet", "Sharp.outlet",
                       "Sharp.for_table", "Sharp.habitat"),
    "SharpGramRootsAudit": (),
    "FundedMargins": ("Sharp.all_margins", "Sharp.funded_margins"),
    "FundedSharpGram": ("Sharp.funded_table", "Sharp.public_parity_gram"),
    "FundedSharpGramAudit": (),
    "OctoberAdvertisedRootsAudit": (),
    "OctoberReplacementReplay": (),
}
TRANSPORT_DECLARATIONS = {
    "OctoberGradeTransport": ("Sharp.leading_coordinate", "Sharp.leading_interval", "Sharp.factory_coordinate"),
    "OctoberGradeFour": ("Sharp.grade_four_coordinate", "Sharp.grade_four_interval"),
    "OctoberFourColumns": ("Sharp.four_bidegree", "Sharp.four_core", "Sharp.four_step"),
    "OctoberThresholdRate": ("Sharp.threshold_ratio_of_log_ge", "Sharp.threshold_ratio_eventually"),
    "FundedTrueSteps": ("Cub.ledgerHereCalibrated", "Legato.Bandage.Boutique.capCalibrated",
                        "Legato.Campaign.calibratedColumns"),
    "OctoberCoreQuota": ("Sharp.coreQuota_relative_steps", "Sharp.coreQuota_all_intervals"),
    "OctoberCorePrices": ("Sharp.two_sided_core_step", "Sharp.core_prices_interval"),
    "FundedCoreTransport": ("Sharp.funded_true_steps", "Sharp.funded_core_exponent",
                            "Sharp.funded_core_comparison"),
}
STATIONARY_DECLARATIONS = {
    "OctoberObjectEquality": (),
    "OctoberProofGraph": (),
    "OctoberKernelReplacement": (),
    "OctoberMomentumShell": ("Stationary.momentum_pole", "Stationary.momentum_pole_interval",
                            "Stationary.lattice_shell_error", "Stationary.wilson_shell_error"),
    "OctoberShellSlope": ("Stationary.wilson_shell_slope", "Stationary.wilson_shell_limit"),
    "OctoberDeterminantChannels": ("Stationary.determinant_channels", "Stationary.haloRate",
                                   "Stationary.logarithmic_channels"),
    "OctoberFourierDifference": ("Stationary.ray_second_difference",),
    "OctoberFiniteFourier": ("Stationary.recorded_transverse_mode", "Stationary.recorded_slope"),
    "OctoberStationaryConstruction": ("Stationary.stationary_measured", "Stationary.stationary_construction",
                                      "Stationary.pouring"),
    "OctoberStationaryReplay": (),
}
JOINT_STATIONARY_DECLARATIONS = {
    name: declarations for name, declarations in
    (DECLARATIONS | FULL_DECLARATIONS | STATIONARY_DECLARATIONS).items()
    if name not in ("OctoberReplacementReplay", "OctoberStationaryReplay")
} | {"OctoberStationaryAncestry": (), "OctoberJointStationaryReplay": ()}
MEASUREMENT_DECLARATIONS = {
    "OctoberMeasuredSlope": ("Stationary.measured_wilson_slope",),
    "OctoberWilsonStartup": ("Stationary.startup_wilson_slope", "Stationary.direct_determinant"),
    "OctoberWilsonGerms": ("Stationary.determinant_jets_of_peak", "Stationary.startup_determinant_jets",
                          "Stationary.startup_transverse_exact"),
    "OctoberFiniteLoopSum": ("Stationary.finite_wilson_loop_sum",),
    "SU2Dimension": DECLARATIONS["SU2Dimension"],
    "SU2Ideal": FULL_DECLARATIONS["SU2Ideal"],
    "OctoberBareWilsonSlope": ("Stationary.bare_wilson_slope", "Stationary.su2_bare_wilson_slope"),
    "OctoberRunningSecants": DECLARATIONS["OctoberRunningSecants"],
    "OctoberCouplingStep": ("finite_running_windows", "ledger_at_mesh", "adjacent_coupling_limit"),
    "OctoberFundedDeterminant": ("Stationary.selected_transverse_exact", "Stationary.funded_determinant_running"),
    "OctoberPhysicalPeriod": ("Stationary.block_power_over_side",),
    "OctoberExternalDifference": ("Stationary.external_difference_bound",),
    "OctoberMomentumQuadrature": ("Stationary.momentum_quadrature", "Stationary.momentum_quadrature_of_partials"),
    "OctoberTransverseQuadrature": ("Stationary.transverse_derivative_smooth", "Stationary.transverse_stock_eq_alpha",
                                    "Stationary.transverse_grid_to_alpha"),
    "OctoberWilsonGrid": ("Stationary.transverse_mode_grid", "Stationary.bare_wilson_awards"),
    "OctoberStripDerivatives": ("Stationary.real_trace_third", "Stationary.transverse_strip_lipschitz",
                               "Stationary.external_strip_third", "Stationary.external_strip_third_re",
                               "Stationary.transverse_strip_grid_to_alpha"),
    "OctoberFiniteMeshSlope": ("Stationary.finite_mesh_slope",),
    "OctoberVertexCharges": ("Stationary.basic_vertex_charges",),
    "OctoberBarePropagators": ("Stationary.bare_cinder_coupon", "Stationary.bare_final_coupons"),
    "OctoberBareComplex": ("Stationary.bare_dais_scalar", "Stationary.bare_final_symbols", "Stationary.bare_throne_tube"),
    "OctoberBareFreezers": ("Stationary.bare_complex_freezers",),
    "OctoberBareCharges": ("Stationary.bare_amena_charge",),
    "OctoberBareUniformStrip": ("Stationary.bare_uniform_strip",),
    "OctoberBareVertexOrders": ("Stationary.VertexOrders.back", "Stationary.VertexOrders.figure", "Stationary.VertexOrders.homogeneous_chore"),
    "OctoberBareRegulatorOrders": ("Stationary.VertexOrders.regulated_inverse", "Stationary.VertexOrders.reference_with_regulator", "Stationary.VertexOrders.figure_two_legs"),
    "OctoberBareTwoLegStrip": ("Stationary.bare_two_leg_strip",),
    "OctoberBareSeventhPower": ("Stationary.bare_wilson_seventh_power",),
    "OctoberPhysicalPeriodTails": ("Stationary.inverse_sqrt_denominator_tail", "Stationary.physical_period_weighted_tails", "Stationary.physical_period_absolute_tails"),
    "OctoberFundedPhysicalSlope": ("Stationary.physical_period_determinant", "Stationary.funded_all_periods_slope",
                                  "Stationary.funded_period_tails"),
    "OctoberDeterminantWindows": ("Stationary.funded_determinant_windows",),
    "OctoberWilsonGridParity": ("Stationary.wilson_shop_grid_even", "Stationary.wilson_shop_integer_even"),
    "OctoberEvenDifference": ("Stationary.even_mesh_difference_bound",),
    "OctoberCenteredQuadrature": ("Stationary.centered_momentum_quadrature",),
    "OctoberFourthDerivatives": ("Stationary.real_trace_fourth", "Stationary.external_strip_fourth_re", "Stationary.transverse_strip_central", "Stationary.transverse_second_grid_to_alpha"),
    "OctoberSecondOrderSlope": ("Stationary.finite_mesh_slope_quadratic",),
    "OctoberBareQuadraticSampling": ("Stationary.bare_wilson_quadratic_sampling",),
    "OctoberFundedQuadratic": ("Stationary.block_eight_over_fine_square", "Stationary.physical_period_determinant_quadratic"),
    "OctoberAbsoluteDeterminant": ("Stationary.absolute_determinant_step", "Stationary.absolute_determinant_intervals"),
    "OctoberShootingOrder": ("bare_shooting_order",),
    "OctoberBareCouplingRecovery": ("Stationary.cumulative_bare_coupling",),
    "OctoberWilsonEnergyResponse": ("wilson_law_as_energy_tilt", "wilson_energy_response",
                                   "wilson_mean_energy_antitone"),
    "OctoberWilsonFaceResponse": ("wilson_mean_single_face", "wilson_single_face_response"),
    "OctoberShootingEnergy": ("successful_wilson_energy_order",),
    "OctoberWilsonPositiveVariance": ("wilson_energy_variance_pos", "wilson_mean_energy_strictAnti"),
    "OctoberStrictShootingEnergy": ("successful_wilson_energy_strict_order",),
    "OctoberTunedBareCoupling": ("Stationary.tuned_bare_coupling",),
    "OctoberColorMatrix": ("Stationary.invariant_color_pair", "Stationary.finite_two_wave_color_matrix"),
    "OctoberFundedColor": ("Stationary.bare_transverse_color", "Stationary.funded_transverse_color"),
    "OctoberDeterminantVolumeLimit": ("Stationary.determinant_volume_limit",),
    "OctoberUniformVolume": ("Stationary.uniform_volume_intervals",),
    "OctoberGradientKernel": ("Stationary.gradient_kernel_const", "Stationary.wilson_gauge_quotient_rank"),
    "OctoberFiniteWard": ("Stationary.finite_wilson_hessian_ward", "Stationary.finite_wilson_plane_ward"),
    "OctoberFinitePolarization": ("Stationary.opposite_wave_real", "Stationary.wilson_wave_permutation"),
    "OctoberTuningSeparation": ("tuned_coupling_separation",),
    "OctoberPlaquettePressure": ("wilson_partition_shell_lower", "wilson_half_partition_shell_upper", "wilson_plaquette_pressure"),
    "OctoberFilledWilsonLoop": ("filled_wilson_loop_bound",),
    "OctoberTunedPlaquette": ("tuned_wilson_geometry", "tuned_wilson_plaquette"),
    "OctoberWilsonFreeEnergy": ("wilson_free_energy_bound",),
    "OctoberWilsonScaleLimits": ("wilson_free_energy_leading", "wilson_rescaled_plaquette_lower"),
    "OctoberTunedWilsonPressure": ("tuned_wilson_pressure_scale",),
    "OctoberRadialCore": ("Stationary.radial_core",),
    "OctoberOuterVolume": ("Stationary.outer_cube_volume",),
    "OctoberAbsoluteIntegral": ("Stationary.absolute_integral", "Stationary.absoluteGeode"),
    "OctoberAbsoluteIntegralReplay": (),
    "OctoberContinuousRegulator": ("Stationary.wilson_real_regulator",),
    "OctoberRegulatedGrid": ("Stationary.finite_regulated_log",),
    "OctoberDiagonalRegulator": ("Stationary.diagonal_regulated_log",),
    "OctoberBareGhostVertex": ("Stationary.ghostPing", "Stationary.quarry_transverse_sine",
                               "Stationary.coring_vertex", "Stationary.coring_transverse_sine"),
    "OctoberBareGhostBubble": ("Stationary.bare_ghost_bubble",),
    "OctoberGhostVertexReplay": (),
    "OctoberPoleVariation": ("Stationary.pole_nonpositive", "Stationary.waves_modulus",
                             "Stationary.shell_total_variation"),
    "OctoberShellVariationBound": ("Stationary.integrated_pole_error", "Stationary.weighted_pole_error"),
    "OctoberNinthRegulatorShell": ("Stationary.radial_twenty_four", "Stationary.ninth_shell_remainder"),
    "OctoberGhostAnnulusSymbols": ("Stationary.stone_shift", "Stationary.shadeK_rectangle",
                                  "Stationary.ninth_vertex_derivatives", "Stationary.ninth_vertex_annulus"),
    "OctoberGhostAnnulusDerivative": ("Stationary.ghost_real_annulus",),
    "OctoberGhostAnnulusPhysical": ("Stationary.bare_ghost_annulus",),
    "OctoberGhostShellIntegral": ("Stationary.bare_ghost_normalized_shell", "Stationary.bare_ghost_shell_integral"),
    "OctoberGhostDiscretization": ("Stationary.massless_ghost_scalar_bound", "Stationary.continuum_ghost_log_interval"),
    "OctoberGhostContinuum": ("Stationary.regulated_ghost_log_coefficient", "Stationary.regulated_ghost_continuum_shell", "Stationary.regulated_ghost_paid_log", "Stationary.regulated_ghost_split"),
    "OctoberBareVectorRegulator": ("Stationary.granite_axis_diagonal", "Stationary.four_regulator_tadpoles", "Stationary.bare_weighted_tadpoles"),
    "OctoberBareTadpoleInsertions": ("Stationary.ninth_film_arch", "Stationary.chisel_two_insertions", "Stationary.quarry_arch_opposite"),
    "OctoberBareRegulatorTadpoleTrace": ("Stationary.chisel_tadpole_trace",),
    "OctoberBareRegulatorTadpoleDerivative": ("Stationary.bare_tadpole_second", "Stationary.bare_tadpole_annulus"),
    "OctoberBareVectorTadpole": ("Stationary.bare_vector_direct_annulus", "Stationary.bare_vector_tadpole_annulus"),
    "OctoberBareTadpoleShell": ("Stationary.tadpole_shell_price", "Stationary.bare_tadpole_shell_zero"),
    "OctoberBareVectorLogarithm": ("Stationary.bare_vector_bubble_log",),
    "OctoberBareBlochCube": ("Stationary.bare_bloch_cube", "Stationary.bare_all_cell_jet_bounds",
                             "Stationary.bare_jet_continuity"),
    "OctoberContinuousBlochGrid": ("Stationary.continuous_bloch_grid",),
    "OctoberBareJetGrid": ("Stationary.bare_fixed_mass_grid", "Stationary.bare_ordered_grid_logarithms"),
    "OctoberFixedGridGhost": ("Stationary.fixed_grid_ghost_bound", "Stationary.fixed_grid_ghost_log_zero"),
    "OctoberGridZeroModes": ("Stationary.bare_ghost_origin_jets", "Stationary.bare_vector_origin_bubble",
                             "Stationary.bare_vector_origin_tadpole"),
}
STATIONARY_DECLARATIONS.update(MEASUREMENT_DECLARATIONS)
JOINT25_DECLARATIONS = JOINT_STATIONARY_DECLARATIONS | {
    "OctoberRadialCore": MEASUREMENT_DECLARATIONS["OctoberRadialCore"],
    "OctoberAbsoluteIntegral": MEASUREMENT_DECLARATIONS["OctoberAbsoluteIntegral"],
    "OctoberRunAcceptanceInventory": (),
    "OctoberJoint25Replay": (),
}
FINITE_HAAR_DECLARATIONS = {
    "OctoberObjectEquality": (), "OctoberProofGraph": (), "OctoberKernelReplacement": (),
    "OctoberHaarLaplace": ("Rank.chord_layer", "Rank.chord_factorial", "Rank.integral_budget"),
    "OctoberAxialHaar": ("Axial.charged_product", "Axial.charged_integral",
                         "Axial.weighted_elimination", "Axial.elimination"),
    "OctoberTreeHaarInputs": ("Rank.vacuum_shell", "Rank.vacuum_bound", "Rank.numerator_chord", "Rank.numerator"),
    "OctoberTerminalHaar": ("Rank.exact_tree_ratio", "Rank.determinant"),
    "OctoberChronologicalTrace": ("Chronological.two_gap_trace", "Chronological.finite_lip"),
    "OctoberHaarReplay": (), "OctoberChronologicalReplay": (),
}
JOINT32_DECLARATIONS = JOINT25_DECLARATIONS | FINITE_HAAR_DECLARATIONS | {"OctoberJoint32Replay": ()}
FINITE_HAAR_DECLARATIONS = FINITE_HAAR_DECLARATIONS | {
    "OctoberWilsonHaarPrice": ("Rank.wilson_face_sandwich", "Rank.wilson_face_power",
                               "Rank.wilson_face_layer", "Rank.wilson_face_gamma"),
}
SHOOTING_DECLARATIONS = {
    "OctoberInverseTrialDistance": ("scalar_distance", "track_sharp", "track"),
    "OctoberInverseTrialUniqueness": ("transported_residual", "one"),
    "OctoberRallyPicard": ("payable", "errors", "picard"),
}
INVERSE_SHOOTING_DECLARATIONS = SHOOTING_DECLARATIONS | {
    "OctoberSelection": DECLARATIONS["OctoberSelection"],
    "OctoberSummableShooting": ("Shooting.unit_stage", "Shooting.unit_paid", "Shooting.funded"),
    "OctoberActualShooting": ("Shooting.actual_nonneg", "Shooting.actual_charge", "Shooting.actual_price",
                              "Shooting.actual_relative", "Shooting.actual_campaign_pay", "Shooting.actual_summable",
                              "Shooting.actual_funded_run"),
}
COMPACT_RESET_DECLARATIONS = {
    "OctoberCompactOffering": ("compact_offering", "interval_offering"),
    "OctoberCompactDescent": ("compact_offering_factors",),
    "OctoberCompactGaugeStep": ("Surface.pullback", "Surface.descend", "compact_metric_step"),
    "OctoberFundedCompactStep": ("Shooting.funded_compact_starter", "Shooting.funded_compact_step"),
    "OctoberCoupledResponse": ("Shooting.coupled_inverse", "Shooting.coupled_zero", "Shooting.coupled_solve"),
}
JOINT35_DECLARATIONS = JOINT32_DECLARATIONS | SHOOTING_DECLARATIONS | {"OctoberJoint35Replay": ()}
JOINT36_DECLARATIONS = JOINT35_DECLARATIONS | {
    "OctoberCompactOffering": COMPACT_RESET_DECLARATIONS["OctoberCompactOffering"],
    "OctoberJoint36Replay": (),
}
JOINT37_DECLARATIONS = JOINT36_DECLARATIONS | {
    "OctoberMeadowCashier": ("OctoberRecovery.uniform_weighted_tail", "OctoberRecovery.cashier", "cashier"),
    "OctoberJoint37Replay": (),
}
JOINT38_DECLARATIONS = JOINT37_DECLARATIONS | {
    "OctoberDominatedSlots": ("dominated_slots", "limits"),
    "OctoberJoint38Replay": (),
}
JOINT39_DECLARATIONS = JOINT38_DECLARATIONS | {
    "OctoberSupportPrice": ("transfer_price", "transfer_price_iff", "cover_le_full", "at_deviation", "exceeded"),
    "OctoberJoint39Replay": (),
}
JOINT40_DECLARATIONS = JOINT39_DECLARATIONS | {
    "OctoberDyadicHeatContraction": ("dyadic_contract",),
    "OctoberJoint40Replay": (),
}
JOINT41_DECLARATIONS = JOINT40_DECLARATIONS | {
    "OctoberKernelPriceBound": ("kernel_price_bound",),
    "OctoberJoint41Replay": (),
}
JOINT43_DECLARATIONS = JOINT41_DECLARATIONS | {
    "OctoberMarkedNoiseLaw": ("marked_density_product", "recovered_density_total", "marked_noise_product", "recovered_noise_mass"),
    "OctoberJoint43Replay": (),
}
JOINT44_DECLARATIONS = JOINT43_DECLARATIONS | {
    "OctoberMarkedTagLaw": ("marked_tag_product", "recovered_chosen", "density_given_frames"),
    "OctoberJoint44Replay": (),
}
JOINT45_DECLARATIONS = JOINT44_DECLARATIONS | {
    "OctoberMarkedPushIntegral": ("marked_push_integral", "recovered_push_integral"),
    "OctoberJoint45Replay": (),
}
JOINT46_DECLARATIONS = JOINT45_DECLARATIONS | {
    "OctoberPushVariation": ("row_integral_norm", "markov_lift_integrable",
                             "recovered_push_integrand", "push_norm_integral_le"),
    "OctoberJoint46Replay": (),
}
JOINT50_DECLARATIONS = JOINT46_DECLARATIONS | {
    "OctoberPushAlgebra": ("recovered_push_slice", "recovered_push_integrable",
                           "recovered_push_add", "recovered_push_smul", "push_difference_norm"),
    "OctoberJoint50Replay": (),
}
JOINT51_DECLARATIONS = JOINT50_DECLARATIONS | {
    "OctoberHistoryBalance": ("history_source_balance", "history_integral_error_le", "recovered_partition_eq"),
    "OctoberJoint51Replay": (),
}
JOINT55_DECLARATIONS = JOINT51_DECLARATIONS | {
    "OctoberOutputComparison": ("noise_strict_pos", "recovered_density_positive", "density_continuous_out",
                                "recovered_density_integrable", "density_output_le", "recovered_step_kernel",
                                "recovered_transition_mass"),
    "OctoberJoint55Replay": (),
}
JOINT65_DECLARATIONS = JOINT55_DECLARATIONS | {
    "OctoberTaggedKernel": (
        "price_weight_joint", "recovered_penaltyWeight_cont", "penaltyZ_floor",
        "recovered_penaltyZ_pos", "frame_with_mass", "recovered_frames_meas",
        "recovered_connector_meas", "predictor_with_mass", "recovered_prediction_meas",
        "recovered_likelihood_meas", "recovered_likelihood_pos", "recovered_noise_cont",
        "recovered_noise_integrable", "tagged_observation_meas", "recovered_density_meas",
    ),
    "OctoberJoint65Replay": (),
}
JOINT67_DECLARATIONS = JOINT65_DECLARATIONS | {
    "OctoberRepresentedSources": (
        "represented_exponent_with_source", "recovered_exponentEnv", "represented_mark_with_tilt",
        "recovered_envelope", "represented_tilt_error",
    ),
    "OctoberJoint67Replay": (),
}
JOINT69_DECLARATIONS = JOINT67_DECLARATIONS | {
    "OctoberPatchReadouts": (
        "patch_frame_readout", "patch_predictor_readout",
        "recovered_frameMass_sum", "recovered_predictorMass_sum",
    ),
    "OctoberJoint69Replay": (),
}
OBSERVED_LINK_DECLARATIONS = {
    "OctoberObservedLinks": ("observed_link_bounds", "localized_noise_bound"),
}
AXIAL_WINDOW_DECLARATIONS = {
    "OctoberAxialFaceSlide": ("transverse_face_slide", "recovered_slide_le"),
    "OctoberAxialWindow": ("axial_window_cuts", "recovered_window_le", "axial_window_pair_sum"),
}
CONDITIONAL_NOISE_DECLARATIONS = {
    "OctoberConditionalNoise": ("tagged_noise_center", "tagged_noise_square", "tagged_past_orthogonal"),
}
FRAME_ACCEPTANCE_DECLARATIONS = {
    "OctoberAxialSlabAverage": ("slab_root_sum", "recovered_axial_existence", "rejected_axial_roots"),
    "OctoberFrameAcceptance": ("eligible_order_count", "eligible_tag_count", "frame_mass_uniform_upper"),
}
CONNECTOR_PRICE_DECLARATIONS = {
    "OctoberPatchReadouts": JOINT69_DECLARATIONS["OctoberPatchReadouts"],
    "OctoberConnectorPrice": ("best_le_roll_price", "actual_predictor_roll_price",
                              "sampled_branch_budget"),
}
ROLL_CHARACTER_DECLARATIONS = {
    "OctoberRollCharacter": ("roll_readout", "roll_character"),
    "OctoberRollResidues": ("roll_residue_translation", "roll_residue_uniform"),
}
POSTERIOR_RESPONSE_DECLARATIONS = {
    "OctoberPosteriorResponse": (
        "PosteriorResponse.noise_factor", "PosteriorResponse.moment_positive",
        "PosteriorResponse.actual_readout", "PosteriorResponse.moment_derivative",
        "PosteriorResponse.conditioned_derivative", "PosteriorResponse.energy_derivative",
        "PosteriorResponse.strict_energy_test",
    ),
}
POWERED_CYCLE_DECLARATIONS = {
    "OctoberPoweredCycleProjection": (
        "powered_cycle_mode", "powered_cycle_projection", "powered_cycle_haar_weight",
    ),
}
JOINT72_DECLARATIONS = JOINT69_DECLARATIONS | {
    "OctoberClosedCutoffs": (
        "weighted_tube_from_cost", "recovered_weighted_unique", "closed_frame_from_alignment",
        "recovered_frame_unique", "recovered_predictor_unique",
    ),
    "OctoberJoint72Replay": (),
}
JOINT74_DECLARATIONS = JOINT72_DECLARATIONS | {
    "OctoberPatchGaugeTransport": (
        "patch_connector", "patch_density", "recovered_updateGauged", "recovered_covary",
    ),
    "OctoberJoint74Replay": (),
}
JOINT77_DECLARATIONS = JOINT74_DECLARATIONS | {
    "OctoberObservedCovariance": (
        "recovered_blocks_go", "observed_price_pull", "recovered_noise_channel",
        "marked_channel", "recovered_channel",
    ),
    "OctoberJoint77Replay": (),
}
JOINT79_DECLARATIONS = JOINT77_DECLARATIONS | {
    "OctoberTagFactors": ("site_factor", "bond_factors", "recovered_prediction_channel",
                          "recovered_mass_channel"),
    "OctoberJoint79Replay": (),
}
JOINT83_DECLARATIONS = JOINT79_DECLARATIONS | {
    "OctoberPredictorTransport": ("recovered_predicts", "recovered_bond_gauge",
                                  "recovered_bond_pull", "recovered_bond_inv"),
    "OctoberJoint83Replay": (),
}
JOINT85_DECLARATIONS = JOINT83_DECLARATIONS | {
    "OctoberAxialFallback": ("recovered_eligible", "recovered_viable"),
    "OctoberJoint85Replay": (),
}
JOINT86_DECLARATIONS = JOINT85_DECLARATIONS | {
    "OctoberAxialSlabAverage": ("slab_root_sum", "recovered_axial_existence", "rejected_axial_roots"),
    "OctoberJoint86Replay": (),
}
JOINT87_DECLARATIONS = JOINT86_DECLARATIONS | {
    "OctoberAxialFaceSlide": ("transverse_face_slide", "recovered_slide_le"),
    "OctoberJoint87Replay": (),
}
JOINT89_DECLARATIONS = JOINT87_DECLARATIONS | AXIAL_WINDOW_DECLARATIONS | {
    "OctoberAxialRootWindow": ("rooted_slab_cuts", "recovered_total_slab"),
    "OctoberJoint89Replay": (),
}
JOINT93_DECLARATIONS = JOINT89_DECLARATIONS | {
    "OctoberAxialRouteFibers": ("counted_route_end", "traveller_successor", "recovered_vertical"),
    "OctoberJoint93Replay": (),
}
PHASE_DECLARATIONS = {
    "OctoberPhaseTrains": ("character_train", "prepared_reading", "character_distance"),
    "OctoberPhaseMoments": ("all_phase_bounds", "phase_edge"),
    "OctoberPhaseRatio": ("phase_moment_ratio",),
    "OctoberJointPhaseError": ("joint_phase_error",),
}
PROBABILITY_DECLARATIONS = {
    "OctoberFundedMaker": ("funded_maker",),
    "OctoberProbabilityForms": ("positive_reflected_weight", "collision_budget"),
    "OctoberNestedChess": ("common_cut_copy", "nested_cell_price"),
}
MIXTURE_DECLARATIONS = PHASE_DECLARATIONS | {
    "OctoberDirectionalReadings": ("directional_reading",),
    "OctoberUniformTrainBound": ("uniform_train_bound",),
}
JOINT_RECEIPTS = {
    "OctoberJoint32Replay": "october_joint32_replay.json",
    "OctoberJoint35Replay": "october_joint35_replay.json",
    "OctoberJoint36Replay": "october_joint36_replay.json",
    "OctoberJoint37Replay": "october_joint37_replay.json",
    "OctoberJoint38Replay": "october_joint38_replay.json",
    "OctoberJoint39Replay": "october_joint39_replay.json",
    "OctoberJoint40Replay": "october_joint40_replay.json",
    "OctoberJoint41Replay": "october_joint41_replay.json",
    "OctoberJoint43Replay": "october_joint43_replay.json",
    "OctoberJoint46Replay": "october_joint46_replay.json",
    "OctoberJoint50Replay": "october_joint50_replay.json",
    "OctoberJoint51Replay": "october_joint51_replay.json",
    "OctoberJoint55Replay": "october_joint55_replay.json",
    "OctoberJoint65Replay": "october_joint65_replay.json",
    "OctoberJoint67Replay": "october_joint67_replay.json",
    "OctoberJoint69Replay": "october_joint69_replay.json",
    "OctoberJoint79Replay": "october_joint79_replay.json",
    "OctoberJoint93Replay": "october_joint93_replay.json",
    "OctoberJoint89Replay": "october_joint89_replay.json",
    "OctoberJoint87Replay": "october_joint87_replay.json",
    "OctoberJoint86Replay": "october_joint86_replay.json",
    "OctoberJoint85Replay": "october_joint85_replay.json",
    "OctoberJoint83Replay": "october_joint83_replay.json",
    "OctoberJoint77Replay": "october_joint77_replay.json",
    "OctoberJoint74Replay": "october_joint74_replay.json",
    "OctoberJoint72Replay": "october_joint72_replay.json",
    "OctoberJoint45Replay": "october_joint45_replay.json",
    "OctoberJoint44Replay": "october_joint44_replay.json",
}
FINITE_REPLAYS = {"OctoberHaarReplay", "OctoberChronologicalReplay"} | JOINT_RECEIPTS.keys()
JOINT_STATIONARY_DECLARATIONS.update(MEASUREMENT_DECLARATIONS)
READING_DECLARATIONS = {
    "FundedMargins": FULL_DECLARATIONS["FundedMargins"],
    "OctoberReadingMetric": ("Sharp.tuning_norm", "Sharp.tuning_distance"),
    "OctoberTrialReadings": ("Sharp.winter_trial_readings",),
    "OctoberReadingLinear": ("Sharp.completedReadings_coe", "Sharp.completedReadings_norm"),
    "OctoberAnalyticReadings": ("Sharp.analytic_trial_readings",),
    "OctoberPhysicalReadings": ("Sharp.physical_trial_readings", "Sharp.actual_physical_readings"),
    "FundedOasisReadings": ("Sharp.funded_winding", "Sharp.funded_oasis_observables",
                            "Sharp.funded_reference_derivatives"),
    "OctoberMarkedSmears": ("Sharp.travel_stencil_derivatives", "Sharp.jewel_physical_smears"),
    "OctoberPathEnvelope": ("Sharp.rios_envelope", "Sharp.cadre_reward_ends"),
    "OctoberFreeReport": ("Sharp.amplified_report",),
    "OctoberWilsonPrefix": ("Sharp.competes_of_prefix", "Sharp.competes_extends_prefix"),
    "OctoberTransferPadding": ("Sharp.TransferPadding.dormant_ne", "Sharp.TransferPadding.makes",
                              "Sharp.TransferPadding.early", "Sharp.TransferPadding.cylinders",
                              "Sharp.TransferPadding.smears"),
    "OctoberYardCriterion": ("Sharp.family_eq_yard_iff",),
    "OctoberFloralPadding": ("Sharp.floral_padding", "Sharp.floral_beta_above_cutoff",
                             "Sharp.based_entries_injective"),
    "OctoberPositiveReference": ("Sharp.positive_reference", "Sharp.reference_above_cutoff",
                                 "Sharp.references_tend_to_infinity"),
    "OctoberFiniteFloralComparison": ("Sharp.observational_nonfloral",),
    "OctoberFloralCompanion": ("Sharp.calibrated_companion",),
    "OctoberContinuumPadding": ("Sharp.TransferPadding.final_unchanged",),
}
CONTROL_DECLARATIONS = dict.fromkeys(("OctoberObjectEquality", "OctoberProofGraph", "OctoberKernelReplacement",
                                     "ReplacementControl", "ReplayControl"), ())
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
HERE = Path(__file__).resolve().parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_finite_replay(name, content):
    receipt = JOINT_RECEIPTS.get(name, "october_joint32_replay.json")
    reference = json.loads((HERE / receipt).read_text())["modules"][name]
    kernel = reference["kernel"]
    verdict = "KERNEL_REPLACEMENTS_PASS " + " ".join(
        f"{k}={kernel[k]}" for k in ("declarations", "external", "replaced", "aliases"))
    if [line for line in content.splitlines() if line.startswith("KERNEL_REPLACEMENTS_PASS")] != [verdict]:
        raise ValueError(f"Unexpected fresh-kernel verdict for {name}")
    if name in JOINT_RECEIPTS:
        names = [line.split()[1:] for line in content.splitlines() if line.startswith("KERNEL_REPLACED ")]
        if names != [[o, "BY", a] for o, a in reference["matched_originals"]]:
            raise ValueError(f"The original names or replacement proofs differ in {name}")
    return {"kernel_replay": kernel}


def check_joint25_log(name, content):
    expected = json.loads((HERE / "run_acceptance" / "joint25_replay.json").read_text())
    if name == "OctoberJoint25Replay":
        pairs = expected["matched_originals"]
        recorded = [line for line in content.splitlines() if line.startswith("KERNEL_REPLACED")]
        if len(pairs) != 25 or recorded != [f"KERNEL_REPLACED {original} BY {alternative}" for original, alternative in pairs]:
            raise ValueError("The 25 original/replacement theorem pairs differ")
        summary = "KERNEL_REPLACEMENTS_PASS " + " ".join(
            f"{key}={expected['kernel'][key]}" for key in ("declarations", "external", "replaced", "aliases"))
        if [line for line in content.splitlines() if line.startswith("KERNEL_REPLACEMENTS_PASS")] != [summary]:
            raise ValueError("The 25-body kernel verdict differs")
        return {"kernel_replay": expected["kernel"], "matched_originals": pairs}

    inventory = expected["inventory"]
    observations = []
    for mode, roots in inventory["root_path_indices"].items():
        for root, indices in roots.items():
            for column, index in zip(inventory["columns"], indices, strict=True):
                group = "BYPASS" if column["avoid"] else "SUPPLIER"
                target = column["supplier"]
                path = inventory["paths"][index]
                if path is None:
                    observations.append(f"{group}_ABSENT {mode} {root} {target}")
                else:
                    observations.append(f"{group}_PATH {mode} {root} {target} {' > '.join(path)}")
    for mode, size in inventory["retained_declarations"].items():
        observations.append(f"SUPPLIER_GRAPH {mode} relevant_declarations={size}")
    actual = [line for line in content.splitlines() if line.startswith(("SUPPLIER_", "BYPASS_"))]
    if sorted(actual) != sorted(observations):
        raise ValueError("The 456 ancestry observations or their four graph sizes differ")
    return {"observations": inventory["observations"], "retained_declarations": inventory["retained_declarations"]}


@contextmanager
def replay_lock(out):
    # The kernel releases the lock on exit, including an interrupted replay.
    with (out / ".replay.lock").open("a+b") as lock:
        try:
            if os.name == "nt":
                import msvcrt
                if lock.tell() == 0:
                    lock.write(b"0")
                    lock.flush()
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as error:
            raise RuntimeError(f"Another replay owns {out}") from error
        yield


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Built October source containing lakefile.toml")
    parser.add_argument("review_objects", type=Path, help="Compiled committee review-objects directory")
    parser.add_argument("output", type=Path, help="New directory for local objects, logs and receipt")
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    suite = parser.add_mutually_exclusive_group()
    suite.add_argument("--public-wilson", action="store_true",
                        help="Recover six finite and limiting bridges and realize separated fields on finite Wilson lattices")
    suite.add_argument("--full-recovery", action="store_true",
                        help="Check the complete published theorem list and replay their replacement proofs together")
    suite.add_argument("--field-transport", action="store_true",
                       help="Check the field transport and its threshold bound on the funded run")
    suite.add_argument("--stationary", action="store_true",
                       help="Recover the stationary Wilson determinant, its interior shells and the three original theorem bodies")
    suite.add_argument("--joint-stationary", action="store_true",
                       help="Trace the stationary inputs from public existence and replace all 22 proofs in one kernel")
    suite.add_argument("--joint-25", action="store_true",
                      help="Reuse the 31-module joint prefix, check four supplier graphs, and replay 25 proof replacements")
    suite.add_argument("--finite-haar", action="store_true",
                       help="Recover the axial Haar, partition and chronological transfer estimates")
    suite.add_argument("--joint-32", action="store_true",
                       help="Replay all thirty-two public, stationary, Haar and chronological proof replacements")
    suite.add_argument("--inverse-shooting", action="store_true",
                       help="Recover trial comparison, inverse iteration and summable scalar changes on the published Wilson run")
    suite.add_argument("--compact-reset", action="store_true",
                       help="Recover the October gauge step on compact metric families and check the coupled scalar solver")
    suite.add_argument("--joint-35", action="store_true",
                       help="Replay the three inverse shooting inputs together with the previous thirty-two proofs")
    suite.add_argument("--joint-36", action="store_true",
                       help="Check the original October supplier together with the other thirty-five proof replacements")
    suite.add_argument("--joint-37", action="store_true",
                       help="Include the weighted tail estimate used in the original October compact gauge step")
    suite.add_argument("--joint-38", action="store_true",
                       help="Check the fixed-parameter dominated source estimate inside the compact step")
    suite.add_argument("--joint-39", action="store_true",
                       help="Include the sharp cover surcharge on regular-address deviations")
    suite.add_argument("--joint-40", action="store_true",
                       help="Include the reconstructed contraction on positive-time word vectors")
    suite.add_argument("--joint-41", action="store_true",
                       help="Include the explicit Haar-normalized bound on the original October gauge kernel")
    suite.add_argument("--observed-links", action="store_true",
                      help="Check the full and localized likelihood bounds for prescribed terminal links")
    suite.add_argument("--axial-window", action="store_true",
                      help="Bound the October axial window by its separating cuts and count all layer pairs")
    suite.add_argument("--conditional-noise", action="store_true",
                       help="Check centered conditional moments with earlier signed marks")
    suite.add_argument("--frame-acceptance", action="store_true",
                       help="Check eligible root counts and the original October frame probabilities")
    suite.add_argument("--connector-price", action="store_true",
                       help="Check the predictor price comparison for every October gauge group")
    suite.add_argument("--roll-character", action="store_true",
                       help="Check the Fourier factor and exact periodization of the October roll law")
    suite.add_argument("--posterior-response", action="store_true",
                      help="Verify the normalized tag response at prescribed October endpoints")
    suite.add_argument("--powered-cycles", action="store_true",
                       help="Check the class-angle projection for the powers of terminal Wilson loops")
    suite.add_argument("--joint-93", action="store_true",
                       help="Recover counted coordinate routes and the axial transport recurrence")
    suite.add_argument("--joint-89", action="store_true",
                       help="Recover the full axial slab from the cuts seen by its specified root")
    suite.add_argument("--joint-87", action="store_true",
                       help="Charge each transverse plaquette once in the axial slide")
    suite.add_argument("--joint-86", action="store_true",
                       help="Recover the axial root theorem from the sum over every root of every slab")
    suite.add_argument("--joint-85", action="store_true",
                       help="Recover axial eligibility and simultaneous branch viability on all patches")
    suite.add_argument("--joint-83", action="store_true",
                       help="Recover October predictor transport through gauge changes and signed reflections")
    suite.add_argument("--joint-79", action="store_true",
                       help="Recover both probability and prediction factors before summing the physical tags")
    suite.add_argument("--joint-77", action="store_true",
                       help="Recover observed bond, marked tag and calendar covariance at the public targets")
    suite.add_argument("--joint-74", action="store_true",
                       help="Recover the periodic connector and density laws from patch gauge transport")
    suite.add_argument("--joint-72", action="store_true",
                       help="Replay the 72 original bodies including both uniqueness cutoffs")
    suite.add_argument("--joint-69", action="store_true",
                       help="Recover the patch frame and predictor laws inside the original October kernel")
    suite.add_argument("--joint-67", action="store_true",
                       help="Recover the block, push and represented-history public theorem bodies together")
    suite.add_argument("--joint-65", action="store_true",
                       help="Recover all 17 public theorems of the October RG.Block module together")
    suite.add_argument("--joint-55", action="store_true",
                       help="Recover the positive conditional October transition at each history level")
    suite.add_argument("--joint-51", action="store_true",
                       help="Recover the partition theorem from signed source transport through every October scale")
    suite.add_argument("--joint-50", action="store_true",
                       help="Recover all six public theorems of the October RG.Push module together")
    suite.add_argument("--joint-46", action="store_true",
                       help="Recover joint integrability from the exact normalized row norm")
    suite.add_argument("--joint-45", action="store_true",
                       help="Recover preservation of the source integral from an outgoing bounded mark")
    suite.add_argument("--joint-44", action="store_true",
                        help="Integrate the predictor tags independently after the shared frames are fixed")
    suite.add_argument("--joint-43", action="store_true",
                       help="Recover both October normalizers from the marked-link product law")
    suite.add_argument("--positive-preparation", action="store_true",
                       help="Check the same-family Maker, positive Wilson form and two-grid chessboard estimates")
    suite.add_argument("--phase-mixtures", action="store_true",
                       help="Check directional moment ratios and uniform train bounds on the October resolution")
    suite.add_argument("--phase-preparation", action="store_true",
                       help="Recover finite phase readings through unselected Wilson train moments")
    suite.add_argument("--activity-readings", action="store_true",
                       help="Check the normalized regular and forced activity readings")
    suite.add_argument("--replacement-controls", action="store_true",
                       help="Run the replacement replay on a two-root example and two negative controls")
    parser.add_argument("--through", choices=tuple(DECLARATIONS | PUBLIC_WILSON_DECLARATIONS | FULL_DECLARATIONS | TRANSPORT_DECLARATIONS | JOINT_STATIONARY_DECLARATIONS | JOINT93_DECLARATIONS | ROLL_CHARACTER_DECLARATIONS | CONNECTOR_PRICE_DECLARATIONS | CONDITIONAL_NOISE_DECLARATIONS | AXIAL_WINDOW_DECLARATIONS | FRAME_ACCEPTANCE_DECLARATIONS | OBSERVED_LINK_DECLARATIONS | POWERED_CYCLE_DECLARATIONS | POSTERIOR_RESPONSE_DECLARATIONS | INVERSE_SHOOTING_DECLARATIONS | COMPACT_RESET_DECLARATIONS | FINITE_HAAR_DECLARATIONS | STATIONARY_DECLARATIONS | PHASE_DECLARATIONS | PROBABILITY_DECLARATIONS | MIXTURE_DECLARATIONS | READING_DECLARATIONS | CONTROL_DECLARATIONS),
                        help="Save a verified prefix through this module for a later --resume")
    parser.add_argument("--resume", action="store_true",
                        help="Continue an interrupted replay after verifying its completed prefix")
    args = parser.parse_args()
    source = args.submission.resolve()
    review = args.review_objects.resolve()
    out = args.output.resolve()
    if args.resume:
        if not (out / "result.json").is_file():
            parser.error("--resume needs the previous result.json in the output directory")
    else:
        out.mkdir(parents=True, exist_ok=False)
    with replay_lock(out):
        replay(args, source, review, out)


def replay(args, source, review, out):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"

    def lake(*command):
        return subprocess.check_output([args.lake, "env", *command], cwd=source, env=env, text=True).strip()

    lean = lake("which", "lean")
    version = lake("lean", "--version")
    if "version 4.32.0," not in version or "8c9756b28d64dab099da31a4c09229a9e6a2ef35" not in version:
        raise RuntimeError(f"Unexpected October toolchain: {version}")
    base = lake("printenv", "LEAN_PATH")
    uses_review = not (args.observed_links or args.powered_cycles or args.posterior_response or args.field_transport or args.replacement_controls or args.stationary or
                       args.activity_readings or args.phase_preparation or args.positive_preparation or args.phase_mixtures or args.finite_haar or args.inverse_shooting or args.compact_reset)
    search_paths = [str(out), str(review), base] if uses_review else [str(out), base]
    env["LEAN_PATH"] = os.pathsep.join(search_paths)
    record = {"lean": version, "status": "running", "review_modules": {}, "exercises": {}}
    record["suite"] = "full-recovery" if args.full_recovery else "six-endpoints"
    if args.public_wilson:
        record["suite"] = "public-wilson"
    if args.field_transport:
        record["suite"] = "field-transport"
    if args.stationary:
        record["suite"] = "stationary"
    if args.joint_stationary:
        record["suite"] = "joint-stationary"
    if args.joint_25:
        record["suite"] = "joint-25"
    if args.finite_haar:
        record["suite"] = "finite-haar"
    if args.joint_32:
        record["suite"] = "joint-32"
    if args.inverse_shooting:
        record["suite"] = "inverse-shooting"
    if args.compact_reset:
        record["suite"] = "compact-reset"
    if args.joint_35:
        record["suite"] = "joint-35"
    if args.joint_36:
        record["suite"] = "joint-36"
    if args.joint_37:
        record["suite"] = "joint-37"
    if args.joint_38:
        record["suite"] = "joint-38"
    if args.joint_39:
        record["suite"] = "joint-39"
    if args.joint_40:
        record["suite"] = "joint-40"
    if args.axial_window:
        record["suite"] = "axial-window"
    if args.conditional_noise:
        record["suite"] = "conditional-noise"
    if args.frame_acceptance:
        record["suite"] = "frame-acceptance"
    elif args.connector_price:
        record["suite"] = "connector-price"
    if args.roll_character:
        record["suite"] = "roll-character"
    if args.posterior_response:
        record["suite"] = "posterior-response"
    if args.powered_cycles:
        record["suite"] = "powered-cycles"
    if args.observed_links:
        record["suite"] = "observed-links"
    if args.joint_93:
        record["suite"] = "joint-93"
    elif args.joint_89:
        record["suite"] = "joint-89"
    elif args.joint_87:
        record["suite"] = "joint-87"
    elif args.joint_86:
        record["suite"] = "joint-86"
    elif args.joint_85:
        record["suite"] = "joint-85"
    elif args.joint_83:
        record["suite"] = "joint-83"
    elif args.joint_79:
        record["suite"] = "joint-79"
    elif args.joint_77:
        record["suite"] = "joint-77"
    elif args.joint_74:
        record["suite"] = "joint-74"
    elif args.joint_72:
        record["suite"] = "joint-72"
    elif args.joint_69:
        record["suite"] = "joint-69"
    elif args.joint_67:
        record["suite"] = "joint-67"
    elif args.joint_65:
        record["suite"] = "joint-65"
    elif args.joint_55:
        record["suite"] = "joint-55"
    elif args.joint_51:
        record["suite"] = "joint-51"
    elif args.joint_50:
        record["suite"] = "joint-50"
    elif args.joint_46:
        record["suite"] = "joint-46"
    elif args.joint_45:
        record["suite"] = "joint-45"
    elif args.joint_44:
        record["suite"] = "joint-44"
    elif args.joint_43:
        record["suite"] = "joint-43"
    elif args.joint_41:
        record["suite"] = "joint-41"
    if args.phase_mixtures:
        record["suite"] = "phase-mixtures"
    if args.positive_preparation:
        record["suite"] = "positive-preparation"
    if args.phase_preparation:
        record["suite"] = "phase-preparation"
    if args.activity_readings:
        record["suite"] = "activity-readings"
    if args.replacement_controls:
        record["suite"] = "replacement-controls"
    if uses_review:
        for name in ("CombinedAcceptance", "AcceptanceSpec", "OPECheck", "OPESpec"):
            record["review_modules"][name] = sha256(review / (name + ".olean"))
    receipt = out / "result.json"
    previous = {}
    if args.resume:
        saved = json.loads(receipt.read_text())
        if saved["lean"] != version or saved["review_modules"] != record["review_modules"]:
            raise RuntimeError("Lean or committee objects differ from the interrupted replay")
        previous = saved["exercises"]
    manifest = sha256(source / "SOURCES.sha256")
    if manifest != "7b4aefb2b7554495342c87ae9123e3e4137d02f0c03a08ed3eefe5988f4d9329":
        raise RuntimeError("Unexpected October source manifest")
    record["source_manifest_sha256"] = manifest

    def checkpoint():
        temporary = receipt.with_suffix(".json.tmp")
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(receipt)

    modules = dict(TRANSPORT_DECLARATIONS if args.field_transport else DECLARATIONS)
    if args.public_wilson:
        modules = PUBLIC_WILSON_DECLARATIONS
    if args.stationary:
        modules = STATIONARY_DECLARATIONS
    if args.joint_stationary:
        modules = JOINT_STATIONARY_DECLARATIONS
    if args.joint_25:
        modules = JOINT25_DECLARATIONS
    if args.finite_haar:
        modules = FINITE_HAAR_DECLARATIONS
    if args.joint_32:
        modules = JOINT32_DECLARATIONS
    if args.inverse_shooting:
        modules = INVERSE_SHOOTING_DECLARATIONS
    if args.compact_reset:
        modules = COMPACT_RESET_DECLARATIONS
    if args.joint_35:
        modules = JOINT35_DECLARATIONS
    if args.joint_36:
        modules = JOINT36_DECLARATIONS
    if args.joint_37:
        modules = JOINT37_DECLARATIONS
    if args.joint_38:
        modules = JOINT38_DECLARATIONS
    if args.joint_39:
        modules = JOINT39_DECLARATIONS
    if args.joint_40:
        modules = JOINT40_DECLARATIONS
    if args.axial_window:
        modules = AXIAL_WINDOW_DECLARATIONS
    if args.conditional_noise:
        modules = CONDITIONAL_NOISE_DECLARATIONS
    if args.frame_acceptance:
        modules = FRAME_ACCEPTANCE_DECLARATIONS
    elif args.connector_price:
        modules = CONNECTOR_PRICE_DECLARATIONS
    if args.roll_character:
        modules = ROLL_CHARACTER_DECLARATIONS
    if args.posterior_response:
        modules = POSTERIOR_RESPONSE_DECLARATIONS
    if args.powered_cycles:
        modules = POWERED_CYCLE_DECLARATIONS
    if args.observed_links:
        modules = OBSERVED_LINK_DECLARATIONS
    if args.joint_93:
        modules = JOINT93_DECLARATIONS
    elif args.joint_89:
        modules = JOINT89_DECLARATIONS
    elif args.joint_87:
        modules = JOINT87_DECLARATIONS
    elif args.joint_86:
        modules = JOINT86_DECLARATIONS
    elif args.joint_85:
        modules = JOINT85_DECLARATIONS
    elif args.joint_83:
        modules = JOINT83_DECLARATIONS
    elif args.joint_79:
        modules = JOINT79_DECLARATIONS
    elif args.joint_77:
        modules = JOINT77_DECLARATIONS
    elif args.joint_74:
        modules = JOINT74_DECLARATIONS
    elif args.joint_72:
        modules = JOINT72_DECLARATIONS
    elif args.joint_69:
        modules = JOINT69_DECLARATIONS
    elif args.joint_67:
        modules = JOINT67_DECLARATIONS
    elif args.joint_65:
        modules = JOINT65_DECLARATIONS
    elif args.joint_55:
        modules = JOINT55_DECLARATIONS
    elif args.joint_51:
        modules = JOINT51_DECLARATIONS
    elif args.joint_50:
        modules = JOINT50_DECLARATIONS
    elif args.joint_46:
        modules = JOINT46_DECLARATIONS
    elif args.joint_45:
        modules = JOINT45_DECLARATIONS
    elif args.joint_44:
        modules = JOINT44_DECLARATIONS
    elif args.joint_43:
        modules = JOINT43_DECLARATIONS
    elif args.joint_41:
        modules = JOINT41_DECLARATIONS
    if args.phase_mixtures:
        modules = MIXTURE_DECLARATIONS
    if args.positive_preparation:
        modules = PROBABILITY_DECLARATIONS
    if args.phase_preparation:
        modules = PHASE_DECLARATIONS
    if args.activity_readings:
        modules = READING_DECLARATIONS
    if args.replacement_controls:
        modules = CONTROL_DECLARATIONS
    if args.full_recovery:
        modules.update(FULL_DECLARATIONS)
    names = list(modules)
    if args.through and args.through not in modules:
        raise ValueError(f"{args.through} is outside the selected suite {record['suite']}")
    end = names.index(args.through) + 1 if args.through else len(names)
    if any(name in previous for name in names[end:]):
        raise ValueError("This output already contains a later module than --through")
    try:
        for name in names[:end]:
            declarations = modules[name]
            directory = HERE / "replacement_controls" if name in ("ReplacementControl", "ReplayControl") else HERE
            src = directory / (name + ".lean")
            obj = out / (name + ".olean")
            log = out / (name + ".log")
            source_hash = sha256(src)
            cached = previous.get(name, {})
            if (cached.get("exit") == 0 and obj.is_file() and log.is_file()
                    and cached.get("source_sha256") == source_hash
                    and cached.get("object_sha256") == sha256(obj)
                    and cached.get("log_sha256") == sha256(log)):
                if name in ("OctoberRunAcceptanceInventory", "OctoberJoint25Replay"):
                    cached.update(check_joint25_log(name, log.read_text()))
                if name in FINITE_REPLAYS:
                    cached.update(check_finite_replay(name, log.read_text()))
                record["exercises"][name] = cached
                print(f"{name} already verified", flush=True)
                continue
            # Re-elaborate each later module against the new dependency prefix.
            previous = {}
            checkpoint()
            options = ["-j1"]
            if name in ("OctoberReplacementReplay", "OctoberStationaryReplay", "OctoberJointStationaryReplay", "OctoberJoint25Replay",
                        "OctoberAbsoluteIntegralReplay", "OctoberGhostVertexReplay") or name in FINITE_REPLAYS:
                options.extend(["-DmaxHeartbeats=0", "-DmaxRecDepth=4096"])
            with log.open("w") as stream:
                result = subprocess.run(
                    [lean, *options, "--root=" + str(directory), "-o", str(obj), str(src)],
                    cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT,
                )
            content = log.read_text()
            reports = {
                symbol: [a.strip() for a in axioms.split(",") if a.strip()]
                for symbol, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", content)
            }
            if sha256(src) != source_hash:
                raise RuntimeError(f"Source changed during elaboration: {src}")
            row = {"source_sha256": source_hash, "exit": result.returncode,
                   "log_sha256": sha256(log), "axioms": reports}
            record["exercises"][name] = row
            if result.returncode or re.search(r": warning:", content):
                raise RuntimeError(f"{name} failed its Lean or warning check: {log}")
            namespace = {"TwoClusterOPE": "YM.OctoberReview", "OctoberTraceWordGram": "YM.OctoberReview",
                         "OctoberDyadicHeatContraction": "YM.OctoberReview",
                         "ScalarOPEWithSpectators": "YM.OctoberReview", "SU2Dimension": "YM.OctoberReview",
                         "FundedTrueSteps": "YM.PhysicalNext.Repeat",
                         "OctoberSupportPrice": "YM.PhysicalNext.Repeat.Meadow.OctoberRecovery",
                         "OctoberDominatedSlots": "YM.PhysicalNext.Repeat.Meadow.OctoberRecovery",
                         "OctoberMeadowCashier": "YM.PhysicalNext.Repeat.Meadow",
                         "OctoberRallyPicard": "YM.FullVolume.Amp.Rally.OctoberInverse",
                         "OctoberInverseTrialDistance": "YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse",
                         "OctoberInverseTrialUniqueness": "YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse"
                         }.get(name, "OctoberRecovery")
            if name in MIXTURE_DECLARATIONS or name in PROBABILITY_DECLARATIONS:
                namespace = "YM.OctoberReview"
            if name in ("OctoberCompactOffering", "OctoberCompactDescent", "OctoberCompactGaugeStep"):
                namespace = "YM.PhysicalNext.Repeat.Rain.OctoberRecovery"
            if set(reports) != {f"{namespace}.{d}" for d in declarations}:
                raise RuntimeError(f"Unexpected axiom report in {log}")
            if any(set(axioms) - AXIOMS for axioms in reports.values()):
                raise RuntimeError(f"Unapproved axiom in {log}")
            if name in ("OctoberRunAcceptanceInventory", "OctoberJoint25Replay"):
                row.update(check_joint25_log(name, content))
            if name in FINITE_REPLAYS:
                row.update(check_finite_replay(name, content))
            if name == "ReplayControl":
                expected = ("replaced=2 aliases=0", "Control rejected the unreplaced project axiom",
                            "Control rejected a theorem of the wrong type")
                if any(line not in content for line in expected):
                    raise RuntimeError(f"Missing replacement control verdict in {log}")
                row["controls"] = content.splitlines()
            if name == "OctoberStationaryAncestry":
                paths = [line.removeprefix("STATIONARY_PATH ").split(" > ")
                         for line in content.splitlines() if line.startswith("STATIONARY_PATH ")]
                expected = {"YM.Stationary.haloRate", "YM.Stationary.poleSpin", "YM.Stationary.pouring"}
                if len(paths) != 3 or {p[-1] for p in paths} != expected or any(
                        p[0] != "YangMills.jointExistence" for p in paths):
                    raise RuntimeError(f"Missing stationary dependency path from the joint existence theorem in {log}")
                row["dependency_paths"] = paths
            if name == "OctoberEndpointAudit":
                matches = re.findall(r"^OctoberRecovery\.(\w+) matches ([\w.]+); .+$", content, re.M)
                if len(matches) != len(PAIRS) or dict(matches) != PAIRS:
                    raise RuntimeError(f"Incomplete endpoint type and dependency checks in {log}")
                if "Positive control found the original joint" not in content:
                    raise RuntimeError(f"Missing positive control in {log}")
                row["dependency_checks"] = content.splitlines()
            if name == "OctoberAdvertisedRootsAudit":
                manifest = (source / "verification/joint-headlines.txt").read_text().splitlines()
                expected = manifest + [PAIRS["combined"], PAIRS["ope"]]
                matches = re.findall(r"^Recovered ([\w.]+) as ([\w.]+); same closed type, "
                                     r"no reference to original; axioms \[[^\]]*\]$", content, re.M)
                if ([reference for reference, _ in matches] != expected
                        or len({name for _, name in matches}) != len(expected)
                        or "Checked 17 October manifest roots and 2 committee roots" not in content):
                    raise RuntimeError(f"Incomplete original theorem checks in {log}")
                six = re.findall(r"^OctoberRecovery\.(\w+) matches ([\w.]+); reached (\d+) suppliers "
                                 r"and bypassed (\d+) endpoints and assemblers$", content, re.M)
                if (len(six) != len(PAIRS) or {r: o for r, o, _, _ in six} != PAIRS
                        or any(int(avoided) != 12 or int(suppliers) !=
                               (8 if r in {"analytic_existence", "detailed_construction"} else 10)
                               for r, _, suppliers, avoided in six)):
                    raise RuntimeError(f"Unpruned six-endpoint dependency check failed in {log}")
                row["original_to_recovery"] = dict(matches)
                uses = re.findall(r"^OCTOBER_ORIGINAL_ROOTS ([\w.]+) \[([\w.,]*)\]$", content, re.M)
                if [name for name, _ in uses] != [name for _, name in matches]:
                    raise RuntimeError(f"Incomplete original dependency inventory in {log}")
                dependencies = {name: words.split(",") if words else [] for name, words in uses}
                for original, replacement in matches:
                    reached = dependencies[replacement]
                    if original in reached or reached != [root for root in expected if root in reached]:
                        raise RuntimeError(f"Invalid original dependency inventory for {replacement}")
                row["original_roots_used_by_recovery"] = dependencies
            if name == "OctoberPublicWilsonReplay":
                matches = re.findall(r"^OCTOBER_LATTICE_BRIDGE (\S+) (\S+)$", content, re.M)
                expected = ["energy_eq", "law_eq", "moment_eq", "smear_eq", "fromWilson", "wilsonLimit"]
                if [original for _, original in matches] != ["YangMills." + item for item in expected]:
                    raise RuntimeError(f"Incomplete public Wilson bridge type checks in {log}")
                row["matched_statements"] = dict(matches)
            if name in ("OctoberReplacementReplay", "OctoberStationaryReplay", "OctoberJointStationaryReplay",
                        "OctoberAbsoluteIntegralReplay", "OctoberGhostVertexReplay"):
                match = re.search(r"^KERNEL_REPLACEMENTS_PASS declarations=(\d+) external=(\d+) "
                                  r"replaced=(\d+) aliases=(\d+)$", content, re.M)
                expected_count = {"OctoberReplacementReplay": 19, "OctoberStationaryReplay": 3,
                                  "OctoberJointStationaryReplay": 22, "OctoberAbsoluteIntegralReplay": 1,
                                  "OctoberGhostVertexReplay": 1}[name]
                if match is None or int(match[3]) != expected_count:
                    raise RuntimeError(f"Missing simultaneous kernel replacement verdict in {log}")
                row["kernel_replay"] = dict(zip(("declarations", "external", "replaced", "aliases"),
                                                map(int, match.groups())))
            row["object_sha256"] = sha256(obj)
            checkpoint()
            print(f"{name} passed", flush=True)
        if end < len(names):
            record.update(status="checkpoint", next_module=names[end])
        else:
            record["status"] = "passed"
    except BaseException as error:
        record.update(status="failed", error=str(error))
        raise
    finally:
        checkpoint()


if __name__ == "__main__":
    main()
