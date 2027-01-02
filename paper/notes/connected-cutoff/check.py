#!/usr/bin/env python3
"""Rebuild the comparison modules in a temporary project. Never writes a score."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FINITE_ROOTS = ["OrderedAffine", "WickBoundary", "SpatialPacking", "WickDivergence", "SuperWard", "DiagonalScale", "WeakWard", "ShearColours", "ChargeWordLimit", "ChargeWords", "EnergyCompact", "ChargeVacuum", "TwoPointLattice", "StrengthSmear", "LatticeInvariant", "ChiralCoefficient", "ShortWilson", "StripWordComparison", "StripCancel", "StripMassResponse", "StripFamily"]
ROOTS = FINITE_ROOTS + ["GoldMonthComparison", "GoldFields", "GoldColumn", "MeshStrength", "WindowTranslation", "GramAdmissible", "VacuumBounds", "ScaleSum", "MarkedLimit", "PositiveType", "FlatHolonomy", "Paper.RetunedLimit",
         "MarkedPolynomial", "ForestLaw", "UniformMarks", "MinorIntegral", "MinorHeat", "MinorLimit", "MassLimit", "TraceStrip", "GramEvolution", "TraceLaw", "MirrorGauge", "ThermalReading", "PlaneTransfer", "CrossPhysical", "StripUniform", "StripCenter", "TraceIncrement", "FieldProducts", "SignCriterion", "ParityUniform", "FieldFamily", "FieldOrdered", "MassHolonomy", "AxialSelection", "SigmaLaw", "SigmaGrowth", "FamilySign", "FieldSchwinger", "FamilyCompact", "FamilyCriterion", "MeshCommon", "MeshRecovery", "MeshAgreement", "MeshRelative", "OddComparison", "ConnectedPhysical", "ColourContacts", "ChargeBound", "SusceptibilityLaw", "MeshPrefix", "OrderedCorrelation", "WindowLaws", "MassOverlap", "OverlapPath", "WindowRows", "WindowComparison", "BroadCriterion", "FlatCircle", "HiddenFlow", "MeshLocal", "HiddenCompare", "CoreMonth", "PriceMonth", "PriceSchedule", "PriceJoined", "SharpSites"]
EXTRA = {
    "Charge": "RingTheory.Nilpotent.Exp",
    "Chiral": "Analysis.Normed.Algebra.MatrixExponential",
    "Free": "LinearAlgebra.Eigenspace.Triangularizable",
    "Grassmann": "Data.Matrix.ColumnRowPartitioned",
    "Pfaffian": "Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic",
    "Pushdown": "MeasureTheory.Function.FactorsThrough",
    "Target": "Topology.Algebra.Group.Matrix",
}
AUDIT = {
    "Paper.WickStrip": """ordered_affine linear_substitution ordered_test time_product_ne_zero
       ordered_schwinger schwinger_identity
       divergence_pair divergence_square
       strip_open rotate_real rotate_I rotated_continuous rotated_differentiable
       ordered_lt_radius ordered_lt rotate_mem_radius rotate_mem identity
       rotated_holomorphic_radius rotated_holomorphic boundary_identity_mixed_radius
       boundary_identity_radius boundary_identity boundary_identity_mixed
       boundary_identity_compact""",
    "Paper.VacuumForm": """shift_pair tile_range product_bound cell_probe translated_cell cell_row_pair cell_row_symm
       cell_row_zero diagonal_of_curry
       """,
    "Paper.TileExpansion": """bound_fixed bound_diag linear_bound fixed_error_sum inner_sum_cells vacuum_cell_zero
       """,
    "Paper.TilePartition": """compact
       """,
    "Paper.Occupied.JointReading": """joint_unique replacement
       """,
    "Paper.WardInputs": """restrict
       """,
    "Paper.Interacting": """word_restriction
       """,
    "Paper.RapidWord": """fixed tendsto norm_tendsto add rapid_smul field sum adjField adjWord word
       """,
    "Paper.QuantumTheory.adjointOnDomain": """zero adjoint_smul sub comp sum
       """,
    "Paper.CompactCurrentLimit": """unique
       """,
    "Paper.Occupied.ChiralBound": """smul ratio integral cancel quotient_cost integrated_cost
       """,
    "Paper.QuantumTheory": """compact_word_vacuum compact_word_product compact_word_adjoint compact_word_current
       compact_word_conjugate bilinearFlux_inner schwartzWordSpan_eq schwartz_field_mem
       wordDomain_le wordInclusion_mem restrict_field restrict_word restrict_word_val
       restrict_continued restrict_schwinger restrict_twoPoint wordDomain_eq
       restrict_vacuum_mem restrict_supercurrent restrict_supercurrent_val
       restrict_conserved restrict_conjugateCurrent restrict_mixedRegulated
       restrict_sameRegulated restrict_bilinearFlux restrict_actionDefect
       compact_word_field word_linear
       """,
    "Paper.ChargeCore": """extend
       """,
    "Paper.Supersymmetry": """charge_word_action charge_word_mem conjugate_word_mem
       """,
    "Paper.IsChargeSequence": """augment test_compact seminorm_bound rapid_smul moving_spacelike
       profiles time_integral support eventually_plateau spacelike_difference real_profile
       conjugate_self
       """,
    "Paper.Occupied.TwoPoint": """split_normal trace_apply lift_bound lift_apply lift_translate times_apply times_translate
       deriv_times deriv_comm value_sum value_smul value_add real_map term_succ deriv_term
       jet_poly remainder normalJet_apply monomial_apply monomial_translate expansion
       coefficient_permutation coefficient_invariant contact_terms monomial_bound
       coefficient_bound lattice_contact_terms
       """,
    "Paper": """holomorphic_smear_on holomorphic_smear spatial_packing_integrable
       spatial_packing_finite spatial_packing_bound
       spatial_profile_smooth tileBox_card mem_tileBox mem_tileBox_norm tileSite_time
       tileSite_space tilePoint_add tilePoint_sub tileSite_add tileSite_sub tile_quadratic
       tile_padded_zero tile_bound_sum tileWeight_lipschitz tileBox_card_le_cubic
       origin_tile_time extensive_constant_zero vacuum_iterated_small charge_weight_count
       spatial_tile tile_error_bound spatialBase_data spatial_partition tileLocalError_apply
       tileLocalError_real tileLocalError_support tile_expansion
       chargeShift_support chargeShift_sign chargeSign_cases charge_lorentz_one chargeGrid_time
       chargeGrid_space chargeGrid_norm compact_word_radius charge_variation
       charge_increment_bound compact_test_ext chargeTimeTest_smooth charge_time_primitive
       temporalCut_apply temporalCut_isChargeSequence temporalCut_test chargeAugment_test
       temporalCut_deriv compact_iterated_currents charge_ball_spacelike
       compact_of_unit_smears chargeScale_spec chargeScale_tendsto
       truncateChargeWord_support truncateChargeWord_compact truncateChargeWord_sign
       truncateChargeTest_rapid chargeDilation_apply chargeDilation_norm lorentz_cross
       lorentz_injective poincareSmear_apply word_sectors superYangMills_word_domains
       superYangMills_of_restricted_charges superYangMills_of_local_ward lorentz_pairing
       pauli_hat_injective lorentz_inverse_apply lorentz_inverse_entry boosted_gamma
       boosted_time_gamma boosted_current_matrix spinor_upper_mul boosted_current_entry
       boosted_coefficient current_field_sum boost_time_nonneg charge_space_nonpos
       charge_time_polar boost_causal_time boost_future boost_past tilted_time_entry
       tilted_local_region lorentz_charge_primitive_fixed lorentz_charge_primitive
       conserved_charge_covariance superYangMills_from_current_tests
       chargeProfile_smooth chargeProfile_support isChargeSequence_of chargeSequence_apply
       chargeSequence_isChargeSequence exists_chargeSequence chargeSequence_support
       chargeSequence_plateau charge_iterated_limit charge_filter_neBot
       regulated_charge_limit strong_on_compact_words chargeConjugateProfile_apply
       compact_word_limits compact_word_sum_limits schwartz_complete schwartz_barrelled
       compact_schwartz_approx nested_weak_currents
       energy_ae_subsequence deficit_ae_subsequence energy_selection energy_selection_abs
       ward_selected_limit ward_energy_selection ward_energy_zero_ae energy_period_decay
       energy_slab_bound ward_energy_sign energy_negative_tail energy_negative_uniform
       energy_negative_sup energy_negative_bound energy_trace_l1 energy_trace_move
       energy_hierarchy_bound energy_hierarchy_decay energy_trace_limit
       energy_ratio_positive energy_ratio_endpoint energy_ratio_integral
       energy_ratio_hierarchy energy_ratio_first_box energy_ratio_compare energy_ratio_limit
       energy_ratio_zero energy_negative_compact energy_slab_compact
       """,
    "Paper.IsWightman": """current_conjugate_local vacuumForm_apply vacuumForm_symm vacuumForm_shift
       vacuumForm_continuous vacuumForm_contact vacuumForm_local vacuumForm_nonneg
       vacuumForm_spec vacuumForm_mixed vacuumForm_stable vacuumForm_curry
       vacuumForm_tendsto vacuumForm_conserved vacuum_bound_from_ward
       field_shift word_shift field_center word_center supercurrent_center even_supercurrent_zero
       charge_adj_field charge_adj_word charge_adj_shift charge_adj_word_swap
       charge_odd_pair charge_odd_packing charge_grid_packing charge_average_bound
       charge_odd_weak supercurrent_weak_vacuum currentVacuumMap_apply
       currentVacuumMap_tempered currentVacuumMap_shift adjointVacuumMap_apply
       adjointVacuumMap_tempered adjointVacuumMap_shift conjugateCurrent_center
       charge_weak_of_linear vacuum_mixed_diag weak_vacuum_of_mixed_diag
       compact_charge_from_vacuum compact_charges_adjoint compact_charges
       compact_limit_unique_of_shell chargeBracket_apply bracket_spatial_normalized
       bracket_spatial chargeBracket_conserved chargeBracket_time
       charge_word_stabilizes_conserved compact_charges_all compact_graph_sequence
       compact_energy_cauchy compact_inner_ext compact_charge_extension
       compact_pair_extension compact_weak_limits compact_ward_algebra charges_of_local_ward
       field_adjoint_on_domain bilinear_adjoint orthogonal_compact_words
       zero_on_compact_words actionDefect_adjoint actionDefect_local actionDefect_stable
       actionDefect_zero matrix_limit_continuous charge_after_field_continuous
       field_after_charge_continuous bilinearFlux_continuous actionDefect_limit
       transformation_from_words actionDefect_radius_four spinor_identity
       covariance_identity translate_field translate_bilinearFlux actionDefect_add
       actionDefect_shift transformation_from_one_cutoff zero_momentum_invariant
       charge_kernel_vacuum charge_translation twoPoint_detects_action
       unitActionTest_iff_single_word unitActionTest_iff_transformation adjoint_cutoff_rapid
       current_moving_action rapid_current_error moving_vacuum_odd schwartz_vacuum_word
       schwartz_vacuum schwartz_charge_word schwartz_charge schwartz_charges_of_local_ward
       word_poincare restricted_word_span word_restriction word_generated
       supersymmetry_on_word_domain supersymmetry_of_original_ward boosted_current
       tilted_local local_flux_weak_zero local_flux_unique frame_preimage
       frame_difference_apply frame_difference_weak supersymmetry_from_current_tests
       charge_vector_unique charge_limit_unique charges_unique supercurrent_sub supercurrent_local
       charge_word_shell charge_word_stabilizes word_weak_zero charge_word_limit
       supercurrent_adjoint conjugateCurrent_adjoint regulated_limits
       charge_algebra_of_regulators translationForm_inner charge_algebra_on_words
       lorentz_identity translation_add translate_zero translate_momentum trajectory_deriv
       graph_dist graph_insert graph_dense momentum_core charges_converge
       charge_core_of_energy charge_core_of_mixed compact_word_motion strong_schwartz
       word_slot_continuous compact_word_dense compact_momentum_core compact_charge_core
       conjugateCurrent_local conjugateCurrent_sub conjugate_word_shell conjugate_word_limit
       adjoint_weak_limit charge_pair_in_domain two_weak_limits charge_algebra_from_weak
       dense_domain charge_adjoint_covariant charge_vacuum charges_closable
       """,
    "Paper.Occupied.Axis": """tile_smooth tile_strip tile_compact localize_apply localize_continuous localize_bound
       average_translation average_preserves average_agrees
       """,
    "Paper.Occupied.Excision": """smooth_mask mask_error_bound mask_support mask_error_support restrict_support restrict_eq
       restrict_error
       """,
    "Paper.Occupied": """charge_translate_slope month_chiral_entry retained_penalty_bound port_chord_dist
       transition_difference transition_lipschitz gold_positive_integral pushContraction_L1
       pushContraction_lipschitz pushContraction_relative goldPush_lipschitz
       goldPush_relative goldPush_nonneg goldPush_ratio continuous_map_compact
       retainedTests_compact retainedTests_subsequence goldPush_ratio_mem
       retainedBeam_compact_test sourceBeam_quotient sourceBeam_diagonal_norm
       retainedBeam_compact_column retainedVacua_compact goldPush_vacuum retainedBeam_vacuum
       retained_integral_continuous retained_moving_subsequence retained_value_subsequence
       retainedBeam_represents retained_value_eventually gold_column_subsequence
       retained_separation retained_weak_zero retained_compact_agreement
       retained_vacuum_agreement retained_vacuum_moving retainedBeam_joint
       retainedBeam_column_joint retained_residual retained_residual_criterion
       retained_dense_agreement joint_vacuum_tests joint_vacuum_converges joint_residual
       joint_conditional_residual joint_cluster_criterion joint_dense_convergence
       retained_past_agreement retained_past_tests joint_past_tests goldMeshRadius_pos
       matched_penalties month_mesh_entries gold_column_readings month_pair_readings
       goldPush_norm_integral retainedBeam_replacement retainedBeam_diagonal_replacement
       retainedBeam_column_replacement retained_relative_limit gold_vacuum_readings
       month_column_replacement beamProbability_scaled beamProbability_test_limit
       beamProbability_compensated elected_field_tests joint_tests_past
       fiber_word_exchange word_derivative_bound exchange_last_bound spinMate_left spinMate_right
       spinColour_mate spinMate_twice subst_mate_word pairedReading_eq
       pairedReading_exchange pairedReading_conj pairedReading_squares pairedReading_append
       word_last_pair mate_extraction mate_extraction_paired spinWeight_mate
       spinWeight_delete pairWeight_last weight_exchange_first weight_exchange_second
       exchange_factorial pairedReading_step pairedReading_bound pairedReading_abs
       chiralMass_zero_le chiralMass_weighted_le pairedReading_source pairedReading_mass
       localBilinears_positive pairedReading_perm local_pair_bound local_spin_bound
       gaussian_left_absent shear_spin_support shear_spin_word fiber_spin_word
       physical_spin_word shear_mixed_support shear_mixed_word fiber_mixed_word
       physical_mixed_word signedPair_list physical_spin_signed physical_spin_signed_ofFn
       shearField_bilinear fiber_shear_column physical_shear_column
       physical_signed_spin_ofFn physical_colour_spin_sum pairedFieldFactor_nonneg
       pairedFactor_nonneg pairedFieldFactor_le pairedReading_word_append
       paired_fields_weighted shearColumn_expand pairedDegree_fermionic pairedDegree_le
       paired_column_sum paired_column_of_cost paired_column_uniform paired_column_parity
       paired_column_factorial paired_column_factorial_parity paired_column_sqrt
       pairedReading_on_sites paired_column_source paired_column_source_parity
       paired_column_local paired_column_mass paired_column_mass_parity
       chiralMass_integrable chiralMass_massPartition paired_moment_source
       paired_moment_source_parity paired_column_wilson paired_column_wilson_parity
       paired_column_wilson_local local_column_word local_column_bound
       local_column_bound_parity diagonalProduct_tame diagonalProduct_nonneg
       diagonalProduct_perm bilinearSublists_cover diagonalSum_nonneg diagonalSum_bound
       diagonalSum_integral diagonal_moment diagonal_expectation local_column_wilson
       local_column_wilson_parity mem_bilinearSublists bilinearSublists_range
       bilinearSublists_succ bilinearSublists_sum_succ bilinearSublists_expand
       bilinearSublists_series bilinearSublists_card diagonalSum_le diagonalSum_product
       diagonalSum_growth diagonalSum_growth_even diagonalProduct_odd
       local_column_wilson_growth local_column_wilson_even pairedFactor_scale
       pairedRows_scale local_column_wilson_parameter local_column_wilson_scaled
       strength_chiral_bound mesh_index_radius mesh_threshold_small mesh_index_laws
       sharp_strength_bound mesh_strength_bound pushContraction_balance
       pushContraction_chiral forest_pushContraction forest_chiral_bound gold_kernel
       goldPush_balance goldPush_chiral mesh_entries sourceBeam_read sourceBeam_chiral
       retainedBeam_total retainedBeam_expectation retainedBeam_chiral
       pushContraction_nonneg pushContraction_balanced forest_push_or_zero forest_balanced
       pushContraction_congr goldPush_congr goldPush_identify retainedBeam_identify
       sourceBeam_bare gold_bare_identify retainedBeam_quotient retainedBeam_gauge
       transition_oscillation transition_range pushContraction_range goldPush_range
       retainedBeam_uniform pushContraction_continuous goldPush_continuous
       sourceBeam_vacuum_nonneg retainedBeam_nonzero retainedBeam_continuous
       retainedBeam_test goldPush_absolute sourceBeam_sublists sourceBeam_diagonal
       retainedBeam_diagonal retainedBeam_column
       gaussian_exchange gaussian_exchange_word gaussian_plucker fiber_plucker gaussian_word_conj
       sigmaConstant_real fiber_word_conj subst_colourLeft subst_colourRight
       colourChirality_mul subst_colourPair colourPair_prod_word fiber_colour_word_conj
       fiber_pair_LL_word fiber_pair_LR_word fiber_pair_LL fiber_pair_LR fiber_word_squares
       fiber_pair_squares fiber_pair_berezin physical_pair_contact physical_pair
       fiber_vacuum_eq colour_product_le_signed colour_product_le_amplitude colour_single_le
       colour_double_le single_chiral_sum double_chiral_sum physical_colour_squares
       physical_chiral_squares double_chiral_nonneg single_chiral_zero
       physical_index_squares spinColour_cases amplitude_pair_norms physical_spin_sum
       physical_spin_sq physical_spin_bound fieldStrength_parseval fieldStrength_sq_sum
       fieldStrength_contract physical_strength_product physical_strength_contract
       physical_strength_bound same_chiral_vacuum_zero physical_spin_index_bound
       physical_spin_same_zero physical_spin_vacuum_zero physical_strength_index_bound
       physical_strength_same_zero physical_strength_vacuum_zero positive_norm_moment
       chiral_moment_absolute collisionWindow_compact collisionWindow_subset
       collisionWindow_mono jetSize_continuous jetSize_bound collision_seminorm
       collision_extend collision_unique pairDifference_reach pairDifference_separated
       pairDifference_window lattice_tempered_subsequence lattice_tempered_direct
       lattice_collision_unique orbitTranslate_apply orbitTranslate_comp
       orbitTranslate_continuous axis_extension separated_translate invariant_extension
       separated_limit_axis lattice_tempered_invariant massPoly_leading_exp
       massPoly_exp_of_leading massPoly_exp_of_vacuum massPoly_sector_exp
       massPoly_leading_step massPoly_leading_factorial chiralPair_zero chiralPair_update
       chiralMass_update chiralMass_cons chiral_source_induction chiralPair_nonneg
       chiralMass_cast chiralMass_nonneg chiralMass_repeat chiralMass_move chiral_squares
       chiralMass_pair_le chiralMass_subset chiralMass_higher chiralRaise_nodup
       chiralMass_step chiralRaise_single chiralMass_growth chiralMass_uniform
       chiralMass_axial massPoly_chiral_coeff massPoly_chiral_product massPoly_chiral_all
       mass_frame_polynomial subset_gram_geometric subset_gram_short quant_mass_geometric
       quant_mass_short amplitude_odd_word amplitude_mass_geometric amplitude_mass_short
       minor_column_degree column_mass_geometric minorFactor_nonneg column_mass_short
       minorDegree_parity column_mass_geometric_mixed column_mass_geometric_parity
       column_mass_short_mixed column_mass_short_parity integral_geometric_bound
       moment_mass_geometric baseMoment_mass_geometric moment_mass_short
       baseMoment_mass_short expectation_mass_geometric latticeCorrelation_mass_geometric
       latticeCorrelation_mass_geometric_parity expectation_mass_short
       latticeCorrelation_mass_short latticeCorrelation_mass_short_parity
       windowReading_regular windowRegular_limit window_finite_order window_dense_tests
       window_countable_probes window_joint_subsequence window_bound_of_eventual
       window_eventual_subsequence window_open_subsequence lattice_window_regular
       lattice_limit_regular lattice_window_finite_order lattice_window_subsequence
       lattice_timeOrdered_subsequence lattice_separated_subsequence window_limit_order
       lattice_period_subsequence window_diagonal lattice_window_diagonal
       lattice_timeOrdered_diagonal lattice_translation_subsequence
       on_words integral_unique gaussian_inverse gaussian_top gaussian_unique gaussian_iff
       right_contraction source_from_car mixed_linear raw_apply raw_anti raw_sq raw_vector
       raw_mixed square_neg boundary_split boundary_mixed erasers_eq boundary_ket
       boundary_bra slope_vector kernel_skew boundary_change sea_gaussian body_eq stage_eq
       filled_norm filled_sea sea_scalar filled_neg sea_scalar_neg pair_row top_unique
       top_scalar reverse_pairing top_on_filled oriented_sea physicalP_projection
       physicalQ_projection physicalJ_skew physicalJ_orthogonal physicalJ_real
       physicalJ_unitary physicalQ_intertwines physical_massless physical_kernel
       physical_reference physicalP_intertwines physical_massive_kernel physicalQ_trace
       physical_gluino_integral physical_fock_data physical_reading physical_vacuum
       density_eq sea_integral sea_expectation sea_smooth sea_sharp colourBasis_turn
       colourBasis_iso colourBasis_co colourBasis_pair colour_iso colour_co colour_transpose
       colour_spin colour_pair colour_reference colour_projector colour_doubled
       transport_inner transport_filled transport_reference transport_spectral common_vacuum
       return_transport unseam_ref unseam_changeM guard_regular ad_links coordinates_ref
       coordinates_changeM native_vacuum native_reading coordinates_smul mask_guard
       bare_eq_guarded bare_eq bare_integral bare_finite bare_expectation bare_correlation
       mark_inner initial_mark_inner initial_mark_integral fixed_line scale_beam fire_beam
       step_beam transfer_contraction transfer_mass transfer_integral contraction_integrable
       contracted_integral read_links_preserve orbit_integral first_marked_step roof_guard
       roof_reading roof_integral forest_native forest_stove forest_scalar forest_vector
       forest_lattice forest_vacuum forest_expectation forest_correlation raw_car
       raw_single_norm raw_word_bound fieldStrength_bound chiral_sum raw_bilinear_bound
       raw_strength_bound raw_field_bound raw_mixed_field_bound raw_column_bound
       amplitude_le_raw amplitude_column_bound generator_norm field_bound column_bound
       tested_bound integral_bound overlap_gram_complement overlap_gram_le massive_gram
       charge_gram massive_gram_det creation_vector creation_gen creation_reading
       berezin_pf_norm berezin_minor minor_diagonal quant_spectral_diag_re
       quant_grade_mass_bound minor_grade_bound principal_grade_bound berezin_det_norm
       mass_integral_norm amplitude_minor mass_word mass_pairs mass_word_bound
       minorFieldFactor_nonneg minorFieldFactor_le minor_field_word_bound
       minor_mixed_word_bound minor_column_weighted minor_column_bound mass_column
       mass_berezin mass_integral_bound massive_functional_norm mass_reading_bound
       mass_expectation_bound mass_correlation_bound amplitude_integrable
       gluino_mass_integrable mass_partition_value mass_moment mass_row_product
       mass_moment_power mass_heat_limit insertionCost_nonneg form_word_bound
       form_pow_word_bound gaussian_perturb_word_bound minor_heat_error_norm
       minor_schedule_bound minor_schedule_exp_bound perturbed_kernel perturbed_diff
       perturbed_column heat_pair_continuous heat_perturbed_integrable heat_integrable
       heat_simultaneous weighted_factor_nonneg heat_column_bound minor_quotient_bound
       base_vacuum heat_moment_error heat_vacuum_error heat_quotient rate_arithmetic
       heat_rate error_times_power heat_uniform heat_joint_limit mass_spectrum_norm
       mass_spectrum mass_norm_mono mass_re_mono mass_polynomial_spectrum mass_degree
       mass_factor_eq mass_factor mass_polynomial mass_polynomial_regular mass_coeff_nonneg
       mass_coeff_integrable massPoly_eval massPoly_nonneg massPoly_norm massCoeff_nonneg
       massCoeff_integrable mass_partition_expansion mass_partition_zero massCoeff_sum
       pfaffian_real_scale mass_additive_source mass_additive additive_mass
       additive_mass_pos additive_mass_nonneg additive_mass_compare mass_coeff_of_sum
       mass_sum_of_coeff mass_coeff_of_ratio mass_ratio_of_coeff inverse_power_mass
       mass_growth_iff massVacuum_degree massVacuum_nonneg massVacuum_eval
       massVacuum_integral mass_tail_bound mass_real_part_lower mass_real_part_pos
       mass_zero_free_closed mass_zero_free mass_disk_norm mass_disk_abs mass_disk_bound
       mass_ratio_of_disk mass_ratio_of_power_disk mass_disk_of_ratio mass_disk_iff
       massPoly_eval_complex gluino_source_complex massVacuum_complex additive_vacuum
       massVacuum_source massVacuum_disk_of_residual heat_limit_of_residual
       boundary_gaussian top_on_wave oriented_boundary erasers_pair thermal_boundary
       thermal_gaussian thermal_normalization thermal_scalar_square grow_cfc grow_thermal
       thermal_det graded_trace_zero wilson_trace_zero mark_base_bound mark_heat_bound
       mark_heat_quotient mass_slope_tail mass_slope_bound mass_slope_real_pos
       mass_slope_small mass_slope_of_bound massPoly_slope_spectrum
       massPoly_slope_integrable massVacuum_slope_integral massPartition_hasDerivAt
       massPartition_deriv_integral massPartition_slope_tail mass_ratio_of_slope
       mass_disk_of_slope mass_slope_criterion mass_slope_of_power_disk mass_slope_disk_iff
       chargeForm_smul chargeForm_sum bilinear_charge_sum gaussian_degree massPoly_tangent
       massPoly_chiral sigmaConstant_ne sigma_mass sigma_coeff sigma_coeff_integral
       quarter_charge sigma_odd massPoly_odd massCoeff_odd massVacuum_odd sigmaMoment_eq
       sigmaMoment_bound_iff sigmaMoment_slope_iff axial_site axial_bilinear axial_product
       axial_character axial_product_zero axial_ordered_zero axial_charge_form
       axial_marked_support axial_sigma_support axial_mass_support axial_mass_zero
       axial_mass_order axial_mass_scale axial_mass_bound axial_mass_slope descend_self
       descend_step descend_recurrence descend_reading pailEquiv_inner coordinates_inner
       mark_one orbitMark_one downMark_top downMark_empty downMark_step downMark_value
       downMark_vacuum downMark_expectation downMark_correlation forestIntegral_congr
       downMark_agrees downMark_denominator tame_envelope physicalP_collar_continuous
       filled_collar_continuous bareGauge_continuous coordinates_bareVector initialMark_tame
       orbitMark_envelope orbit_marked orbit_partition orbit_expectation orbit_correlation
       orbitNorm_value forest_conditional forest_conditional_norm forest_norm_le
       orbit_integrable orbit_nonnegative orbitNorm_agrees sharp_weight_nonneg
       sharp_weight_integrable sharpLaw_regular sharpLaw_integral sharpLaw_norm_integral
       sharpLaw_vacuum_eq sharpLaw_vacuum orbitMark_norm_integral orbitMark_mass_bound
       orbitMark_vacuum_mass orbitMark_mass_ratio descend_norm orbit_variation
       orbit_initial_norm orbit_partition_mass orbit_partition_positive orbit_mass_ratio
       forest_density_envelope forest_scale_continuous forest_background_measurable
       forest_fire_envelope forestTransfer_envelope forestIntegral_envelope
       forestTransfer_integrable forestIntegral_contraction forestStep_stove
       forestStep_preserves forestStep_base meshStep_preserves meshStep_descend meshStep_eq
       meshStep_congr meshStep_contracts meshStep_descend_norm mesh_positive
       mesh_expectation mesh_correlation mesh_mass_ratio projected_real
       projected_probability projectedGauge_integral orbit_gauge_subsequence
       retainedRatio_gram retained_integrable orbit_projected_error
       orbit_projected_compensated orbit_projected_relative orbit_level_integrable
       orbit_expectation_retained orbit_expectation_compensated orbit_expectation_relative
       orbit_scalar_eq_retained orbit_scalar_le retained_scalar_le scalarPull_measurable
       scalarPull_le scalarPull_read forest_scalar_retained orbitMark_scalar
       initial_scalar_read mesh_path_probability mesh_common_subsequence meshKernel
       meshPull_self meshPull_step meshPull_measurable meshPull_le meshPull_gauge
       meshStep_scalar_retained meshPull_retained retainedRatio_congr bareGaugeTest_read
       bareGaugeTest_measurable bareGaugeTest_le bareGaugeTest_expectation
       sharpGaugeReading_bound sharpGaugeReading_limit integral_readLinks_real
       scalarPull_gauge_le scalarPull_gauge_lower retained_scalar_lower forest_gauge_pull
       forest_gauge_le forest_gauge_lower gaugeReading_sub gaugeReading_measurable_limit
       gauge_price_bound penaltyWeight_compare penaltyWeight_bounds penaltyZ_bounds
       normalizedPenalty_bounds noise_bounds density_bounds_chosen density_bounds
       density_bounds_of_kernel su_density_bounds mesh_density_bounds mesh_path_pull
       mesh_path_read mesh_haar_upper mesh_haar_lower mesh_measurable_limit mesh_limit_haar
       meshReading_eq mesh_limit_event mesh_common_limit common_subseq_dual common_subseq
       orbit_countablyGenerated city_separable orbit_L1_secondCountable orbit_L1_separable
       retainedRatio_normalized retainedFunctional_norm_le retainedFunctional_apply
       retainedFunctional_toL1 compensatedFunctional_norm_le compensatedFunctional_toL1
       orbit_operator_subsequence jointSource_tame jointSource_sharp
       retained_integrable_of_vector_bound orbit_projected_error_integrable
       orbit_projected_error_L1 orbit_level_normalized_bound
       orbit_expectation_retained_integrable orbit_expectation_retained_L1
       retainedRatio_dist_le orbit_operator_varying approx_cauchySeq approx_limit
       approx_limit_error mesh_operator_limit gauge_operator_integrable
       mesh_operator_agreement mesh_operator_unital mesh_operator_norm_lower mesh_threshold
       mesh_joint_error mesh_joint_limit compact_test_net uniform_probe_limit
       gauge_noise_compact noise_compact kernel_likelihood_sum noise_smul_integrable
       scalarPull_noise_eq scalarPull_noise_le_of_integrable scalarPull_noise_le
       noiseProbe_zero noiseProbe_integrable noiseProbe_dist_le noiseProbe_sub
       mesh_reading_oscillation mesh_haar_L1_limit integral_oscillation event_oscillation
       mesh_marginal_integral mesh_haar_error mesh_relative_error mesh_common_relative
       pair_average_left shear_gluino second_gluino charge_row_deriv shear_pair_component
       shear_pair shear_second_gen shear_first_gluino deriv_second_zero
       shear_append_bilinear shear_support physical_bilinear_even physical_bilinear_commute
       shear_commute shear_word fiber_word physical_axial_selection quarter_word
       physical_odd_bilinears odd_bilinear_column ordered_sites_injective
       separated_bilinears_zero ordered_bilinears_zero supported_index_four
       odd_bilinear_regulators odd_bilinear_limits odd_bilinear_comparison
       productParity_count column_odd_statistics lattice_odd_statistics
       centered_odd_statistics one_point_comparison subword_statistics moment_odd_statistics
       moment_odd_chiral connected_sector partition_sector expand_sector connected_eq_sector
       connected_restrict connected_odd_statistics connected_odd_chiral
       connected_physical_support lattice_physical_sectors colour_expansion
       repeated_pair_zero signedPair_colours colourPair_square colourPair_even
       colourPair_commute colour_sub_commute colour_second_commute charge_colour_entry
       shear_colour_last shear_colour_word fiber_colour_word fiber_contact
       sigmaSiteMoment_eq_contact contact_powers contact_square contact_cube contact_fourth
       colour_diagonal_vanish colour_diagonal_two colour_diagonal_three signedPair_product
       physical_contact_selection physical_contact_odd bilinear_colours contact_same_two
       contact_same_three contact_same_vanish contact_same_nilpotent physical_cube_contact
       physical_charge_source physical_charge_moment massPrefix_nonneg massPrefix_mono
       massPrefix_mul massPrefix_mul_le coeff_zero_mul_massPrefix_le massPrefix_pow_le
       subset_gram_prefix quant_mass_prefix amplitude_mass_prefix minor_column_finite
       column_mass_prefix moment_mass_prefix baseMoment_mass_prefix amplitude_charge_moment
       baseMoment_charge massCoeff_sum_le_charge mixed_bound_by_charge susceptibility_fixed
       susceptibility_integral susceptibility_normalized susceptibility_mass
       susceptibility_regulators mesh_prefix_ratio pairedSource_skew pairedSource_update
       pairedSource_gaussian source_conjugate source_overlap_orthogonal source_diagonal_zero
       source_kernel_det_ne source_overlap_relation source_overlap_det_ne
       pairGenerating_update pairGenerating_zero pairGenerating_kernel
       pairGenerating_zero_iff source_affine_pos sourceDifference_nonneg
       source_affine_difference pairGenerating_ne pairGenerating_conj pairGenerating_half
       pairGenerating_pos pairGenerating_difference colour_difference colour_product_nonneg
       signed_product_nonneg signed_variation separated_amplitude separated_amplitude_nonneg
       sigmaSiteMoment_nonneg sigmaSiteMoment_variation signedPair_central
       signedPair_product_perm sharpLaw_expectation separated_integrable separated_reading
       order_variation order_variation_all bilinear_column_expand sigmaSiteMoment_perm
       sigma_ordered mixed_signed_reading mixed_signed_bound ordered_correlation_bound
       smooth_ordered_bound sharp_ordered_bound orderedWindow_time orderedWindow_tsupport
       orderedWindow_support chiralWindow_mem chiralVariation_nonneg chiralVariation_le
       chiralWindow_bound window_separable windowFunctional_eval windowFunctional_norm
       window_subsequence chiral_window_subsequence massPoly_second massValue_mono
       massPartition_ge_zero_mass massOverlap_integrable massOverlap_bounds
       massRatio_of_overlap massDisk_of_overlap reverse_overlap_slice
       reverse_overlap_weighted reverse_overlap_step push_overlap_lower overlapPush_self
       overlapPush_step overlapPush_law reverse_overlap_path mesh_reverse_overlap
       orderedWindow_closed orderedWindow_compact orderedWindow_interior
       orderedWindow_cutoff orderedWindow_probe totalBilinear_site totalBilinear_reading
       totalBilinear_window totalBilinear_row_product totalBilinear_site_rows
       totalBilinear_rows totalBilinear_rows_norm totalBilinear_rows_bound
       totalBilinear_window_rows chiralWindow_rows_bound dense_measurements
       chiralFunctional_eval chiralFunctional_bound chiral_dense_comparison signedPair_eq
       signedPair_sum signedPair_pow sigma_fiber_integrable sigmaMoment_sites
       sigmaMoment_of_sites sigmaMoment_site_growth massCoeff_of_sites
       mass_ratio_site_growth compensated_subsequence compensated_vacuum
       compensated_normalize compensated_vector_bound mesh_same_partition
       mesh_compensated_limit price_chain path_price_upper mesh_compensated_bound mesh_frost
       mesh_frost_ledger mesh_frost_bound mesh_paid_chain mesh_site_sum mesh_price_per_site
       mesh_per_site_bound mesh_uniform_bound mesh_compensated_error mesh_local_subsequence
       hidden_temp hidden_flow_separation hiddenFold_cons hidden_average_other
       hiddenFold_product_list hidden_average_product hiddenFold_integral
       hidden_average_product_integral hidden_average_product_weight wilsonWeight_hidden
       hiddenBulk_congr hiddenStar_congr hiddenBulk_move hiddenStar_other
       hiddenStarMean_update hiddenStarMean_congr hiddenStarMean_move hiddenStar_nonneg
       hiddenBulk_nonneg hiddenStarMean_nonneg hiddenStar_continuous hiddenBulk_continuous
       hiddenStarMean_continuous hiddenMove_joint hiddenMarginal_congr
       hiddenMarginal_integral marginalIntegral_eq marginalCorrelation_eq
       marginalCorrelation_smooth marginalCorrelation_sharp six_mean six_mean_gap_sharp
       six_mean_gap hiddenMove_face_action hiddenMove_face_haar hiddenMove_face_size
       hiddenMove_face_size_flat hiddenWeight_of_size_eq hiddenMove_face_weight_flat
       hiddenStar_flat hiddenStarMean_flat hiddenWeight_continuous_of hiddenWeight_nonneg_of
       hiddenWeight_nonneg hiddenWeight_bounded hiddenWeight_action_nonneg
       hiddenWeight_action_bounded hiddenSix_integrable hiddenSix_pos hiddenSix_smooth
       hiddenSix_action hiddenSix_sharp hidden_six_penalty hiddenStarMean_penalty
       hiddenStarMean_interval starRatio_smooth starRatio_sharp hiddenMarginal_factor
       marginalIntegral_factor marginalIntegral_ratio factoredCorrelation_eq
       factoredCorrelation_smooth factoredCorrelation_sharp hidden_center_exists
       hidden_center_unique hidden_star_disjoint starRatio_flat starRatio_flat_sharp
       six_integral_le_one six_integral_change faceSixthNorm_pow faceSixthNorm_nonneg
       starRatio_integral starRatio_compare starRatio_smooth_sharp core_radius_log_sq
       core_tail_uniform core_tail_tendsto_filter core_tail_tendsto core_haar_shell
       core_haar_bound core_haar_quartic core_haar_lower faceSixthNorm_abs
       faceSixthNorm_eq_lpNorm faceSixthNorm_const_smul faceSixthNorm_add_le
       faceSixthNorm_reverse faceSixthNorm_normalize_memLp faceSixthNorm_normalize
       starRatio_compare_raw core_log_remainder core_size core_log_shift core_flow
       core_log_error core_inside core_scale_ready core_outside core_relative_bound
       core_tail_shifted coreSmooth_eq coreSmooth_bounded coreSmooth_unit
       core_match_at_shift core_match starRatio_matched_at_shift starRatio_matched
       starRatio_summable starRatio_month_at_shift starRatio_month price_extend price_flat
       priceArgument_actual priceArgument_smooth priceJet_smooth priceJet_scale
       smooth_flat_price smooth_partial_zero priceJet_flat priceChart_smooth priceChart_zero
       priceChart_actual priceJet_compact priceJet_small priceFace_jet priceFace_smooth
       priceFace_regular priceFace_four priceFace_hessian price_edge_directions
       priceFace_budget priceCorrection_regular priceCorrection_left priceCorrection_flat
       priceCorrection_budget priceCorrection_ratio price_decay price_matchedShift
       meshSmallness_lower price_month price_face_count price_wilson_faces
       price_core_product priceCorrection_product price_wilson_collar price_wilson_indicator
       priceCorrection_oriented priceKey_sum priceCorrection_sum priceEntry_null
       priceSheet_regular priceSheet_forced priceSheet_no_cost priceEntry_oriented
       priceSheet_moves priceSheet_valid priceSheet_additive priceSheet_unmasked
       priceSheet_gas_off priceSheet_sum priceSheet_budget priceSheet_split price_action
       price_no_flags price_channels price_profile price_profile_product price_outside
       price_uniform priceAttach_gauge priceAttach_continuous priceAttach_measurable
       priceAttach_oriented priceAttach_touched priceAttach_local priceAttach_final
       priceAttach_parts priceAttach_count priceAttach_bound pricePackets_forced
       pricePackets_moves price_packet_decay price_loan price_loan_month
       priceAttach_registry pricePackets_occurrence pricePackets_gas price_cash_shift
       pricePackets_money pricePackets_bound price_join price_eval price_sheet_eval
       price_hard_eval price_valid_mono price_hard_valid pricePackets_valid price_schedule
       priceChoices priceScalar_hollow priceScalar_crumb priceScalar_paint priceScalar_press
       price_inspected_subset price_inspected_region price_openG_agrees pricePackets_reads
       pricePackets_local pricePackets_local_live pricePackets_frozen price_flag_subset
       price_skin_inspected price_owed_local price_charge_local priceLive_local
       priceLive_gauge priceLive_meas priceLive_protect priceLive_bound priceStack
       priceBundle numbE_priceInk exponentL_priceInk priceInk_scalar priceInk_pane
       priceInk_theme priceInk_hessian priceInk_standard priceCorrection_polar priceHub_move
       priceInk_sym priceInk_paint priceInk_incX priceScalar_force priceRail_frozen
       priceRail_press priceFare_card priceFare_sum price_inventory_iff priceInk_cost
       price_inc_small price_due_echo price_charge_polar priceAttach_polar
       price_sweep_inverse priceEligible_move priceLive_sym priceRail_sym priceFuel_sym
       priceFuel_dark priceChart_card priceAnchor_open priceAnchor_value priceAnchor_sum
       priceAnchor_sum_filter priceScalar_algebra priceScalar_exp price_clamp_zero
       price_fuel_parts price_fueled price_board price_pocket_unmasked price_pocket_placed
       price_solvent_cubic price_solvent_quartic price_solvent_principal price_solvent
       priceTank priceLaunch_betaL priceLaunch_board price_denZ price_denZ_wilson
       priceInk_vacuum price_covered price_all_small price_support_flat price_support
       price_gram_le_one price_support_gram matchedShift_unique matchedShift_existsUnique
       matchedShift_flat matchedShift_eq_zero price_support_zero price_weight_no_flags
       price_roof_identity price_unsmoothed price_denZ_unsmoothed price_read_port
       price_fleet_ae price_fleet_congr price_recovery_ae priceMark_one price_mark_ae
       price_mark_integral price_vacuum_integral price_mark_expectation price_physical
       price_fixed priceRaw_bare priceMark_raw_eq priceMark_raw_envelope priceRaw_envelope
       pricePhase_press pricePhase_dark pricePhase_paid matchedShift_arc_lower
       matchedShift_small_lower matchedShift_lower matchedShift_pos matchedShift_obstruction
       matchedShift_haarGram_lower price_sea_vacuum_norm priceDown_top priceDown_step
       price_initial_reading priceDown_reading priceDown_expectation priceDown_vacuum_norm
       priceDown_probability price_joint_limit sharpLaw_sigmaMoment_sites
       sharpLaw_mass_ratio_sites
       thermal_intertwining thermal_fock_data thermal_amplitude thermal_kernel
       thermal_reading_eq thermal_plane_restrict thermal_plane_compression
       thermal_plane_line thermal_plane_supported thermal_plane_square thermal_plane_root
       thermal_plane_norm thermal_plane_nonneg thermal_plane_pos physicalQ_diagonal
       physicalJ_commutes thermal_seat thermal_vacuum_pos heatReading_vacuum_pos
       heatMoment_vacuum_pos lowCount_spectrum lowCount_weight lowCount_continuous
       lowCount_integrable lowCount_integral_bound mass_slope_lowCount lowCount_on_event
       mass_slope_count_power lowCount_of_gram overlap_gram_of_return free_return hop_dist
       overlap_gram_near overlap_gram_fine lowCount_of_return pairedSource_axial
       pairGenerating_axial axialMass_pairGenerating sigma_mass_complex axialMass_eq_complex
       axialMass_eq pairGenerating_angular_mass axial_frequency axial_fourier
       axialMass_projector axialMass_integrable angularReading_zero zeroSector_projector
       zeroSector_lower zeroSector_probability twisted_gram twisted_gram_shift
       twistedPhase_pairs twistedPhase_split twistedPhase_star twistedPhase_mul
       twistedPhase_one_sub twistedPhase_gram twistedPhase_charge_skew twisted_shift_skew
       twisted_mass_gram twisted_shift_gram twist_schur twistElimEntry_pairs
       twistElimR_pairs twistElimR_sub twistElimT_ratio twistElimL_charge twistElimL_det
       twistElimQ_det twistElimR_inverse twistElim_congr twistElim_source twisted_grade
       twisted_minor_four twisted_minor_bound pairGenerating_shift pairGenerating_physical
       polarMass_norm polarMass_ne_one axialMass_physical twist_perturbation
       twisted_heat_bound angular_error_small angular_heat_error angular_heat_lower
       angular_heat_probability chargeSector_zero shifted_projector chargeSector_projector
       chargeSector_integrable chargeSector_le chargeSector_error charge_mass_scale
       sector_scale_sum sector_scale sector_scale_half neutral_mass_tail
       zeroSector_quadratic hidden_size_left hidden_size_right hiddenWeight_le
       hidden_price_left hidden_price_right hiddenLink_injective hiddenLink_card
       hiddenLink_shift_ne hiddenLink_disjoint hiddenLink_not_fine hiddenLink_not_step
       hidden_fermionLinks hidden_plaquette hidden_latticeField hidden_column
       hidden_column_berezin mem_hiddenFaces hiddenFaces_mem mem_hiddenFaces_iff_edges
       hiddenFaces_no_step hiddenFaces_not_both hiddenFaces_unique hiddenFaces_disjoint
       hiddenFaces_card_eq hiddenFaces_card hiddenFaces_plaquette_congr hidden_radius
       hidden_cutoff hiddenMove_preserving hiddenMove_else hiddenEvent_closed
       hiddenFaces_order hiddenEvent_collar hiddenEvent_other hiddenMove_bounds
       hiddenEvent_exit hiddenMove_wilson hidden_scale hidden_scale_eventually
       hidden_scale_geometric hidden_packing hiddenVacuum_nonneg hiddenVacuum_eq
       hiddenVacuum_congr hiddenVacuum_continuousOn hiddenVacuum_bounded
       hiddenVacuum_integrable hiddenVacuum_mul_integrable hiddenVacuum_weight_integrable
       hiddenVacuum_berezin hiddenVacuum_reading_of_regular hiddenVacuum_reading
       hiddenVacuum_setIntegral hiddenVacuum_partition hiddenVacuum_partition_pos
       hiddenInsertion_congr hiddenInsertion_integrable hiddenInsertion_reading
       hiddenInsertion_latticeIntegral hiddenInsertion_column
       hiddenInsertion_column_integrable hidden_law hiddenCollarRatio_smooth
       hiddenCollarRatio_hard hiddenCollarRatio_geometric hiddenCollarRatio_zero
       hiddenCollarRatio_separation hiddenColumn_law""",
    "Paper.ConnectedCutoff": """remove_one telescope bound retuned finite vacuum_ne
       collar_closed collar_nhds restrict_weight restrict_mark compare plateau_exists
       no_flat_positive hard_finite compare_retuned column_tame compare_words
       centered_test_iff smooth_of_hard retuned_limit
       smooth_finite_law gram_finite_law
       relative_surplus bare_sandwich hardWilson_weight density_sandwich
       collar_regular vacuum_sandwich
       scale_radius_bound scale_sixth_bound scale_radius_tendsto scale_delta_tendsto
       scale_sixth_summable scale_error_summable scale_shift_bound scale_shift_tendsto
       portLink_mat port_price port_chord port_face
       port_face_chord faceMask_iff portLink_preserves portLinks_preserve
       portLinks_restricted tilt_cutoff restrict_action_reading action_finite
       compare_action compare_action_words curvature_sq su2_fourth
       su2_surplus flowAction_smooth surplus_bound bare_conjugate
       bare_sum bare_weight haarGram_translate haarGram_inv
       haarGram_class haarGram_continuous haarGram_nonneg haarGram_one
       haarGram_small haarGram_identity haarGram_positive_type haarGram_smooth_matrix
       haarGram_wilson haarGram_eq_of_trace haarGram_trace_profile haarGram_trace_endpoint
       physicalBump_cutoff unitBump_gram unitBump_cutoff haarGram_exists
       gram_regular gram_lattice
       gramTurn_trace gramTurn_smooth gram_radial gram_jet_bound gram_jet_piece
       gram_borel gram_glue gram_square gram_trace_extension haarGram_cutoff haarGram_admissible
       orientedPair_skew orientedPair_form gaussian_add gaussian_pair_difference
       gaussian_pair_reversed gaussian_mixed_difference gaussian_span_iff
       gaussian_even_reading gaussian_even_word gaussian_reading_ext marked_berezin_parity
       marked_berezin_ext marked_lattice_word post_couple_eq openC_eq lick_zero tread_zero
       cost_zero song_zero hum_zero candle_zero changeM_eq_sized shift_pairing
       projector_pairing norm_filled_of_pairing occP_filled_norm changeM_eq_filled
       cut_pairing changeM_vacuum""",
    "Paper.Reflection.GrassParity": """one zero scale mul sum berezin_zero cross_zero""",
    "Paper.Reflection": """chiral_wilson_bound strength_expectation_bound strength_expectation_same strength_wilson
       chiral_two_reading chiral_two_upper mixedField_expectation fermionic_rows_bound
       strength_rows_bound strength_rows_chiral strength_column_bound strength_ordered_bound
       strip_mass_normalization strip_diagonal_sign original_mass_pos strip_mark_base_bound
       strip_mark_heat_bound strip_mass_sign strip_mass_original spliceLaw_finite
       spliceLaw_regular spliceLaw_integral splice_thermal_nonneg splice_thermal_identity
       splice_heat_nonneg frozenPair_measurable frozenHalf_splice frozenPair_strip
       frozenHalf_strip strip_ratio_bound strip_half_sum strip_half_sign strip_fold_estimate
       stripDiagonal_measurable stripPrediction_bound stripPrediction_sign
       strip_mixed_estimate strip_mass_wilson strip_word_comparison
       stripMassResponse_integral stripMassResponse_bound strip_mass_criterion
       frozenPair_continuous frozenHalf_mass_pos frozenPair_half stripDiagonal_additive
       stripMixed_additive strip_family_sign strip_schwinger_sign strip_heat_signs
       gradedFieldProducts_fixed_parity gradedFieldProducts_strip gradedFieldProducts_bound
       gradedFieldProducts_cost gradedFieldProducts_heatMoment gradedFieldProducts_heat_sign
       stripMassResponse_one_sided_power gradedFieldProducts_strip_power_uniform
       fieldStrip_heat_rate gradedFieldProducts_strip_rate gradedFieldProducts_strip_uniform
       stripOffset_nonneg stripOffset_best stripMassResponse_continuous
       stripMassResponse_one_sided
       shiftLinks_integral shiftLinks_plaquette shiftLinks_weight shiftLinks_coarse hopSign_sq
       hopSign_real hopSign_square shiftMatrix_star shiftMatrix_apply shiftUnit_apply
       shiftUnit_spin shiftUnit_hopping shiftUnit_hermitian shiftUnit_overlap
       shiftMatrix_det shiftMatrix_kernel shiftMatrix_gluino shiftMatrix_field
       latticeIntegral_shift expectation_shift centered_succ opposite_val position_shift
       position_cut latticeCorrelation_step latticeCorrelation_steps orderedMotion_window
       orderedMotion_translate orderedMotion_limit latticeCorrelation_axis_nonneg
       latticeCorrelation_axis latticeCorrelation_translation latticeLimit_translation
       schwinger_translation
       sign_heat_bound heat_weight_bound marked_lipschitz
       heat_kernel_bound heat_marked_bound fine_kernel_bound fine_marked_bound
       fine_weight_bound fine_word_bound column_continuous fine_field_bound
       trace_locality local_trace_error absolute_entry_stability local_log_weight_error
       logarithmic_heat_bound logarithmic_heat_limit normalized_weight heat_ratio_comparison heat_ratio_limit
       squared_log_decay all_orders_heat_bound all_orders_heat_limit polynomial_tilt_bound polynomial_tilt_limit
       trace_ratio_continuous trace_ratio_measurable marked_comparison marked_limit
       flat_holonomy_weight_lt
       traceSite_local traceSum_univ mem_traceInterior mem_traceStrip traceInterior_ball
       traceStrip_ball traceInterior_local traceStrip_local trace_split traceStrip_card
       traceInterior_fine traceStrip_factor traceStrip_abs cone_exp cone_exp_shift
       cone_exp_limit gramGenerator_apply gram_exp_nonneg pairGenerator_apply
       sampleBlock_apply sampleBlock_left sampleBlock_right sampleBlock_generator
       sampleBlock_exp paired_sample paired_integral gram_integral_nonneg
       localTraceMatrix_square localTraceMatrix_neg localTraceMatrix_signed_perm_pos
       localTraceMatrix_signed_perm traceSite_signed_perm traceSite_signed_perm_pos
       coarseMirror_twice fineMirror_twice coarseMirror_step_time coarseMirror_step_space
       fineMirror_step_time fineMirror_step_space mirrorLinks_twice mirrorFineLinks_twice
       coarseMirror_val fineSite_coarseMirror fermionLinks_mirror mem_traceInterior_mirror
       mem_traceStrip_mirror traceInterior_mirror_sum traceInterior_mirror traceStrip_mirror
       timeSign_sq timeSign_star timeSpin_matrix timeComponent_apply signedPull_apply
       signedPull_star timePull_apply timePull_star timePull_gamma timePull_gammaFive
       timePull_hopping timePull_wilson timePull_hermitianWilson time_wilson cutPull_apply
       cutPull_star cutPull_spin cutPull_hopping cutPull_hermitianWilson cut_wilson
       mirror_hopping traceSite_cut traceSite_reflect traceInterior_swap
       traceStrip_invariant traceStrip_reflected_factor traceSum_continuous
       stripWeight_continuous halfWeight_continuous stripLaw_regular stripLaw_ae
       stripLaw_vacuum_pos stripLaw_integral heat_strip_formula faceWeight_nonneg
       wilsonWeight_eq plaquette_mirror_space plaquette_mirror_time faceWeight_mirror
       wilsonWeight_mirror mem_positiveEdges mem_negativeEdges mem_boundaryEdges
       edge_partition edgeMirror_twice mirrorFineLinks_edge fineMirror_step_val
       fineMirror_val mem_positiveEdges_mirror edgeMirror_boundary mirrorFineLinks_boundary
       mem_positiveFaces mem_negativeFaces mem_boundaryFaces faceEdge_mirror
       faceMirror_twice mem_positiveFaces_mirror face_partition face_prod_split
       mem_upper_edges positive_plaquette_congr boundary_plaquette_congr linkPatch_haar
       mirrorFineLinks_haar splice_haar splice_boundary splice_positive splice_negative
       splice_mirror mirrorFineLinks_continuous splice_continuous splice_integral
       planeWeight_nonneg sideWeight_nonneg planeWeight_splice sideWeight_splice
       wilsonWeight_splice halfWeight_splice reflectedWeight_splice
       reflectedWeight_continuous pairedReading_scale reflected_integrable
       reflected_positive seamOrientation_star seamOrientation_sq reflectionSign_star
       reflectionSign_sq reflectionMatrix_star reflectionMatrix_apply reflectionUnit_apply
       reflectionUnit_wilson reflectionUnit_diagonal reflectionUnit_reference
       reflectionUnit_pair mem_timeSide mem_timeSide_mirror timeSide_mirror_iff
       cutM_time_commute timeSide_commute wilson_trace_spin_compression
       wilson_trace_time_cut wilson_trace_timeSide seed_sector seed_split seed_cloud
       seed_pair_cloud cloud_transfer_apply cloud_transfer_nonneg
       cloud_transfer_tiles_nonneg reflectionUnit_side physical_seed_split
       physical_seed_cloud half_fermionLinks half_hopping half_wilson physical_wilson_self
       physical_generator edging_mirror_time seam_lower seam_upper coarseMirror_lower
       coarseMirror_upper fermionLinks_lower fermionLinks_upper cross_lower_entry
       cross_upper_entry planeBlock_continuous planeBlock_support planeBlock_pair
       planeBlock_match timeSide_commute_hopping cross_commuting_zero cross_hopping_space
       cross_wilson lowerSpin_project lowerSpin_sign lowerSpin_on lowerBlock_continuous
       lowerBlock_support upperSpin_project upperSpin_sign upperSpin_on
       upperBlock_continuous upperBlock_support cross_dg_pair crossChannel_faced
       crossChannel_apply crossChannel_decomp crossChannel_two crossChannel_exp
       halfLayer_sector seedLayer_sector sideWeight_continuous thermal_seat_continuous
       cloud_seat weighted_cloud_nonneg thermal_paired_nonneg theta_creators theta_erasers
       theta_raw physical_theta_raw physical_theta_vector timeComponent_twice
       reflectionMatrix_single physicalJ_time_single physical_theta_gluino
       physical_theta_word physical_theta_combination raw_single_sector raw_gluino_sector
       raw_word_sector raw_combination_sector reflectedGluino_apply raw_combination_hut
       raw_combination_tile wordPair_continuous wordBox_hut wordCoefficient_local
       wordCoefficient_local_iff wordPair_splice thermal_word_pair_nonneg
       lowerBlock_identity upperBlock_identity physical_crossing physical_crossing_faced
       physical_thermal_nonneg physical_transfer_nonneg physical_heat_nonneg
       reflectionSign_norm reflected_word_phase reflected_word_bound wordPair_bound
       wordPair_tame wordPair_cost wordPair_rate stripCorrection_eq
       centered_reflection_bound centered_reflection_uniform centered_amplitude_zero
       stripCorrection_sub_const tiltedIntegral_zero continuous_mul_integrable
       tilted_integrable tiltedIntegral_deriv tiltedIntegral_continuous
       tiltedIntegral_sum_deriv tiltCentered_constant tiltConnected_continuous
       tiltConnected_deriv tiltConnected_integral tiltConnected_bound stripSite_continuous
       stripEnergy_continuous stripSite_local stripPath_zero stripPath_one stripPath_ae
       stripPath_integral stripPath_positive stripPath_vacuum stripResponse_centered
       stripResponse_integral stripResponse_bound stripResponse_power stripResponse_limit
       traceDiagonal_zero sum_traceIncrement traceSite_increments traceIncrement_local
       localTraceMatrix_increment localTraceMatrix_increment_bound traceIncrement_abs
       traceIncrement_geometric traceIncrement_geometric_bound traceIncrement_strips_bound
       opposite_seam opposite_gluino physical_theta_bilinear physical_theta_gluino_opposite
       fieldStrength_star fieldStrength_mirror_space fieldStrength_mirror_time
       physical_theta_field reflectedField_strength_space fieldStrength_positive
       latticeField_splice fieldParity_iff raw_latticeField_sector
       raw_latticeField_continuous fieldPair_raw fieldPair_continuous fieldBox_hut
       fieldPair_splice thermal_field_pair_nonneg heat_field_pair_nonneg fieldStrength_flip
       fieldPair_bilinear fieldPair_strength_space heat_target_bilinear_nonneg
       mixedField_one theta_mixedField mixedField_splice mixedField_continuous
       mixedField_sector fieldProduct_ofFn theta_fieldProduct fieldProduct_continuous
       fieldProduct_sector fieldProduct_splice theta_fieldSum fieldSum_continuous
       fieldProductsPair_raw fieldProductsPair_continuous fieldSum_sector
       fieldProductsBox_hut fieldSum_splice fieldProductsPair_splice
       thermal_field_products_nonneg transfer_field_products_nonneg
       heat_field_products_nonneg latticeField_tame reflectedField_tame mixedField_tame
       reflectedMixedField_tame fieldProduct_tame reflectedFieldProduct_tame
       fieldProductsPair_tame sign_comparison sign_heat_error sign_centered sign_criterion
       reflectedField_word_bound reflectedMixedField_word_bound fieldProduct_word_bound
       reflectedFieldProduct_word_bound fieldProduct_bound reflectedFieldProduct_bound
       fieldProducts_cross_bound fieldProductsPair_bound fieldSum_cost fieldProducts_cost
       fieldProducts_sign fieldProducts_sign_uniform
        latticeField_parity reflectedField_parity mixedField_parity
       reflectedMixedField_parity fieldProduct_parity reflectedFieldProduct_parity
       expectation_cross_zero fieldProduct_cross_zero fieldSum_parity
       reflectedFieldSum_parity fieldSum_cross_zero parityBlock_mem
       gradedFieldProductsPair_tame gradedFieldProductsPair_split
       gradedFieldProductsPair_berezin gradedFieldProductsPair_expectation
       gradedFieldProducts_sign_uniform latticeCoefficient_bound latticeCoefficient_sup
       fieldSum_const_expectation latticeCorrelation_fieldSum
       latticeCorrelation_fieldSum_restrict fieldProducts_adjoint fieldProductsPair_adjoint
       adjointProduct_tame expectation_finite_sum expectation_scalar
       expectation_fieldProductsPair adjointLabel_twice adjointFactor_wick
       conjugation_support adjointFactor_sum adjoint_letter adjointMixedField_oriented
       adjointMixedField_intertwine adjointMixedField_difference orientedField_spatial
       adjointMixedField_spatial position_coarseMirror adjointMixedField_one
       positiveWindow_interior mirrorPosition_test pairedTest_sites paired_column
       latticeCorrelation_paired adjointProduct_tensor latticeCorrelation_adjoint
       latticeCorrelation_spatial adjointProduct_parity expectation_graded_adjoint
       familySupport_positive expectation_pairedFamily expectation_pairedFamily_spatial
       expectation_difference tensorPartner_tame expectation_pairedFamily_difference
       expectation_pairedFamily_bare mirrorPosition_twice mirrorPosition_smooth
       pairedTest_smooth joinedPositions_continuous pairedTest_support pairedTest_tsupport
       pairedTest_compact orderedPairTest_apply orderedPairTest_timeOrdered
       pairedTest_pointwise positiveWindow_eventually orderedPairTest_tendsto strip_index
       strip_mass_odd familyWeight_sum family_sign shiftDifference_smooth
       shiftDifference_derivative shiftDifference_bound shiftDifference_bound_zero
       shiftDifference_summable shiftEvaluation_single shiftEvaluation_smooth
       shiftEvaluation_tsupport latticeShiftFunctional_apply latticeShiftFunctional_single
       shiftEvaluation_timeOrdered latticeShift_uniform latticeShift_difference_tendsto
       orderedPairTest_translate joinedPositions_joint_continuous orderedPairTest_window
       orderedPairTest_uniform orderedPairTest_difference_tendsto
       orderedPairTest_lattice_limit orderedPairTest_schwinger movingTensor_schwinger
       pairedFamily_corrected_limit pairedFamily_spatial_limit complex_nonneg_of_approx
       schwingerFamily_nonneg schwingerFamily_spatial_nonneg lattice_box_card
       lattice_box_volume lattice_sum_box lattice_sum_bounded compact_test_box
       lattice_sum_compact latticeCoefficient_compact latticeCoefficient_timeOrdered
       familyWeight_compact familyWeight_timeOrdered family_axial_sign schwinger_axial_sign
       weightLaw_regular weightLaw_integral weightLaw_vacuum strip_weightLaw_vacuum
       weightLaw_lattice weightLaw_expectation thermal_integral transferMoment_vacuum
       transferMoment_quotient strip_slope_of_event strip_slope_of_return twisted_form
       twisted_gaussian_split twistedHalf_sector theta_twistedHalf twisted_gaussian_pair
       twisted_thermal_nonneg twisted_heat_nonneg wilson_zero_sector strip_zero_sector
       strip_zero_sector_power strip_zero_sector_ratio sector_error_small
       strip_sector_dominance strip_sector_scale strip_neutral_ratio strip_neutral_power
       flat_gram_gap flat_gram_direction flat_vacuum_negative flat_edge_interval
       flat_edge_minimum flat_edge_attained flat_box_pairs flat_radicand_lower
       flat_radicand_plus flat_radicand_minus flat_radicand flat_phase_diag flat_phase_norm
       flat_phase_nonneg flat_quadratic_error flat_phase_perturb flat_alias_bound
       flat_alias_error flat_alias_limit flat_circle_bound strip_neutral_slope
       broad_side_grows broad_window broad_weight broad_shift_bound broad_shift_limit
       broadRegion_compact broadRegion_support broadPair_translate broadPair_difference
       broadRegion_separated broadRegion_time broad_neutral_sign broad_neutral_limit
       broad_tensor_limit broad_fixed_nonneg broad_spatial_nonneg broad_separated_nonneg""",
    "Paper.OrderedCumulants": """norm_sign connected_eq expand expansion_bound tendsto_iff
       scalar_sum retained_limit all_moments subword_univ subword_expand subword_bound
       lattice_expand lattice_expansion_bound lattice_limit""",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify_flow_sources(project):
    """Guard the two names whose short right hand sides FlowAction expands."""
    for path, digest in {
        "YM/CF/Vale/Bob.lean": "97b728d82f3bfd1d0bf33227eeae451536c2fe0c5a356fbd2a730f8927ee5b1d",
        "Paper/Flow.lean": "4e295f9758b71dce2fdc487d5cd5164354cc53dec0bad136c77ffbe22d2d6d6c",
    }.items():
        if hashlib.sha256((project / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the bare gauge definitions again in {path}")


def source(module, project, normal):
    path = Path(module.replace(".", "/") + ".lean")
    local = HERE / path
    if local.is_file():
        return local.read_text()
    if not module.startswith("Paper."):
        return None
    text = (project / path).read_text()
    if normal:
        return text
    imports = "".join("import " + name + "\n" for name in
                      (HERE / "mathlib.txt").read_text().splitlines())
    text = text.replace("import Mathlib\n", imports)
    extra = EXTRA.get(module.removeprefix("Paper."))
    return f"import Mathlib.{extra}\n\n" + text if extra else text


GRAM_MODULES = (
    "GramCutoff", "GramWeight", "GramTurn", "GramRadial", "GramJetPiece",
    "GramBorel", "GramGlue", "GramSquare", "GramTrace", "GramAdmissible",
)


WINDOW_MODULES = (
    "ApproxLimit", "FieldShift", "WindowJets", "WindowSelection", "WindowLattice",
    "WindowPeriods", "WindowDiagonal", "Translation", "ShiftReadings",
    "OrderedMotion", "TranslationLimit", "WindowTranslation",
)


def check(project, temp, normal, gram_only=False, windows=False, finite=False):
    verify_flow_sources(project)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(temp), *paths]))
    cli = ["lean", "--trust=0", "-DautoImplicit=false"]
    visited = set()

    def build(module):
        if module in visited:
            return
        src = source(module, project, normal)
        if src is None:
            return
        for parent in re.findall(r"^import ([\w.]+)", src, re.M):
            build(parent)
        path = Path(module.replace(".", "/") + ".lean")
        (temp / path).parent.mkdir(exist_ok=True, parents=True)
        (temp / path).write_text(src)
        print("Checking", module, flush=True)
        subprocess.run([*cli, "-o", path.with_suffix(".olean"), path],
                       cwd=temp, env=env, check=True)
        visited.add(module)

    roots = ["GramAdmissible"] if gram_only or windows else ROOTS
    if windows:
        roots.append("WindowTranslation")
    if finite:
        roots = FINITE_ROOTS
    for root in roots:
        build(root)
    names = [ns + "." + n for ns, members in AUDIT.items() for n in members.split()]
    public = []
    if finite:
        paths_to_check = sorted(HERE / (m.replace(".", "/") + ".lean") for m in visited
                                if (HERE / (m.replace(".", "/") + ".lean")).is_file())
    elif gram_only or windows:
        modules = GRAM_MODULES + (WINDOW_MODULES if windows else ())
        paths_to_check = [HERE / (m + ".lean") for m in modules]
        if set(modules) != {m for m in visited if (HERE / (m.replace(".", "/") + ".lean")).is_file()}:
            raise SystemExit("Dependency list changed")
        selected = AUDIT["Paper.ConnectedCutoff"].split()
        names = ["Paper.ConnectedCutoff." + n for n in
                 selected[selected.index("haarGram_translate"):selected.index("haarGram_admissible") + 1]]
        if windows:
            for ns, first, last in (
                ("Paper.Occupied", "windowReading_regular", "lattice_translation_subsequence"),
                ("Paper.Reflection", "shiftLinks_integral", "schwinger_translation"),
                ("Paper.Occupied", "approx_cauchySeq", "approx_limit_error"),
                ("Paper.Reflection", "shiftDifference_smooth", "shiftEvaluation_tsupport"),
            ):
                selected = AUDIT[ns].split()
                names.extend(ns + "." + n for n in selected[selected.index(first):selected.index(last) + 1])
    else:
        paths_to_check = HERE.rglob("*.lean")
    for path in paths_to_check:
        module = ".".join(path.relative_to(HERE).with_suffix("").parts)
        if module not in visited:
            raise SystemExit(f"Module not replayed: {module}")
        public.extend(re.findall(r"^(?:@\[simp\] )?(?:theorem|lemma) (\w+)", path.read_text(), re.M))
    if finite:
        wanted = set(public)
        names = [n for n in names if n.rsplit(".", 1)[1] in wanted]
    if sorted(public) != sorted(n.rsplit(".", 1)[1] for n in names):
        raise SystemExit("Public theorem list differs from the axiom audit")
    lines = [f"import {m}" for m in roots] + [f"#print axioms {n}" for n in names]
    (temp / "Audit.lean").write_text("\n".join(lines) + "\n")
    out = subprocess.run([*cli, "Audit.lean"], cwd=temp, env=env,
                         text=True, stdout=subprocess.PIPE)
    print(out.stdout)
    out.check_returncode()
    text = " ".join(out.stdout.split())
    got = {n: set(re.split(r",\s*", a)) for n, a in
           re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)}
    got.update({n: set() for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
    if set(got) != set(names) or any(ax - AXIOMS for ax in got.values()):
        raise SystemExit("Incomplete coverage or unexpected axiom")
    print(f"Checked {len(names)} comparison results in {len(visited)} modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="assembled Lean project under formal/setup.sh")
    parser.add_argument("--normal-imports", action="store_true",
                        help="keep the umbrella Mathlib imports of all parent modules")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--gram-only", action="store_true",
                        help="check the trace extension, Wilson factor and finite functional")
    group.add_argument("--windows", action="store_true",
                       help="include joint compactness and continuous translations with the Gram audit")
    group.add_argument("--finite", action="store_true",
                       help="replay finite comparisons, tempered extensions and energy selection")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.project.resolve(strict=True), Path(tmp), args.normal_imports, args.gram_only, args.windows, args.finite)
