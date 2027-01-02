#!/usr/bin/env python3
"""Rebuild the roots in claims.json, tests and supplementary calculations.

Run python3 -I -B paper/check_closure.py DIRECTORY after formal/setup.sh.
No receipt is written. The last root is a definition of the target, not a proof.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "formal")]
from check_november import FORMAL, REQUIRED, git, prepare, require
import port
from receipt import select_steps

# Fixed independently of the receipt so that a missing step cannot
# silently reduce coverage. --all-steps adds the unverified flow ports.
CHECKED = ("01", "02", "03", "04", "06", "07", "11", "24")
import score

# Names are fixed here independently of the build. An accidentally removed
# calculation must fail the check even if it no longer has any callers.
SUPPLEMENT = {
    "Mass": "mass_bounds gluino_positive_mass",
    "OverlapBound": "wilson_gap Overlap.decay Overlap.change_outside",
    "Support": "Wilson.support_plaquettes Wilson.support_overlap Wilson.support_change",
    "Berezin": ("Berezin.ordered_minor Berezin.minor_ne_iff Berezin.wrong_degree "
                "Berezin.repeated_insertion Berezin.gaussian_pfaffian Berezin.complete "
                "Berezin.saturated Berezin.zero_mode"),
    "Physical": ("Berezin.gaussian_add Berezin.pair latticeIntegral_pair latticeIntegral_one_ne "
                 "expectation_pair pull_mul pull_ordered block_target block_average"),
    "Contact": "Berezin.contact replaced_mul replaced_word site_contact",
    "Observables": "fields_smooth fields_integrable expectation_one normalized_identity",
    "FixedIndex": "Axial.insertion_index Axial.coefficient_index Axial.zero_body",
    "Smeared": "smeared_smooth smeared_read smeared_expectation Readings.smeared_error",
    "Centered": "expectation_sub centered_weight Readings.centered_fields",
    "Spectators": "Axial.single_aux Axial.double_aux Axial.insert_single Axial.insert_pair",
    "Separated": "Axial.insert_field Axial.insert_row",
    "Disjoint": "Axial.disjoint_average Axial.fiber_disjoint",
    "AxialFields": "Axial.nonzero_choice Axial.word_index",
    "Ordered": ("Axial.ordered_injective Axial.smeared_index Axial.smeared_zero "
                "Axial.weighted_zero Axial.both_cutoffs"),
    "FermionParity": "Axial.odd_word Axial.odd_smeared Axial.odd_correlation",
    "RotateRows": "Axial.rotate_word Axial.rotate_smeared Axial.index_bound",
    "BilinearOrders": "Axial.odd_forbidden Axial.odd_bilinears",
    "SelectedOrders": "Axial.selected_orders",
    "IndexFourier": "Axial.index_projection",
    "IndexIntegral": "Axial.restricted_integral Axial.finite_indices",
    "PositiveCutoff": "Wilson.collar_positive Wilson.tiny_cutoff Wilson.support_below Wilson.index_cutoff",
    "Majorana": "Majorana.square Majorana.real Majorana.positive Majorana.half Majorana.penalty",
    "Fluctuation": "Majorana.fluctuation Majorana.normalize Majorana.local_log",
    "Gaussian": "Gaussian.integral Gaussian.evaluate",
    "GaugeIntegral": "Gaussian.gauge",
    "Spacing": "distance_fine AgreeNear.fermion",
    "TwoSpacings": "Wilson.quadratic",
    "Split": "Split.relative Split.shear",
    "Eliminate": "Split.observable Split.factor",
    "Effective": "Split.equations Split.modes Split.symmetries Split.chiral",
    "SchurIndex": "Split.axial_trace Split.index Split.dual_trace Split.inverse_dual Split.axial_dual",
    "CellContact": "Split.rows",
    "BlockIndex": "Split.identities Split.integrate",
    "CornerRotation": "Split.rotation",
    "Center": "Center.coordinates Center.sum Center.real Center.row Center.orthonormal",
    "Walk": "Center.lift Center.paths Center.walk Center.total Center.centers",
    "PolarEnergy": "Center.increment Center.absolute_lower Center.polar_energy",
    "Simplex": "Simplex.local_choice Simplex.price Simplex.choose_all",
    "Straight": "Center.translated_cells Center.straight Center.correction Center.spectrum",
    "OddRow": "Center.odd_row",
    "CenterGap": "Center.poincare Center.joint_gap Center.penalty_gap",
    "Compression": "Compression.projection Compression.lift Compression.modes",
    "Constraint": "Compression.observable",
    "ProjectedIndex": "Compression.symmetries Compression.chiral Compression.index",
    "Discard": "Center.unit_of_gap Center.discard_gap Center.normalized Center.integrate",
    "CenteredIndex": "Center.identities Center.rotation",
    "Penalized": "Center.penalty_identities Center.penalty_integral",
    "NearProduct": "Localized.add Localized.slower Localized.weight Localized.mul",
    "Stencil": "Center.radius Center.average_links Center.projection_entry Center.stencil",
    "CenterLocal": "Center.overlap_bounds Center.projection_bounds Center.fits Center.controlled",
    "CenterLogs": "Center.real_log Center.local_factors",
    "NullShear": "Split.bridge_det Split.bridge_form Split.add_null",
    "Cancel": "Split.contacts Split.cancel Center.cancel_contacts",
    "Orientation": "Berezin.orientation_norm Berezin.full_word Berezin.product_norm",
    "Hyperbolic": "Berezin.coefficient_norm Berezin.hyperbolic_norm",
    "DoubleIntegral": "Berezin.square_norm Berezin.minor_square",
    "MinorBound": "Berezin.determinant_le_one Berezin.coordinate_norm Berezin.insertion_bound Berezin.massive_bound",
    "Marked": "Wilson.trace_loss Wilson.collar_max Wilson.nonnegative Wilson.marked",
    "LargeField": "Wilson.word Wilson.polynomial",
    "Retained": "Retained.section_links Retained.translated Retained.law Retained.projection Retained.disintegrate",
    "Marginal": "Retained.continuous Retained.nonnegative Retained.positive_iff Retained.regular Retained.free Retained.gauge_insert Retained.invariant Retained.total",
    "FineSource": "Retained.evaluate Retained.zero Retained.pulled Retained.integral Retained.vacuum",
    "FlatMode": "FlatMode.flat FlatMode.lift FlatMode.positive FlatMode.color FlatMode.translation",
    "FlatKernel": "FlatMode.of_fixed FlatMode.fixed_iff FlatMode.kernel FlatMode.vacuum",
    "Saturate": "Berezin.complement Berezin.detects",
    "SiteModes": "FlatMode.inverse FlatMode.annihilate FlatMode.eight FlatMode.projection",
    "NullScaling": "Berezin.Leading.generator Berezin.Leading.mul Berezin.stretch_det Berezin.stretch_form Berezin.top_null",
    "NullPair": "FlatMode.bilinear FlatMode.strength",
    "FlatTest": "FlatMode.mixed FlatMode.fewer FlatMode.coefficient FlatMode.four",
    "FlatTransport": "FlatMode.parallel",
    "Holonomy": "FlatMode.torus_flat FlatMode.telescope FlatMode.nonsingular",
    "FlatPath": "FlatMode.axis FlatMode.seam_det FlatMode.approach",
    "SourceContinuity": "Berezin.continuous Berezin.on_fibre",
    "Unbounded": "FlatMode.nearby FlatMode.unbounded",
    "FreeEdge": "FlatMode.disjoint FlatMode.unchanged FlatMode.changed FlatMode.radius FlatMode.allowed",
    "MarkIntegral": "Retained.scalar Retained.marked_nonneg Retained.marked_continuous Retained.marked_tame Retained.marked_positive Retained.mark_gauge Retained.mark_positive",
    "MarkedTest": "Retained.large_tame Retained.mark_le_large FlatMode.marked_failure",
    "Semidefinite": "Majorana.nonnegative Majorana.accretive",
    "PairFlip": "PairFlip.involution PairFlip.preserves PairFlip.sign",
    "PairSign": "PairFlip.ratio PairFlip.nonnegative",
    "PairSource": "PairFlip.single_form PairFlip.single PairFlip.term_insert PairFlip.positive_term",
    "MassSeries": "PairFlip.expansion PairFlip.generating PairFlip.total PairFlip.vacuum PairFlip.at_most_one",
    "ChiralBlock": "FlatMode.half",
    "ChiralSelection": "PairFlip.bilinear PairFlip.card_pick PairFlip.pick_injective PairFlip.select",
    "ChiralBound": "PairFlip.reading_eq PairFlip.weight PairFlip.massive PairFlip.bound",
    "PositiveReading": "PairFlip.expectation_pos PairFlip.witnessed",
    "FourPoint": "PairFlip.four_nonneg PairFlip.four_positive PairFlip.four_marked",
    "Propagator": "PairFlip.anti PairFlip.skew PairFlip.reality",
    "SelectedMinor": "PairFlip.coefficient_square PairFlip.selected",
    "Opposite": "PairFlip.selected_mask PairFlip.same PairFlip.off PairFlip.block_det",
    "TwoPoint": "PairFlip.off_det PairFlip.two_color PairFlip.separate PairFlip.two",
    "SampleModes": "FlatMode.adjoint_kernel FlatMode.zero_sample FlatMode.sample_det",
    "TwoWitness": "PairFlip.zero_row PairFlip.row_test PairFlip.two_ne",
    "TwoNearby": "PairFlip.section_self PairFlip.simultaneous",
    "TwoPositive": "PairFlip.two_positive PairFlip.two_marked",
    "Connected": "PairFlip.connected",
    "MassComparison": "PairFlip.tame_test PairFlip.integrated",
    "PairTrace": ("PairFlip.second_row PairFlip.spin_cost PairFlip.trace_rows PairFlip.pair_sum "
                  "PairFlip.massive_lower_scalar PairFlip.regular_trace PairFlip.massive_lower "
                  "PairFlip.undivided_lower"),
    "HoppingTrace": ("PairFlip.seven PairFlip.nonneg_trace PairFlip.skew_trace PairFlip.polar_trace "
                     "PairFlip.mixed_trace PairFlip.diagonal_trace PairFlip.no_return "
                     "PairFlip.skew_cost PairFlip.trace_deficit PairFlip.inverse_lower "
                     "PairFlip.propagator_lower"),
    "PairGauge": ("PairFlip.trace_continuous PairFlip.trace_integrable PairFlip.reading_integrable "
                  "PairFlip.integral_rows PairFlip.sharp_weight PairFlip.singular_measurable "
                  "PairFlip.split_pair PairFlip.pair_value"),
    "Susceptibility": ("PairFlip.integrated_lower PairFlip.smooth_lower PairFlip.sharp_lower "
                       "PairFlip.pair_lower PairFlip.uniform_lower PairFlip.susceptibility "
                       "PairFlip.sharp_susceptibility"),
    "PairIndex": "PairFlip.trace_eq PairFlip.mask_trace PairFlip.support PairFlip.selection_rule",
    "GramZero": "Occupied.zero_of_trace Occupied.onto Occupied.nonsingular",
    "GramDet": "Occupied.corner Occupied.inverse_corner Occupied.det_eq",
    "GramOverlap": "Occupied.plus_sq Occupied.plus_star Occupied.split Occupied.rank_balance Occupied.gram Occupied.free",
    "ColorBasis": ("Occupied.basis_det Occupied.basis_bilinear Occupied.color_pair "
                   "Occupied.color_action Occupied.coordinates Occupied.spin_pair "
                   "Occupied.wilson_kernel Occupied.occupied Occupied.same_distance Occupied.same_band "
                   "Occupied.fine_occupied Occupied.positive_modes"),
    "PfSign": ("Occupied.restrict_pf Occupied.compressed_pos Occupied.quant_pos "
               "Occupied.root_intertwines Occupied.compressed_pair Occupied.reference_component "
               "Occupied.unbalanced Occupied.signed_vacuum Occupied.pair_norm"),
    "OccupiedVacuum": ("Occupied.positive_pair Occupied.upper_color Occupied.transport_pair "
                       "Occupied.transport_det Occupied.transport_split Occupied.occupied_vacuum "
                       "Occupied.fine_vacuum"),
    "Seam": ("Occupied.seam_sign Occupied.seam_spin Occupied.seam_hop Occupied.seam_overlap "
             "Occupied.seam_det Occupied.seam_word Occupied.seam_mass"),
    "ConeVacuum": ("Occupied.bare_projection Occupied.cone_vacuum Occupied.smooth_cone "
                   "Occupied.gauge_vacuum Occupied.gauge_positive Occupied.gauge_expectation"),
    "SourceRecursion": ("Occupied.integral_unique Occupied.slope_skew Occupied.gaussian_top "
                        "Occupied.source_recursion Occupied.derivative_change Occupied.source_change"),
    "RawField": ("Occupied.anti_add Occupied.mixed_row Occupied.row_put Occupied.raw_put "
                 "Occupied.raw_anti Occupied.raw_sq Occupied.raw_gen Occupied.raw_deriv "
                 "Occupied.raw_swap Occupied.line_fixed Occupied.row_vec Occupied.ket_rows "
                 "Occupied.right_rows Occupied.left_rows Occupied.creation_part Occupied.fock_recursion "
                 "Occupied.adjoint_row Occupied.top_bra Occupied.pair_inner Occupied.independent_top "
                 "Occupied.top_right Occupied.ordered_pair"),
    "OccupiedWord": ("Occupied.pair_real Occupied.pair_square Occupied.inverse_pair "
                     "Occupied.source_matrix Occupied.spin_source Occupied.reference_source "
                     "Occupied.overlap_source Occupied.reference_filled Occupied.occupied_word"),
    "ConeWord": ("Occupied.raw_relabel Occupied.word_relabel Occupied.cone_word Occupied.fine_word "
                 "Occupied.weighted_word Occupied.word_integrable Occupied.lattice_word "
                 "Occupied.word_expectation"),
    "FramePhase": ("Occupied.frame_independent Occupied.exp_one Occupied.log_on_path Occupied.log_zero "
                   "Occupied.song_zero Occupied.chant_eq"),
    "HardWeight": ("Occupied.masked_integrable Occupied.masked_vacuum Occupied.masked_vacuum_integrable "
                   "Occupied.masked_positive Occupied.hard_data Occupied.hard_integral"),
    "HardSet": ("Occupied.chord_size Occupied.chord_face Occupied.hard_condition Occupied.hard_closed "
                "Occupied.hard_neighborhood Occupied.hard_guard"),
    "ChangeInitial": ("Occupied.hum_zero Occupied.candle_zero Occupied.change_sized "
                      "Occupied.change_initial Occupied.change_word Occupied.change_vacuum"),
    "GaugePrior": ("Occupied.continuous_toE Occupied.continuous_ofE Occupied.push_haar "
                   "Occupied.push_prior Occupied.integral_prior Occupied.integrable_prior"),
    "BareWord": ("Occupied.initial_eq Occupied.initial_word Occupied.initial_vacuum "
                 "Occupied.hard_regular Occupied.hard_continuous Occupied.initial_integrable "
                 "Occupied.initial_positive Occupied.initial_integral Occupied.initial_denominator "
                 "Occupied.initial_quotient"),
    "HardRoof": ("Occupied.hard_flags Occupied.unchanged Occupied.roof_guard Occupied.labels_integral "
                 "Occupied.roof_positive Occupied.roof_word"),
    "PlaquettePrice": ("Occupied.inverse_adjugate Occupied.trace_inverse Occupied.scalar_part "
                       "Occupied.curvature_matrix Occupied.trace_im Occupied.square_skew "
                       "Occupied.curvature_price Occupied.fourth_derivative Occupied.quartic_price "
                       "Occupied.surplus_price Occupied.surplus_chord Occupied.surplus_echo "
                       "Occupied.surplus_bounds Occupied.modified_price Occupied.price_bounds "
                       "Occupied.flowPrice_continuous Occupied.flowPrice_echo Occupied.sum_price "
                       "Occupied.average_price Occupied.sum_continuous Occupied.face_count "
                       "Occupied.action_bounds Occupied.difference_bounds Occupied.local_correction"),
    "Reweight": ("Occupied.positive_collar Occupied.positive_on_mask Occupied.uniform_support "
                 "Occupied.relative_eq Occupied.relative_tame Occupied.relative_integral "
                 "Occupied.relative_positive Occupied.relative_quotient Occupied.relative_error"),
    "GaugeTransfer": "Occupied.transfer_word",
    "TraceShift": ("Occupied.trace_remainder Occupied.log_collar Occupied.face_shift "
                   "Occupied.wilson_faces Occupied.wilson_log Occupied.common_weight"),
    "UnusedLinks": ("Occupied.unused_injective Occupied.unused_step Occupied.unused_parity "
                    "Occupied.unused_root Occupied.unused_neighbor Occupied.move_away "
                    "Occupied.move_other Occupied.move_links Occupied.move_root_face "
                    "Occupied.move_field Occupied.move_word Occupied.move_preserves "
                    "Occupied.move_embedding Occupied.arc_size Occupied.arc_choice Occupied.move_first "
                    "Occupied.move_forward Occupied.move_backward Occupied.move_untouched "
                    "Occupied.smallAt_unchanged Occupied.move_leaves Occupied.smallAt_closed "
                    "Occupied.hard_smallAt Occupied.move_radius"),
    "MoveWeight": ("Occupied.cutoff_ratio Occupied.moved_face Occupied.faceCost_nonneg "
                   "Occupied.six_faces Occupied.move_weight"),
    "SmallPatches": ("Occupied.smallFamily_closed Occupied.move_set Occupied.smallFamily_cost "
                     "Occupied.small_hard_cost Occupied.weighted_cost"),
    "SupportCost": ("Occupied.physical_cost Occupied.vacuum_real Occupied.vacuum_nonneg "
                    "Occupied.vacuum_mass Occupied.vacuum_event Occupied.vacuum_cost "
                    "Occupied.smooth_hard_probability"),
    "SupportLimit": ("Occupied.inverse_power Occupied.separation_bound Occupied.support_limit "
                     "Occupied.threshold_zero Occupied.on_mesh Occupied.reweighted_event "
                     "Occupied.separating_test"),
    "Readings": ("Readings.slot_count Readings.neighbor_eq Readings.edge_injective Readings.at_edge "
                 "Readings.at_root Readings.below_diagonal Readings.left_fill Readings.right_fill "
                 "Readings.read_fill Readings.fill_read Readings.fill_fill Readings.on_diagonal "
                 "Readings.above_diagonal Readings.same_links Readings.same_face Readings.same_field "
                 "Readings.same_coefficient Readings.left_continuous Readings.right_continuous "
                 "Readings.read_continuous Readings.fill_continuous Readings.sample_continuous "
                 "Readings.sample_fixed Readings.fill_sample Readings.law Readings.projection "
                 "Readings.disintegrate"),
    "ReadWeights": ("Readings.weighted_integral Readings.marginal_measurable Readings.marginal_nonneg "
                    "Readings.fill_integrable Readings.marginal_domination Readings.ratio_measurable "
                    "Readings.ratio_bounds Readings.compress Readings.mask_domination "
                    "Readings.projected_bounded Readings.projected_word Readings.projected_vacuum "
                    "Readings.all_fields"),
    "FibreTube": ("Readings.chord_difference Readings.chord_product Readings.chord_inverse "
                  "Readings.chord_plaquette Readings.restore_chord Readings.restore_mask "
                  "Readings.ball_positive Readings.ball_measurable Readings.fine_edges "
                  "Readings.ball_mass Readings.translate_fine Readings.fibre_lower "
                  "Readings.curvature_continuous Readings.curvature_max Readings.weight_product "
                  "Readings.weight_upper Readings.weight_lower Readings.entropy_price "
                  "Readings.continuous_cutoff Readings.rough_weight"),
    "Visible": ("Readings.shifted_continuous Readings.shifted_face Readings.shifted_weight "
                "Readings.shifted_curvature Readings.shifted_rotate Readings.rotate_root "
                "Readings.rotate_shift Readings.rotate_products Readings.rotate_insert "
                "Readings.rotate_preserves Readings.rotate_embedding Readings.visible_closed "
                "Readings.patch_closed Readings.visible_face Readings.patch_visible "
                "Readings.other_visible Readings.other_patch Readings.leaves_visible "
                "Readings.rotate_weight"),
    "VisibleCost": ("Readings.touches_unique Readings.outside_patch Readings.patch_energy "
                    "Readings.faceFactor_measurable Readings.faceFactor_bound "
                    "Readings.faceFactor_preserved Readings.faceFactor_integrable "
                    "Readings.faceFactor_integral Readings.product_integral Readings.visibleSet_closed "
                    "Readings.visibleSet_mem Readings.half_patches Readings.faceFactor_square "
                    "Readings.visible_cost Readings.visible_integral Readings.fibre_visible"),
    "Liftable": ("Readings.liftable_closed Readings.liftable_links Readings.liftable_visible "
                 "Readings.inserted_integrable Readings.vacuum_insert Readings.vacuum_lift "
                 "Readings.smooth_lift Readings.projected_support Readings.sharp_lift "
                 "Readings.smooth_lift_limit Readings.projected_separation"),
    "SecondMoment": ("Readings.scalar_expectation Readings.square_cost Readings.projected_square "
                     "Readings.second_moment_diverges"),
    "WilsonComparison": ("LowModes.squares LowModes.positive_part LowModes.positive_bounds "
                         "LowModes.polar_id LowModes.laplacian LowModes.overlap_normal "
                         "LowModes.wilson_comparison LowModes.lattice_comparison"),
    "HeatLayers": ("LowModes.layers LowModes.short_heat LowModes.row_bound LowModes.column_norm "
                   "LowModes.column_count LowModes.row_add LowModes.high_part LowModes.low_part "
                   "LowModes.count"),
    "SingularCount": ("LowModes.normalize LowModes.gram_factor LowModes.count_subspace "
                      "LowModes.form_diagonal LowModes.compress LowModes.embed "
                      "LowModes.small_singular_values"),
    "PeriodicHeat": ("LowModes.gaussian_sum LowModes.cosine_bound LowModes.cosine_char "
                     "LowModes.circle_heat LowModes.exp_max LowModes.heat_constant LowModes.scalar_heat "
                     "LowModes.wave_add LowModes.wave_neg LowModes.wave_unit LowModes.wave_zero "
                     "LowModes.wave_sum LowModes.walk_start LowModes.walk_return LowModes.wave_pair "
                     "LowModes.walk_step"),
    "HoppingHeat": ("LowModes.spectral_diag LowModes.exp_moments LowModes.exp_domination "
                    "LowModes.backward LowModes.one_step LowModes.return_bound LowModes.hopping_heat "
                    "LowModes.covariant_heat"),
    "LatticeCount": ("LowModes.potential_nonneg LowModes.potential_small LowModes.site_sum "
                     "LowModes.ell_const LowModes.lattice_count"),
    "BlockRows": ("LowModes.block_star LowModes.block_mul LowModes.block_jump LowModes.rows_jump "
                  "LowModes.rows_pos LowModes.rows_left LowModes.rows_right LowModes.RowBound.mono "
                  "LowModes.RowBound.add LowModes.RowBound.neg LowModes.RowBound.sub "
                  "LowModes.RowBound.half LowModes.Transport.adjoint LowModes.RowBound.left "
                  "LowModes.RowBound.right"),
    "WilsonRemainder": ("LowModes.Transport.unitary LowModes.RowBound.reverse "
                        "LowModes.RowBound.adjoint_left LowModes.RowBound.adjoint_right "
                        "LowModes.RowBound.lap LowModes.RowBound.diff LowModes.RowBound.pair "
                        "LowModes.RowBound.cross LowModes.row_remainder"),
    "LocalWilson": ("LowModes.order_form LowModes.block_form LowModes.potential_form "
                    "LowModes.two_blocks LowModes.block_majorant LowModes.local_wilson "
                    "LowModes.shift_transport LowModes.gamma_transport LowModes.shift_rows "
                    "LowModes.lattice_remainder"),
    "LowModes": ("LowModes.parity LowModes.tile_injective LowModes.tile_sum LowModes.tile_cost "
                 "LowModes.tile_total LowModes.from_squares LowModes.curvature_count "
                 "LowModes.smooth_count LowModes.sharp_count"),
    "Valence": ("LowModes.tail_layers LowModes.inverse_tail LowModes.inverse_sum LowModes.inverse_trace "
                "LowModes.massive_square LowModes.overlap_interval LowModes.trace_control "
                "LowModes.smooth_trace LowModes.sharp_trace"),
    "Quarter": "quarter_sum quarter_decay quarter_comparison",
    "RealTuning": "real_control variation_between tuning_variation real_iterates real_box real_tuning",
    "ComplexTuning": ("open_disk_bound along_trials complex_correction complex_remainder complex_contract "
                      "complex_box complex_self_map complex_error complex_stability trials_compact "
                      "fixed_on_closed_disk complex_tuning tuning_derivative"),
    "DiskDivision": ("Vacuum.poisson_three Vacuum.harmonic_three Vacuum.disk_division Vacuum.factor_real "
                     "Vacuum.kernel_integral Vacuum.projected_integral"),
    "LogMoment": ("Vacuum.split_exponential Vacuum.combine_integrals Vacuum.real_interval_radius "
                  "Vacuum.no_zero_bound Vacuum.zero_bound Vacuum.exponential_loss Vacuum.volume_moment "
                  "Vacuum.energy_moment"),
    "VolumeSelection": ("Vacuum.weights_sum Vacuum.common_subsequence Vacuum.simultaneous_moments "
                        "Vacuum.inner_disk Vacuum.retain_lower Vacuum.normal_moments Vacuum.finite_threshold "
                        "Vacuum.simultaneous_selection"),
    "Window": "window_error window_slope slope_quotient affine_slope slope_growth expected_slope",
    "ReflectionBounds": "ReflectionTest.rows ReflectionTest.numerical ReflectionTest.alternating",
    "ReflectionMatrix": "ReflectionTest.signed_row ReflectionTest.negative ReflectionTest.stable ReflectionTest.rescale",
    "TwoGridWave": "Wave.zero Wave.transverse Wave.normalized Wave.limit",
    "Longitudinal": "Wave.shift_sin Wave.longitudinal Wave.vacuum",
    "WaveSpin": "Wave.chiral_square Wave.chiral_star Wave.chiral_trace Wave.commute Wave.block Wave.clifford Wave.norm_block",
    "WaveVertex": "Wave.linear_shift Wave.vertex Wave.spin_trace Wave.adjoint_trace",
    "Bubble": "Wave.denominator_bounds Wave.even Wave.cancellation Wave.angular",
    "BubbleError": "Wave.product_error Wave.error",
    "MixedDet": "Entry.pair_laws Entry.coefficient Entry.mixed_det",
    "Entry": "Entry.first_block Entry.first_exp",
    "EntryIntegral": ("Entry.integral_nonsingular Entry.exp_pair Entry.channel "
                      "Entry.integral_pair Entry.integral_sign"),
    "Spatial": "Entry.spatial_direction Entry.spatial_block",
    "EntryGauge": "Entry.evolution Entry.continuous_evolution Entry.gauge_integral",
    "Vacuum": "Vacuum.divide Vacuum.recursion Vacuum.energy_bound Vacuum.select Vacuum.negative Vacuum.limit",
    "Spectral": ("Interaction.Spectrum.diagonal Interaction.Spectrum.norm_int "
                 "Interaction.Spectrum.compare Interaction.Spectrum.one_pair"),
    "Interaction": "Interaction.scaled_apply Interaction.log_power Interaction.no_power Interaction.criterion",
}


def roots(all_steps=False):
    claims = json.loads((HERE / "claims.json").read_text())
    target = claims["target"]
    steps = [s["lean"] for s in select_steps(claims, None if all_steps else CHECKED)]
    goals = [(s["module"], n) for s in steps for n in s["theorems"]]
    tests = target["tests"]
    test_file = FORMAL / "overlay" / (tests.replace(".", "/") + ".lean")
    names = re.findall(r"^theorem (test_\w+)\b", test_file.read_text(), re.M)
    require(len(names) >= 15, "incomplete target tests")
    goals += [(tests, "Paper." + n) for n in names]
    extra = [("Paper." + m, "Paper." + n) for m, v in SUPPLEMENT.items() for n in v.split()]
    goals.extend(extra)
    goals.append((target["module"], target["definition"]))
    require(len(set(n for m, n in goals)) == len(goals), "duplicate roots")
    print(f"Roots: {len(steps)} steps, {len(names)} tests, {len(extra)} supplementary theorems, "
          "one target definition", flush=True)
    return goals


def classify(root, modules):
    """Classify only sources from this project, not Lean and packages."""
    upstream, project = root / "upstream", root / "project"
    tracked = set(git(upstream, "ls-files", "-z", "*.lean").decode().split("\0"))
    unused = set(port.unused())
    groups = Counter()
    for m in sorted(modules):
        rel = Path(m.replace(".", "/") + ".lean")
        current = project / rel
        if not current.exists():
            require(m.split(".")[0] not in ("YM", "GaugeFieldConstruction", "Paper"),
                    f"missing project source for {m}")
            continue
        require(str(rel) not in unused, f"dependency in a stripped module: {m}")
        origin = port.source(rel)
        if str(origin) not in tracked:
            require((port.OVERLAY / rel).is_file(), f"untracked input: {rel}")
            kind = "new"
        elif origin != rel:
            kind = "adapted"
        elif current.read_bytes() == (upstream / origin).read_bytes():
            kind = "unchanged"
        else:
            kind = "edited"
        if m in REQUIRED:
            require(kind == "unchanged", f"edited Step 2 input: {m}")
        groups[kind] += 1
        print(f"SOURCE {kind} {m}" + (f" <- {origin}" if origin != rel else ""))
    print("Project modules:", dict(sorted(groups.items())))


def run(root, all_steps=False):
    _, command = prepare(root)
    goals = roots(all_steps)
    names = [f"{m}:{n}" for m, n in goals]
    command("lake", "build", *sorted({m for m, _ in goals}))
    report = command("lake", "env", "lean", "--run", str(HERE / "Replay.lean"), *names, capture=True)
    modules = {s[7:] for s in report.splitlines() if s.startswith("MODULE ")}
    require(set(REQUIRED) <= modules and {m for m, _ in goals} <= modules, "missing module")
    require([s[6:] for s in report.splitlines() if s.startswith("CHECK ")] == names, "incomplete replay")
    require({s[6:] for s in report.splitlines() if s.startswith("AXIOM ")} <= score.AXIOMS,
            "unapproved axiom")
    counts = re.findall(r"^CLOSURE (\d+) declarations in (\d+) modules$", report, re.M)
    require(len(counts) == 1 and int(counts[0][1]) == len(modules), "missing module count")
    require(report.strip().endswith(f"PASS {len(names)} roots replayed from an empty Lean environment"),
            "no final kernel readback")
    classify(root, modules)
    for line in report.splitlines():
        if not line.startswith("MODULE "):
            print(line)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--all-steps", action="store_true", help="also attempt the unverified ports")
    a = parser.parse_args()
    run(a.directory.resolve(), a.all_steps)
