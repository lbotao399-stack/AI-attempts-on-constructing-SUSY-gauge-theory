"""Reproduce the selected-sector check at pinned Git revisions. Python 3.9+.

--sources-only checks the pins, GoT source lock and new sources, then runs
the finite checks. --fresh rebuilds GoT and the application, --objects DIR
uses a trusted earlier --out of the pinned GoT verifier, --replay-only DIR
reads a previous application --out. All three run the axiom and kernel checks.
--compact optionally groups older dependencies and uses individual Mathlib
imports. This is a different build with the same kernel checks.
--shared-reports gives per-name results from a raw traversal of the
CollectAxioms edges in one pass. The replay kernel is unchanged.
--compiled-reader compiles the replay program with the pinned Linux leanc.
The contract is conditional. Never supply untrusted objects.
"""

import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RESEARCH = Path("n1/research")
FORMAL = RESEARCH / "mass_gap_formal_20261227"
GOT = RESEARCH / "gap_of_theory_20261227"
LOCK = RESEARCH / "mass_gap_h1_native_point_transfer_20261228/sources.json"
ST = RESEARCH / "lattice_gap_statement_20261229"
DAG = RESEARCH / "lattice_gap_dag_20261229"
U01 = RESEARCH / "mass_gap_u01_finite_input_20261228"
GREF = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
SREF = "5e0a80ac9646c4de27b73fde7bcdbe25926dc53e"
DREF = "3b4b143103c9c123521f2939e79d91f960b9a9ae"
VREF = "054078e2c41532315882e23cc7970c1adfa3d2df"
OPEN_LEAVES = RESEARCH / "lattice_gap_open_20261230"
SECTOR = RESEARCH / "mass_gap_u19_physical_sector_20261230"
ODD = RESEARCH / "mass_gap_h1_odd_curl_from_circles_20261229"
EREF = "87ad622d2ea42bf9364c64fb61274cfc7c801cbb"
MASS = RESEARCH / "mass_gap_d01_ordered_mass_comparison_20261230"
MREF = "9a6fbae9b207f9d4c0c0db2e30a10c344a724fb5"
RANK = RESEARCH / "overlap_sector_rank_20261231/RnkClaim.lean"
RREF = "c1f4aedb6ec6b669fe2daf58684cc4cb98cbdb0d"
NREF = "b3649010169620f46e24fd8449670f902ea6cc95"
NORMALIZED = RESEARCH / "mass_gap_u18_normalized_sector_20261230"
MASS_LIFT = RESEARCH / "mass_gap_d01_residual_plus_transfer_20261230"
LREF = VREF
SUPPLIERS = {
    RESEARCH / "chessboard_20261230": "5247a13f1f6958d7eefb30c34e620259bd2fc2bf",
    RESEARCH / "ward_real_time_20261230": "c5fa771559fbc6390c792006f759c9e8e0df12f4",
    RESEARCH / "lattice_moves_20261230": "635e772cd78195010fa09ce4969241857f66cb6c",
    RESEARCH / "flux_real_time_20261230": "79e5025dd080069e9e02990f7629f076cadb0424",
    RESEARCH / "limit_form_bounded_20261230": "70d458ef236f36638cc08ed097cf2799bb0f90e8",
    RESEARCH / "point_forms_20261230": "5842333f28c2097bf69e71ad0b438e96dad6c350",
    RESEARCH / "reconstruction_leaves_20261230": "e7206bd6e9aa81b12c18fcd69034c9b35146425f",
    RESEARCH / "schwartz_kernel_20261230": "5481c1451d319e8273ec60c49e99ee359446de2a",
    RESEARCH / "sector_charges_20261230": "585d864ca8bd2d8556d4fc659a65be57dd6f4cd9",
    RESEARCH / "sector_root_20261230": "880639681d90bc6373bf18bf43153721076799e2",
    RESEARCH / "sector_vacuum_20261230": "c7f5ac8b701eb17a85ce469cbb9e58190e40a61a",
    RESEARCH / "shell_transfer_20261230": "b1affe240fadda3d92a790549eb960045a23213d",
    RESEARCH / "torus_ward_sum_20261230": "7313d2d004b8181e46316e39311f82e951a81912",
}
RECON = RESEARCH / "reconstruction_leaves_20261230"
STATEMENT_TREE = "6fabb7f7b1a6d1271c7152baff43c46664eac0b8"
PINS = {
    NREF: {NORMALIZED: "83f11a20055fdaa94ee75db9bf56629bcd5b929f",
           MASS_LIFT: "bb35759c61acccba1d2500a46009ee6d6c8adcca",
           ST: STATEMENT_TREE, DAG: "4ac155b7df065187d3783d177cf6a4343916ae56"},
    RREF: {RANK: "c457a7b1b73264f7f979388ecf98b82f05b550c9", ST: STATEMENT_TREE,
           DAG: "4ac155b7df065187d3783d177cf6a4343916ae56"},
    MREF: {MASS: "9ca868077d4406257d24ef157776b3c57684b583"},
    EREF: {ODD: "625fdef421edd089a88d19369422d2277f91260d"},
    VREF: {**SUPPLIERS, LOCK.parent: "58eb522ed83bb7cb5af5669f501eaa95b0cebbf4",
           OPEN_LEAVES: "015200bd74982362923e57dce65a6a3dbecbea77",
           SECTOR: "d9d5c85b3ec62d9e7b268934ba67c8eae869cca5", ST: STATEMENT_TREE, DAG: "4ac155b7df065187d3783d177cf6a4343916ae56",
           U01: "1c063f8c5f788656b0dcb5568954df15ffc997f4",
           GOT: "96ee8624d2fc89d028339c4736f89605632ac6b6"},
    GREF: {GOT: "0a84f99e3eb9dac92998b5676a9f9d98fe19dc12",
           LOCK: "0541a79e01353c835f0f3b25edcfe868885837c2"},
    SREF: {ST: STATEMENT_TREE},
    DREF: {ST: STATEMENT_TREE, DAG: "d8a754326000ffe07de601fa0b9ae2fcbb2a77f9",
           U01: "1c063f8c5f788656b0dcb5568954df15ffc997f4",
           GOT: "96ee8624d2fc89d028339c4736f89605632ac6b6"},
}
THEOREMS = """NamedLimit.signed Pairing.boundary PhysicalGap.read Selected.final
SignedLimit.named SignedLimit.nonfree SignedLimit.selected common_set cumulantSectors
exclude_gauss extra_nonfree fixed gauss_euclid mixture_obstruction named_of_family
one_of_leaves nonfree_of_leaves AllSelections.finalNonfree named_of_leaves no_mixture_condensate opposite physical_gap_of_massGap point_defect
diagonal read_limit Running.transfer runningSectors masslessRunning_iff
Row.atZero_iff masslessTests_iff realize retain scalar_average select selected_of_final signal_of_value signed_nonfree
signed_of_nodes signed_of_square simultaneous Separated.witness one_nonfree ReflectionEstimate.product one_exception
Gram.bounds Collision.average CollisionTests.length CollisionTests.exclude collisionSectors
diagonal_with collision_of_leaves masslessCollision_iff
Application.nonfree Applied.gap CompactChart.all_tests CompactChart.dagger
CompactChart.detection CompactChart.extended_zero CompactChart.names CompactChart.original_not_all
CompactChart.real_tests CompactChart.separates Continuum.finite Continuum.identity
Continuum.matched Continuum.source Continuum.stress Continuum.tensor
Continuum.ward GraphPair.ambient_iff GraphPair.commute_iff GraphPair.contraction
GraphPair.homogeneous GraphPair.necessary GraphPair.region Modes.part_eq
Modes.probes NamedLimit.apply TestSupport.noncompact TestSupport.not_onto
TestSupport.onto apply_here continuum direct
finite_readings here ready_of_all registered
registered_of_leaves registered_of_data of_programme conditional same_threshold scalar_pin point_signal
Suppliers.kernel Suppliers.fields Suppliers.vacua Suppliers.discharge Suppliers.decomposition
Suppliers.expansion Suppliers.continuation
Essential.unique Essential.project Essential.of_exhaustion Essential.domain_of_bound
Charges.algebra Charges.cost Charges.vacuum Charges.essential Charges.all_directions Charges.odd
Charges.limit Charges.domain Charges.core Charges.momentum Charges.coercive Charges.kernel Charges.four
EnergyGrid.Fixed.identify EnergyGrid.Fixed.limits EnergyGrid.Normal.fixed EnergyGrid.Normal.read
EnergyGrid.Tests.growth EnergyGrid.Tests.sign EnergyGrid.VanishesAbove.limit EnergyGrid.at_cells
EnergyGrid.at_point EnergyGrid.cell EnergyGrid.chord_floor EnergyGrid.chords EnergyGrid.energy_cross
EnergyGrid.extract EnergyGrid.family_iff EnergyGrid.follow EnergyGrid.from_cells EnergyGrid.high_deficit
EnergyGrid.low_deficit EnergyGrid.minimum EnergyGrid.moving EnergyGrid.ratio_eq EnergyGrid.residual_iff
EnergyGrid.residual_limit EnergyGrid.residual_zero EnergyGrid.select EnergyGrid.test_iff
EnergyGrid.tests_iff EnergyGrid.track EnergyGrid.twist_iff
Defect.Failure.disjoint Defect.Failure.factor Defect.Failure.recurrence Defect.Failure.second
Defect.budget Defect.cyclic Defect.impossible Defect.increment Defect.killed Defect.product_dense
Defect.product_zero Defect.value WordRange.closed_positive WordRange.commute WordRange.moments_of_powers
WordRange.single
Defect.insert_unit Defect.move_powers Defect.shifted WordRange.powers
ordered_limit Response.value Response.full calibrate_full
Terminal.down NativeWitness.down CheckedSector.lower pair_threshold Completed.target inhabited_interval
NativeWitness.terminal different_sectors Intertwiner.separate Intertwiner.opposed Intertwiner.on_words
Intertwiner.Weak.reverse Intertwiner.Weak.transfer Intertwiner.Weak.vacuum Intertwiner.Weak.zero
UV.finite_mean UV.sparse_mean UV.choose_rate UV.line_price UV.RowBound.mean UV.mixed_of_rows UV.sectors_of_rows
UV.null_of_sectors sectorPart_of_programme UV.functions UV.limits UV.part_of_facts
UV.gram UV.on_basis UV.choose UV.Rule.preserve UV.estimate UV.pair_read UV.extract
UV.Rung.components UV.Rung.simultaneous UV.Rung.size_comp UV.mixed_to_sectors
Pure.weak_scalar Pure.single_of_net Pure.whole choose_ready
GraphPair.entry_den GraphPair.graded_of_dense GraphPair.pairs_of_joint
GraphPair.net_of_joint WordRange.controlled_positive WordRange.test_iff
WordRange.TestRange.dense WordRange.Controlled.test WordRange.range_eq
WordRange.moments_iff WordRange.pairs WordRange.pure_net Measured.ready
Balanced.half orient common_name pair_scale calibrate ratio FixedPlus.response FixedPlus.nonzero FixedPlus.periodic
programme_mass named_via Suppliers.familyClosed Suppliers.small Suppliers.words Suppliers.points Suppliers.limit
UnitCurrent.build UnitCurrent.choose UnitCurrent.charge
Continuum.low_component Continuum.line Continuum.compact_circles
Continuum.packet Continuum.normalized Continuum.native compare_registered
Local.zero_variance Local.ccr Frequency.variations Frequency.derivatives
Frequency.stress Frequency.energy_silent Frequency.pair_formula Frequency.filter_zero
Frequency.filter_keep no_silent_stress not_gauss
obstruction Line.uniqueness Local.separating Local.scalar_extend
Local.delta_small Frequency.read_plateau Windows.limit Windows.commutes
Frequency.vacuum_hole Frequency.lower Frequency.descend Frequency.normal_down
Windows.translated Frequency.normal_hole Frequency.Silent.union Frequency.puncture
extreme excitation Agrees.sub Agrees.inner Agrees.limit Agrees.equiv Agrees.transport
Agrees.same Agrees.trans mass_interval fixed_period back_at_zero ae_coupling ae_choice Application.zero
Completed.zero on_interval of_smeared Point.universal Point.smear_average Point.average_at
Point.mirror_order Point.reflected Point.square Point.weight_bound Point.Scales.vanish
Point.entry Point.bounds Point.mixed Point.Tests.reflect Point.Scales.transfer
Point.Tests.sectors Point.built_at Point.extra Profiles.unit Profiles.time Profiles.value Profiles.fromBoxes_eq
boxes_nonempty real_from_response real_values real_pin
Point.aggregate Point.loss Point.Stable.test Point.successive Point.sample_limit
Point.price_limit Point.extract Point.regulator Point.Reference.determinant Point.Reference.block
Point.Reference.cluster Point.Reference.zero Point.Reference.stable Point.Reference.regulator
Point.zero_cut Point.heat_limit Point.cluster Point.sector_limit Point.read_mean Point.reflected_mean
Point.exact_loss Point.sharp Point.sharp_price Point.necessary Point.sub_bounds Point.back Point.sufficient Point.equivalent
Point.Spin.degree Point.Spin.label_scale Point.Spin.reverse Point.Spin.reflect Point.Spin.dim Point.Spin.mass Point.Spin.plus Point.Spin.axial_matrix Point.Spin.reflection
Point.Spin.kernel Point.Spin.skew Point.Spin.fixed Point.Spin.wick Point.Spin.valid Point.Spin.star
no_smear_set spectrum_set gapped_anti spectrum_mono cut_at_zero common_cut exhaust nearly_half broad
Units.adjoint_fixed Units.anomaly_fixed Units.center Units.circles Units.curl Units.fixed Units.form
Units.line Units.matched Units.moving Units.multiplet Units.parity Units.product Units.ray Units.source
Continuum.chiral Continuum.on_reading Continuum.point_star Continuum.scaled_normalization
Continuum.scaled_packet Continuum.tag_label from_square
Continuum.plus Continuum.smear_slot Continuum.star_name
Register.action_pins Register.all_readings Register.all_smears Register.attach Register.b_act
Register.band_act Register.band_pair Register.bare Register.center_smear Register.field_pins
Register.fields Register.full_act Register.full_core Register.grade_band Register.hilbert_countable
Register.hilbert_separable Register.homogeneous Register.input_bound Register.laws Register.odd_smear
Register.output_bound Register.output_cost Register.p_act Register.piece_cost Register.poincare
Register.point_read Register.pushed Register.q_act Register.read Register.registry Register.rotate_smear
Register.same_action Register.smear Register.spans Register.spin_band Register.word_roster
Register.zero_word UnitCurrent.attach
PairPath.matches_volume PairPath.nonzero PairPath.path PairPath.prices Point.dyadic Point.schedule
Point.summable_ae Point.value_of_summable Prices.equivalent Prices.raw at_registry profile_test
twisted_of_price
MarkedLower.pair WordInputs.contact WordInputs.mass magnetic marked_iff
MatchBox.bracket_of_limit MatchBox.identify MatchBox.marked_iff MatchBox.side MatchBox.track
MatchBox.uniform MatchBox.vacuum PairPath.small
Tagged.Labels.Q Tagged.Labels.action Tagged.Labels.add Tagged.Labels.anchors Tagged.Labels.bar
Tagged.Labels.current Tagged.Labels.current_label Tagged.Labels.deriv Tagged.Labels.detect
Tagged.Labels.equiv Tagged.Labels.one Tagged.Labels.operators Tagged.Labels.project Tagged.Labels.read
Tagged.Labels.sample Tagged.Labels.smear Tagged.derivative Tagged.restore
Continuum.bundle Continuum.labels Continuum.measured_ward Continuum.original_chiral
Continuum.original_normalized Continuum.original_plus Continuum.original_return PairPath.priced_gap
PairPath.register Profile.charge Profile.density Profile.name Profile.odd_zero Profile.support
Tagged.Labels.axial Tagged.Labels.center Tagged.Labels.circle Tagged.Labels.circles
Tagged.Labels.direction Tagged.Labels.frame Tagged.Labels.full Tagged.Labels.grading Tagged.Labels.left
Tagged.Labels.line Tagged.Labels.lorentz Tagged.Labels.low Tagged.Labels.lowLine Tagged.Labels.matched
Tagged.Labels.moving Tagged.Labels.normalized Tagged.Labels.oneForm Tagged.Labels.origin
Tagged.Labels.parity Tagged.Labels.pauli Tagged.Labels.point Tagged.Labels.ray Tagged.Labels.readTest
Tagged.Labels.right Tagged.Labels.rotate Tagged.Labels.sign_eq Tagged.Labels.single Tagged.Labels.speed
Tagged.Labels.turn Tagged.blocks Tagged.call Tagged.correction Tagged.current_stress Tagged.mixed_stress
Tagged.on_registry Tagged.original_blocks Tagged.terminal_of_return fixed_margin
ChargeFacts.from_leaves Probe.Slow.tail Probe.all_paths Probe.cut_iff Probe.no_slow Probe.of_log
Probe.of_log_lower Probe.of_running Probe.pair_limit Probe.positive Probe.seen_iff Probe.towards
UV.anomaly UV.charge_facts UV.incompatible UV.multiplet UV.paths agree_of_plain
NativeWitness.returned
Covered.of_pair MatchBox.cover_iff Window.Cover.mono Window.Cover.recurrent Window.Recurrent.cover
Window.absolute Window.cover_of_eventual Window.iff_recurrent Window.of_sum Window.strict covered_iff
lower_re periodic_of_positive price_at rules_of_positive
FiniteRank.count FiniteRank.exact_test FreeSamples.at_frame FreeSamples.at_selection
FreeSamples.bound_iff FreeSamples.equations FreeSamples.of_equations WindowLattice.withLimit
FiniteRank.of_lift FreeSamples.lift_mem FreeSamples.of_lift Jet.at_momentum Jet.bianchi Jet.determinant
Jet.isolate_left Jet.isolate_right Jet.left_inverse Jet.maxwell Jet.null Jet.perp Jet.perp_left
Jet.perp_right Jet.right_inverse conditional_of_lift
Jet.expand Jet.left_block Jet.right_block Jet.spin_expand Jet.wave_left Jet.wave_right Jet.weyl_add
Jet.d_const_mul Jet.d_mul Jet.d_plane Jet.phase_apply Jet.phase_axis Jet.phase_prev Jet.plane_diff
Jet.plane_formula Jet.plane_smooth Jet.read_plane Jet.read_zero Jet.spinD_plane Jet.succ_ne
Jet.arm_apply Jet.curl Jet.d_potential Jet.divergence Jet.potential_smooth Jet.radial Jet.read_curl
Jet.Fermion.derive Jet.Fermion.smooth Jet.Photon.curl Jet.Photon.smooth Jet.derivAt_map Jet.derivAt_sum
Jet.dirac Jet.gauge_curl Jet.gauge_maxwell Jet.gauge_radial Jet.gauge_smooth Jet.gluino_smooth
FreeSamples.lift_of_polynomial Jet.Data.free Jet.OddMode.kernel conditional_of_polynomial
FiniteRank.finite_detect FiniteRank.lift_of_tests
FreeSamples.finite_polynomials FreeSamples.independent_iff FreeSamples.lift_iff
FreeSamples.represent_onto conditional_of_finite conditional_of_independent
ExpCut.below ExpCut.bounds ExpCut.enclose ExpCut.first ExpCut.mass ExpCut.positive ExpCut.residual
ExpCut.Tilt.actual_bdd ExpCut.Tilt.lower_bounds ExpCut.Tilt.nonneg ExpCut.Tilt.poly_cont
ExpCut.Tilt.price_bdd ExpCut.Tilt.sandwich ExpCut.Tilt.signed ExpCut.Tilt.sound ExpCut.Tilt.witness
Gauge.action_bound Gauge.action_cont Gauge.base_integrable Gauge.compensation Gauge.neutral_integrable
Gauge.neutral_pos Gauge.normalizer Gauge.polynomial_bounds Gauge.reference Gauge.split Gauge.trace_bound
MomentTest.absolute MomentTest.exact_pair MomentTest.good MomentTest.iff_covered
MomentTest.marked_integrable MomentTest.price MomentTest.sound MomentTest.witness PairPath.moments
ProfileTest.paid
ExpCut.Tilt.discount_eq ExpCut.Tilt.entry_integrable ExpCut.Tilt.series_eq ExpCut.oriented
ExpCut.term_shift MomentTest.integral_iff
ExpCut.Tilt.sign PeriodBaire.Boxes.sub PeriodBaire.array PeriodBaire.bound PeriodBaire.boxes
PeriodBaire.by_span PeriodBaire.certified_iff PeriodBaire.choose_limits PeriodBaire.continuous_sample
PeriodBaire.continuous_word PeriodBaire.convergence PeriodBaire.factor PeriodBaire.fixed_iff
PeriodBaire.fixed_of_bound PeriodBaire.fixed_of_estimate PeriodBaire.four PeriodBaire.four_iff
PeriodBaire.limitsP PeriodBaire.locality PeriodBaire.moments_iff PeriodBaire.norm_to_parts
PeriodBaire.on_set PeriodBaire.one_set PeriodBaire.open_limits PeriodBaire.parts_to_norm
PeriodBaire.patterns PeriodBaire.same_field PeriodBaire.scale_eventually PeriodBaire.separated
PeriodBaire.shift_at PeriodBaire.shifted_good PeriodBaire.shifted_mean PeriodBaire.translate_at
PeriodBaire.uniform PeriodBaire.word_shift
FreeSamples.all_weights FreeSamples.finite_lift FreeSamples.independent FreeSamples.lifted
FreeSamples.samples from_samples
Fit.Branch.full Fit.Estimate.tests Fit.Full.branch Fit.Limits.data_tendsto Fit.Rows.choose Fit.all_iff
Fit.at_field Fit.clear_A Fit.clear_P Fit.closed_limit Fit.closed_witness Fit.column_sum
Fit.compact_scaled Fit.convex_error Fit.dimension Fit.error_cont Fit.fit_value Fit.fixed_scale Fit.front
Fit.front_limit Fit.further Fit.hit Fit.inside Fit.limit_pair Fit.limits Fit.locate Fit.one_pair
Fit.paired_iff Fit.parity_lift Fit.possible_closed Fit.possible_limit Fit.predict_eq Fit.pull
Fit.pure_read Fit.pure_representative Fit.ready Fit.rows_iff Fit.scaled_ne Fit.scaled_unique
Fit.scales_iff Fit.sep_compact Fit.short_apart Fit.short_range Fit.shrink_clear Fit.tests_mapWord
Fit.uniform Handoff.Chart.calibrate Handoff.Chart.coordinates Handoff.Chart.dual Handoff.Meets.zero
Handoff.Panel.Dual.anchor Handoff.Panel.Dual.decode Handoff.Panel.Dual.derivative_iff
Handoff.Panel.Dual.descent Handoff.Panel.Dual.extend Handoff.Panel.Dual.extra_iff Handoff.Panel.Dual.full
Handoff.Panel.Dual.joint Handoff.Panel.Dual.project Handoff.Panel.Dual.vanish Handoff.Panel.build
Handoff.Panel.descent_of_fit Handoff.Panel.model_apply Handoff.Panel.model_expand Handoff.Panel.onto
Handoff.Slice.converge Handoff.Slice.result_iff Handoff.chart Handoff.count_checks Handoff.in_tails
Handoff.joint_iff Handoff.meets_of_refine Handoff.necessity Handoff.of_joint Handoff.refine_words
Handoff.residual_limit Handoff.restrictSelection Handoff.rows_zero Handoff.score_limit
Handoff.score_nonneg Handoff.score_zero Handoff.slice Handoff.slot_limits Handoff.tails_iff
Handoff.tails_neBot Handoff.thin Handoff.to_limit Handoff.to_zero Handoff.universal_joint
Fit.Compatible.finite Fit.Compatible.restrict Fit.Compatible.subsystem Fit.Screen.tests Fit.augment_cont
Fit.augment_iff Fit.compatible_of_fit Fit.eliminate Fit.error_coord Fit.gap_cont Fit.gap_le Fit.identity
Fit.interpolated Fit.minor_eq Fit.normalize_error Fit.replace Fit.scalar_iff Fit.screen_iff
Fit.screen_of_fit Fit.solved
Defect.Sparse.carry Defect.doubled Defect.pair_zero Exterior.annihilate Exterior.bounded Exterior.dense
Exterior.derivative_unique Exterior.from_open Exterior.grow Exterior.prim_deriv Exterior.prim_symbol
Exterior.raised Exterior.ray Exterior.read_deriv Exterior.real_wave Exterior.remote Exterior.remote_word
Exterior.short_constant Exterior.slide Exterior.slope_bound Exterior.wave_symbol
WordRange.Alternating.vacuum WordRange.at_vacuum WordRange.denominator WordRange.exchange
WordRange.moments_of_vacuum WordRange.outside
Defect.Failure.sparse Defect.Growth.sparse Defect.block_nonneg Defect.buffer_nonneg Defect.buffer_product
Defect.buffer_sum Defect.buffer_summable Defect.cyclic_sparse Defect.double_block Defect.dyad_impossible
Defect.finite_product Defect.halve Defect.harmonic Defect.logarithmic Defect.read_iff Defect.root_le
Defect.size_next Defect.size_pos WordRange.factorial_vacuum
Micro.compare Micro.diagonal_limit Micro.difference Micro.dist_space Micro.exists_mean
Micro.label_rotations Micro.label_spaces Micro.localize Micro.mean_limit Micro.normalized Micro.pairs
Micro.points Micro.residue_limit Micro.seed_mem Micro.seed_val Micro.shape Micro.sharp Micro.transfer
Micro.vac_energy Micro.vanish Micro.zero_time Point.Scales.coefficient_gap Point.Scales.gap_limit
Point.Steps.row Point.Steps.sectors Point.TwoStable.test Point.extra_two Point.extract_two Point.facts_at
Point.mesh_gap Point.two Profiles.continuous_integral Profiles.near Profiles.shrinks Profiles.small_prod
Turn.Regular.same Turn.at_axis Turn.at_pair Turn.axis_mem Turn.back_mem Turn.boost_axis Turn.boost_cont
Turn.clock_eq Turn.continued Turn.coord Turn.diagonal Turn.evaluate Turn.moved Turn.moved_pair Turn.pair
Turn.quarter_mem Turn.shifted_shrinks Turn.shifted_start Turn.slide_apply Turn.two_strict Turn.undo
Turn.wedge
Profiles.close_integral
AxisTest.Ray.extract AxisTest.Ray.probe AxisTest.Ray.running AxisTest.Trace.limits AxisTest.Trace.scalar
AxisTest.Trace.steps AxisTest.big_limit AxisTest.big_small AxisTest.bump AxisTest.cancel AxisTest.change
AxisTest.cont AxisTest.continuous_length AxisTest.dimension AxisTest.distinct AxisTest.independent
AxisTest.length_smul AxisTest.log_limit AxisTest.log_ratio AxisTest.ordered AxisTest.radial
AxisTest.radius_eq AxisTest.ratio_limit AxisTest.scalar_weight AxisTest.scale_limit
AxisTest.scaled_integral AxisTest.slow AxisTest.switch_limit AxisTest.tag_cancel AxisTest.tiny_limit
AxisTest.tiny_small AxisTest.uniform AxisTest.unit AxisTest.vector
AxisTest.Drop.left AxisTest.Drop.right AxisTest.Three.probe AxisTest.Three.running AxisTest.Leading.block
AxisTest.Leading.determinant AxisTest.Leading.valid AxisTest.Leading.value AxisTest.Meets.extract
AxisTest.Meets.rate AxisTest.Mirror.constant AxisTest.Mirror.cross AxisTest.Rate.flip
AxisTest.Rate.transport AxisTest.Readings.trace AxisTest.Seen.fill AxisTest.Signal.probe
AxisTest.Signal.running AxisTest.across AxisTest.antipode AxisTest.apart AxisTest.box2_eq
AxisTest.box2_mul AxisTest.box2_neg AxisTest.box2_one AxisTest.box2_star AxisTest.box2_tm
AxisTest.box2_trans AxisTest.carry AxisTest.centered_value AxisTest.chiral_entry AxisTest.cycle_spin
AxisTest.cycle_still AxisTest.cycle_vec AxisTest.euc_time AxisTest.exchange AxisTest.half_spin
AxisTest.half_still AxisTest.half_vec AxisTest.half_zero AxisTest.inner_form AxisTest.intertwine
AxisTest.isotropic AxisTest.lift_cont AxisTest.lift_value AxisTest.neg_left AxisTest.neg_right
AxisTest.one_reflected AxisTest.read_entry AxisTest.read_labels AxisTest.reflect AxisTest.rotate
AxisTest.scalar_pair AxisTest.separate AxisTest.smul_left AxisTest.smul_right AxisTest.space_zero
AxisTest.spin AxisTest.star_star AxisTest.time_pair AxisTest.vanishing AxisTest.vec AxisTest.weight_real
AxisTest.weight_zero
AxisTest.charge_difference AxisTest.chiral_der AxisTest.constant_entry AxisTest.cross_vanish
AxisTest.defect_chiral AxisTest.deriv_entry AxisTest.ward_der""".split()


def ensure(test, why):
    if not test:
        raise SystemExit(f"FAIL {why}")


def git(*args, data=None):
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT, input=data)


def pins():
    for rev, expected in PINS.items():
        try:
            lines = git("ls-tree", rev, "--", *expected).decode().splitlines()
        except subprocess.CalledProcessError:
            raise SystemExit(f"Missing Git history for {rev}. See README.md for fetch commands.")
        found = {Path(f): h.split()[2] for h, f in (x.split("\t") for x in lines)}
        ensure(found == expected, f"input tree mismatch at {rev}")


def copy_blobs(destination, rev, paths):
    """Read only regular source data. No checkout, index write or branch change."""
    paths = sorted(set(map(Path, paths)))
    for p in paths:
        ensure(not p.is_absolute() and ".." not in p.parts and "\n" not in str(p), f"path {p}")
    data = git("cat-file", "--batch", data="".join(f"{rev}:{p}\n" for p in paths).encode())
    pos = 0
    for p in paths:
        end = data.index(b"\n", pos)
        record = data[pos:end].split()
        ensure(len(record) == 3 and record[1] == b"blob", f"missing blob {rev}:{p}")
        pos = end + 1 + int(record[2])
        ensure(data[pos:pos + 1] == b"\n", f"truncated blob {p}")
        out = destination / p
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data[end + 1:pos])
        pos += 1
    ensure(pos == len(data), "unexpected Git data")


def package(dest, rev, *folders):
    files = git("ls-tree", "-r", "--name-only", "-z", rev, "--", *folders).decode().split("\0")
    copy_blobs(dest, rev, [p for p in files if p.endswith((".py", ".lean", ".txt"))])


def stage(h1, base, revision=DREF):
    """Use the historical native lock, independent of the working tree."""
    pins()
    for dest, rev in ((h1, GREF), (base, revision)):
        copy_blobs(dest, rev, [FORMAL / "lake-manifest.json", FORMAL / "lean-toolchain"])
        (dest / FORMAL / ".lake").symlink_to(ROOT / FORMAL / ".lake", target_is_directory=True)
        package(dest, rev, GOT)
    package(base, revision, ST, DAG, U01)
    copy_blobs(h1, GREF, [LOCK])
    lock = json.loads((h1 / LOCK).read_bytes())
    copy_blobs(h1, GREF, [v["path"] for v in lock.values()])
    paths = [RESEARCH / x for f in (ST / "Map/modules.txt", DAG / "modules.txt")
             for x in (base / f).read_text().split()]
    copy_blobs(base, revision, paths)
    for f in (h1 / GOT).rglob("*.lean"):
        ensure(f.read_bytes() == (base / f.relative_to(h1)).read_bytes(), f"GoT changed at {f}")
    for f in (FORMAL / "lake-manifest.json", FORMAL / "lean-toolchain", GOT / "verify.py"):
        ensure((h1 / f).read_bytes() == (base / f).read_bytes(), f"different {f}")


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def terminal_source(h1):
    """The predicate at e should be exactly the body of the registered existential."""
    src = (h1 / FORMAL / "XuGap/ContinuumGap.lean").read_text()
    body = src.split("theorem MultipletChart.gap_from_continuum", 1)[1]
    body = body.split("∃ e : ℝ, ", 1)[1].split(" := by", 1)[0]
    app = (HERE / "SectorGap/E4.lean").read_text().split("def Terminal ", 1)[1]
    here = app.split(": Prop :=", 1)[1].split("theorem NativeWitness.terminal", 1)[0]
    ensure(here.split() == body.split(), "registered H1 conclusion changed")
    print("PASS exact H1 conclusion at the native threshold.", flush=True)


def independent_source():
    """The rank comparison uses the same text and the same statement and DAG trees."""
    peer = git("show", f"{RREF}:{RANK}").decode()
    own = (HERE / "SectorGap/FreeSamples.lean").read_text()
    start = "def FreeIndependent : Prop :="
    ensure(peer.count(start) == own.count(start) == 1, "free-field declaration count")
    ensure(peer.split(start)[1].split("\n\n")[0] == own.split(start)[1].split("\n\n")[0],
           "free-field independence criterion changed")
    print("PASS identical FreeIndependent body at", RREF, flush=True)


def new_files(got):
    """Apply the pinned GoT scanner, extending only its list of module roots."""
    files = {"SectorGap." + p.stem: p for p in (HERE / "SectorGap").glob("*.lean")}
    names = ["SectorGap." + t for t in THEOREMS]
    expected = sorted(names)
    seen, deps = [], {}
    before = got.OURS
    try:
        got.OURS = (*before, "SectorGap", "LatticeOpen", "PhysicalSector", "PositiveMass", "Board", "LatticeMove", "LatticeGap", "LatticeDag", "Map", "Recon", "PointForm",
                    "SectorCharge", "OneVacuum", "SectorRoot", "LimitForm", "SchwartzKernel",
                    "Shell", "TorusSum", "RealFlux", "WardReal", "CoreDense", "IrExtend", "IrCoefficient", "IrScalar",
                    "MixSpace", "MixTranslate", "IrDense", "OddFaces", "PuBlend")
        for n, f in sorted(files.items()):
            text = f.read_bytes().decode("utf-8")
            imports = got.scan(n, text)
            deps[n] = [m for m in imports if m.startswith("SectorGap.")]
            seen.extend(re.findall(r"^#print axioms (\S+)$", got.code(n, text), re.M))
    finally:
        got.OURS = before
    ensure(sorted(seen) == expected and len(names) == len(set(names)), "theorem list changed")
    todo, used = ["SectorGap.Application"], set()
    while todo:
        n = todo.pop()
        if n in used:
            continue
        ensure(n in files, f"missing {n}")
        used.add(n)
        todo.extend(deps[n])
    ensure(used == set(files), "unreachable source")
    list(TopologicalSorter(deps).static_order())
    print(f"PASS {len(files)} selected-sector sources, {len(names)} requested axiom reports.", flush=True)
    return files, names


def more(base, own):
    """The extra modules and reports of the pinned DAG verifier, with our additions."""
    folder = base / DAG
    files = {".".join(p.relative_to(folder).with_suffix("").parts): p
             for p in (folder / "LatticeDag").rglob("*.lean")}
    top = {"CommonRing": "CommonRing.", "overlap_stress_translation_20261230": "",
           "overlap_current_conservation_20261230": "", "overlap_spinor_trace_recovery_20261230": "",
           "overlap_translation_core_20261230": "", "overlap_odd_locality_20261230": "",
           "overlap_vacuum_recovery_20261230": ""}
    for x in (folder / "modules.txt").read_text().split():
        p = folder.parent / x
        files[top.get(p.parent.name, "XuGap.") + p.stem] = p
    files.update(("XuGap." + p.stem, p) for p in (folder / "Shims").glob("*.lean"))
    names = ["LatticeDag." + t for t in (folder / "theorems.txt").read_text().split()]
    return files | own[0], names + own[1]



def positive_files(base, directory):
    """Just the closure of the radius and finite-word lemmas of #2045."""
    package(base, MREF, MASS)
    sources = {"OrderedMass." + p.stem: p for p in (base / MASS).glob("*.lean")}
    sources.update({"PositiveMass." + p.stem: p for p in (base / MASS / "positive").glob("*.lean")})
    used, todo = {}, ["PositiveMass.Radius", "PositiveMass.FiniteWords"]
    while todo:
        name = todo.pop()
        if name not in used:
            used[name] = sources[name]
            imports = re.findall(r"^import (\S+)", sources[name].read_text(), re.M)
            todo.extend(m for m in imports if m.split(".")[0] in {"PositiveMass", "OrderedMass"})
    ensure(not set(used).intersection(directory), "mass comparison overlap")
    ensure(len(used) == 72, f"positive mass closure changed to {len(used)}")
    directory.update(used)
    print(f"PASS {len(used)} positive mass and word comparison modules.", flush=True)


def registry_files(base, directory):
    """The original U18 registry, including the U17 scalar comparison."""
    paths = [Path(x) for x in (HERE / "registry.txt").read_text().split()]
    files = {"XuGap." + p.stem: base / p for p in paths}
    ensure(paths == sorted(set(paths)) and len(files) == len(paths) == 66, "registry manifest")
    ensure(all(p.is_relative_to(RESEARCH) and p.suffix == ".lean" for p in paths), "registry path")
    ensure(not set(files).intersection(directory), "overlapping registry modules")
    ensure(all(not p.exists() for p in files.values()), "registry paths already used")
    copy_blobs(base, VREF, paths)
    # PEER_REVIEW.md at the original selected application records
    # these bytes individually, independently of the import closure.
    reviewed = {
        "Carrier": "c2d1fda5fc22e645fd514cad15aaebad791c3c469f2e4e10e78ea561d27a0722",
        "Registry": "5fe32296ed266884b21939a3d8b61ae96e2d593f9fa0d2777c70a69bc11cd632",
        "Terminal": "28704408a3435726138e36c294055f046a639fc6f02e5d5419cb1c3094461e33",
    }
    for suffix, digest in reviewed.items():
        src = files["XuGap.ActualCommonRNU18" + suffix]
        ensure(hashlib.sha256(src.read_bytes()).hexdigest() == digest, f"registry {suffix} changed")
    directory.update(files)
    print(f"PASS {len(files)} original registry inputs at {VREF}.", flush=True)


def family_files(base, directory):
    """The open-leaf bridge and #2057's finite positivity and compactness results."""
    files = {"LatticeOpen." + n: OPEN_LEAVES / "LatticeOpen" / (n + ".lean")
             for n in "Act Final Leaves Massless Weaker".split()}
    files.update({"PhysicalSector." + n: SECTOR / (n + ".lean") for n in
                  ("Bare Continuity Energy Entire Exponential Holonomy Invertible Kinetic "
                   "Orientation Partition Positive Prices Shift Uniform").split()})
    ensure(not set(files).intersection(directory), "overlapping family modules")
    copy_blobs(base, VREF, list(files.values()))
    directory.update({n: base / p for n, p in files.items()})
    print(f"PASS {len(files)} family and open-leaf modules at {VREF}.", flush=True)


def free_files(base, directory):
    """The #2121 all-weight inequality and its MassLift dependency, adopted at #2126."""
    names = ("CentralPolynomial ColourAction ColourMean ColourVolume FiniteSeparation "
             "FreeDimensions FreeRank GaugeSolutions GradedRead InvariantLift JetCoefficient "
             "JetPolynomial JetRows JetSymbols LeadingJet LinearRead MaxwellWave NameJets "
             "PolarBases PolarImage Polarization RadialWave ScaleJets SectorKernel "
             "SuperInterpolation SuperValues SymbolNull WavePower WavePrimitive WaveProjection "
             "WeylWave WordBlocks WordLift")
    files = {"PhysicalSector." + n: NORMALIZED / (n + ".lean") for n in names.split()}
    files.update({"MassLift." + n: MASS_LIFT / (n + ".lean") for n in
                  "Averaging Cycle Exterior Free Jets Potential Replacement Seven".split()})
    ensure(len(files) == 41 and not set(files).intersection(directory), "rank source overlap")
    copy_blobs(base, NREF, files.values())
    directory.update({n: base / p for n, p in files.items()})
    print(f"PASS {len(files)} free-rank imports at {NREF}.", flush=True)


def shell_files(base, directory):
    """The three raw window proofs. Supply curl decay from the pinned E4 circle closure."""
    names = ("FixedWindowRate", "RawSmallShell", "RawOddShell")
    files = {"D4Bridge." + n: LOCK.parent / (n + ".lean") for n in names}
    ensure(not set(files).intersection(directory), "duplicate window modules")
    ensure(all(not (base / p).exists() for p in files.values()), "window source overlap")
    copy_blobs(base, VREF, files.values())
    f = base / files["D4Bridge.FixedWindowRate"]
    old = b"import D4Bridge.MeasuredOddDecay\n"
    source = f.read_bytes()
    ensure(source.startswith(old), "unexpected window import")
    f.write_bytes(b"import XuGap.OddCurlFromCircles\n" + source[len(old):])
    directory.update({n: base / p for n, p in files.items()})
    print("PASS three window proofs, one narrowed header.", flush=True)


def supply_files(base, directory):
    """Inputs of ClosedPart and FamilyClosed, and the compact commutant proof."""
    positive_files(base, directory)
    registry_files(base, directory)
    family_files(base, directory)
    free_files(base, directory)
    shell_files(base, directory)
    package(base, LREF, *SUPPLIERS)
    files = {}
    for sub in SUPPLIERS:
        folder = base / sub
        for f in folder.rglob("*.lean"):
            n = ".".join(f.relative_to(folder).with_suffix("").parts)
            ensure(n not in files, f"duplicate {n}")
            files[n] = f
    extras = [RESEARCH / x for x in (base / RECON / "modules.txt").read_text().split()]
    for p in extras:
        expected = git("cat-file", "blob", f"{LREF}:{p}")
        if (base / p).exists():
            ensure((base / p).read_bytes() == expected, f"changed imported file {p}")
        else:
            (base / p).parent.mkdir(parents=True, exist_ok=True)
            (base / p).write_bytes(expected)
        key = ("" if p.parent.name.startswith("overlap_") else "XuGap.") + p.stem
        ensure(key not in files, f"duplicate {key}")
        files[key] = base / p
    compact = [RESEARCH / x for x in (HERE / "commutant.txt").read_text().split()]
    ensure(len(compact) == len(set(compact)) == 20, "compact field source list")
    ensure(all(not (base / p).exists() for p in compact), "reused commutant path")
    copy_blobs(base, LREF, compact)
    for p in compact:
        ensure(p.stem not in files, f"duplicate {p.stem}")
        files[p.stem] = base / p
    # Compact polynomial purity only needs the weak commutant direction.
    # Narrow four import headers to avoid bringing in unrelated theorems
    # for the entire mixed representation. Never edit a declaration.
    purity = [RESEARCH / x for x in (HERE / "purity.txt").read_text().split()]
    ensure(len(set(purity)) == len(purity) == 23, "purity inputs")
    ensure(all(not (base / p).exists() for p in purity), "reused purity path")
    copy_blobs(base, LREF, purity)
    narrow = {
        "VcSpan": (["AmFinal"], ["AmTotal"]),
        "DmFactor": (["WtEnd"], ["WtStmt"]),
        "DmPoly": (["WtEnd"], ["WtStmt", "AmPaired", "VcSpan", "IrDense"]),
        "PuBase": (["PuClaim", "DmLaw"], ["PuClaim", "DmEquiv"]),
    }
    for p in purity:
        name = p.stem
        ensure(name not in files, f"duplicate {name}")
        f = base / p
        if name in narrow:
            def header(imports):
                return "".join("import " + m + "\n" for m in imports).encode()
            old, new = map(header, narrow[name])
            data = f.read_bytes()
            ensure(data.startswith(old + b"\n"), f"unexpected imports in {name}")
            f = base / "trimmed" / p.name
            f.parent.mkdir(exist_ok=True)
            f.write_bytes(new + data[len(old):])
        files[name] = f
    print("PASS 23 polynomial purity modules, four narrowed import headers.", flush=True)
    for name, path in files.items():
        ensure(name not in directory or directory[name] == path, f"conflict {name}")
    directory.update(files)
    print(f"PASS {len(SUPPLIERS)} proof packages, {len(extras)} named imports, 20 compact field sources.", flush=True)


def e4_files(base, got, directory):
    """Join the circle terminal closure. Require exact identity on every overlap."""
    h1, _ = got.sources()
    known = original_files(base, directory)
    manifest = git("cat-file", "blob", f"{EREF}:{ODD}/CLOSURE.sha256")
    rows = [line.split() for line in manifest.decode().splitlines()]
    ensure(len(rows) == len({n for _, n, _ in rows}) == 1608, "circle source list")
    new = {n: Path(p) for _, n, p in rows if n not in known and n not in h1}
    ensure(all(not (base / p).exists() for p in new.values()), "would overwrite a circle source")
    copy_blobs(base, EREF, new.values())
    for sha, n, path in rows:
        data = h1[n] if n in h1 else (known[n] if n in known else base / path).read_bytes()
        ensure(hashlib.sha256(data).hexdigest() == sha, f"E4 bytes disagree at {n}")
    directory.update({n: base / p for n, p in new.items()})
    print(f"PASS {len(rows)} E4 modules, {len(new)} new and {len(rows)-len(new)} identical.", flush=True)


def original_files(base, extra):
    """Source names in the statement verifier with --map and the additional modules."""
    st = base / ST
    files = {"XuGap." + p.stem: p for p in (base / U01).glob("*.lean")}
    for key in ("LatticeGap", "Map"):
        files.update((".".join(p.relative_to(st).with_suffix("").parts), p)
                     for p in (st / key).rglob("*.lean"))
    for x in (st / "Map/modules.txt").read_text().split():
        files[("CommonRing." if "/CommonRing/" in x else "XuGap.") + Path(x).stem] = st.parent / x
    for name, path in extra.items():
        ensure(name not in files or files[name] == path, f"conflict {name}")
    return files | extra


def check_graph(got, files):
    texts, deps = got.sources()
    for n, f in files.items():
        ensure(n not in texts, f"would shadow {n}")
        data = f.read_bytes()
        if not n.startswith(("XuGap.", "CommonRing.")):
            plain = re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S)
            ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", plain),
                   f"forbidden word in {n}")
        texts[n] = data
        imports = re.findall(r"^import (\S+)", data.decode(), re.M)
        deps[n] = [x for x in imports if x.split(".")[0] not in got.EXTERNAL]
    missing = set().union(*map(set, deps.values())) - set(texts)
    ensure(not missing, f"missing modules {sorted(missing)}")
    list(TopologicalSorter(deps).static_order())
    seen, work = set(), ["SectorGap.Application"]
    while work:
        n = work.pop()
        if n not in seen:
            seen.add(n)
            work.extend(deps[n])
    ensure({"XuGap.ContinuumGap", "XuGap.OddCurlFromCircles", "D4Bridge.CurrentProfile", "SectorGap.Suppliers",
            "D4Bridge.RawOddShell", "XuGap.ActualCommonRNU18Registry", "LatticeOpen.Weaker",
            "PhysicalSector.Positive", "PhysicalSector.FreeRank", "MassLift.Potential",
            "SectorGap.RegistryScalar", "SectorGap.RegisteredModel",
            "XuGap.ActualFiniteSU2OverlapU01", "SectorGap.Registered"} <= seen, "missing endpoint")
    print(f"PASS {len(files)} application modules, {len(seen)} reachable including GoT. "
          "No changed shadows or missing imports.", flush=True)
    return texts, deps


def registered_files(h1, got, directory):
    """The current calibration and tagged normalization outside the closure of GapOfTheory."""
    text = (h1 / LOCK).read_bytes()
    ensure(hashlib.sha256(text).hexdigest() == got.LOCK_SHA, "unexpected native lock")
    pinned = json.loads(text)
    keys = ("D4Bridge.FixedNormalization", "D4Bridge.CurrentNormalization", "D4Bridge.CurrentProfile",
            "XuGap.ActualTaggedCommonNormalizedChart", "XuGap.ActualTaggedCommonEquivDerivative",
            "XuGap.ActualTaggedCommonEquivWard")
    files = {name: h1 / pinned[name]["path"] for name in keys}
    for name, f in files.items():
        ensure(hashlib.sha256(f.read_bytes()).hexdigest() == pinned[name]["sha256"], f"changed {name}")
    ensure(not set(keys).intersection(directory), "duplicate H1 modules")
    directory.update(files)
    print(f"PASS {len(files)} additional H1 normalization sources.", flush=True)



def rel(name):
    return Path(*name.split(".")).with_suffix(".lean")


def given_objects(objects, stage, texts):
    """Include only the named modules. No writable link into the user's stage."""
    for name, data in texts.items():
        source = rel(name)
        obj = source.with_suffix(".olean")
        ensure((objects / obj).is_file(), f"missing {objects / obj}")
        ensure((objects / source).read_bytes() == data, f"different source for {name}")
        if objects != stage:
            (stage / source).parent.mkdir(parents=True, exist_ok=True)
            (stage / source).write_bytes(data)
            try:
                os.link(objects / obj, stage / obj)
            except OSError:
                shutil.copyfile(objects / obj, stage / obj)


def build(got, lean, libs, stage, texts, deps, jobs, given):
    """Reproduce the statement verifier's --map build in an inspectable stage."""
    remaining = {n: t for n, t in texts.items() if n not in given}
    local = {n: [m for m in deps[n] if m in remaining] for n in remaining}
    count = got.compile_all(lean, libs, stage, remaining, local, jobs)
    ensure(count == len(remaining), "incomplete build")
    print(f"PASS {count} project modules built with --trust=0.", flush=True)


def requested(statement, more_names):
    names = ["LatticeGap." + n for n in statement.THEOREMS]
    names.extend(n if n.startswith("LatticeGap.") else "LatticeMap." + n for n in statement.MAP)
    names.extend(more_names)
    return names


def axiom_check(statement, got, lean, libs, stage, files, names, keep, jobs):
    """Check the full statement and map name lists and every additional report."""
    text = "".join(f"import {n}\n" for n in files if not n.startswith(("XuGap.", "CommonRing.")))
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")
    # The commands are independent. Shards import the same verified
    # files and every name occurs in exactly one shard.
    def reports(shard):
        with tempfile.TemporaryDirectory() as tmp:
            program = text + "".join(f"#print axioms {n}\n" for n in shard)
            (Path(tmp) / "Axioms.lean").write_text(program)
            code, log = got.run([lean, "-j1", "--trust=0", "Axioms.lean"], tmp, env)
        ensure(code == 0, log[-3000:])
        return log

    workers = min(jobs, len(names))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        out = "\n".join(pool.map(reports, (names[i::workers] for i in range(workers))))
    if keep:
        (stage / "axioms.txt").write_text(out + "\n")
    lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    ensure(len(lists) + out.count("does not depend on any axioms") == len(names), "axiom reports")
    used = {x.strip() for y in lists for x in y.split(",")}
    ensure(used <= statement.AXIOMS, f"axioms {used - statement.AXIOMS}")
    print(f"PASS {len(names)} reports. Axioms {', '.join(sorted(used))}.", flush=True)


def check_individual(out, names):
    if not names:
        return
    rows = re.findall(r"^individual report (\S+) \[([^\]]*)\]$", out, re.M)
    ensure([name for name, _ in rows] == names, "missing or reordered reports")
    used = {item.strip() for _, body in rows if body for item in body.split(",")}
    ensure(used <= {"propext", "Classical.choice", "Quot.sound"}, "shared reports contain axioms")
    print(f"PASS {len(rows)} individual reports. Axioms {', '.join(sorted(used))}.", flush=True)


def reader_process(cmd, temp, runtime, compiled):
    """The compiled raw loader can exceed the usual 8 MiB stack on Linux."""
    def start():
        return subprocess.Popen(cmd, cwd=temp, env=runtime, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)

    if not compiled:
        return start()
    import resource
    limit = resource.RLIMIT_STACK
    soft, hard = resource.getrlimit(limit)
    target = 256 * 1024 ** 2
    if soft == resource.RLIM_INFINITY or soft >= target:
        return start()
    ensure(hard == resource.RLIM_INFINITY or hard >= target, "use --run mode or raise stack limit")
    resource.setrlimit(limit, (target, hard))
    try:
        return start()
    finally:
        resource.setrlimit(limit, (soft, hard))


def replay(got, lean, libs, stage, texts, own_names, keep, deferred, individual=(), compiled=False):
    """Recompile the contract, load raw data and replay the proof plus auxiliary results."""
    program = (got.HERE / "Replay.lean").read_bytes()
    ensure(hashlib.sha256(program).hexdigest() == got.REPLAY_SHA, "unexpected replay kernel")
    header, marker, _ = program.partition(b"def main (args : List String)")
    ensure(marker, "missing main")
    tail = (HERE / "ReplayTail.lean.in").read_bytes()
    plain = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        apart = temp / "apart"
        contract = rel("SectorGap.Contract")
        obj = contract.with_suffix(".olean")
        (apart / contract).parent.mkdir(parents=True)
        (apart / contract).write_bytes(texts["SectorGap.Contract"])
        env = dict(plain, LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")
        code, out = got.run([lean, "-j1", "--trust=0", "-o", obj, contract], apart, env)
        ensure(code == 0, out[-3000:])
        ensure((apart / obj).read_bytes() == (stage / obj).read_bytes(), "contract differs")
        print("PASS contract rebuilt with identical bytes. Starting empty-kernel replay.", flush=True)
        (temp / "Replay.lean").write_bytes(header + tail)
        (temp / "modules.txt").write_text("".join(n + "\n" for n in sorted(texts)))
        (temp / "checks.txt").write_text("".join(n + "\n" for n in sorted(own_names)))
        (temp / "folded.txt").write_text("".join(n + "\n" for n in deferred))
        (temp / "individual.txt").write_text("".join(n + "\n" for n in individual))
        driver = [lean, "--run", "Replay.lean"]
        lib = lean.parents[1] / "lib/lean"
        runtime = dict(plain, LEAN_ABORT_ON_PANIC="1")
        if compiled:
            for args in ([lean, "-j1", "--trust=0", "-c", "Replay.c", "Replay.lean"],
                         [lean.with_name("leanc"), "-leanshared", "-O1", "-o", "Replay", "Replay.c",
                          "-Wl,-lleanshared"]):
                code, log = got.run(args, temp, runtime)
                ensure(code == 0, log[-3000:])
            driver = [temp / "Replay"]
            runtime["LD_LIBRARY_PATH"] = str(lib)
        cmd = [*driver, stage, apart, "modules.txt", "checks.txt", "folded.txt", "individual.txt", lib, *libs]
        lines = []
        with reader_process(cmd, temp, runtime, compiled) as proc:
            for line in proc.stdout:
                print(line, end="", flush=True)
                lines.append(line)
            code = proc.wait()
        out = "".join(lines)
    if keep:
        (stage / "replay.txt").write_text(out + "\n")
    check_individual(out, individual)
    ensure(not deferred or f"aggregate reports: {len(deferred)} named constants," in out, "aggregate axiom reports")
    ensure(code == 0 and "\nreplay: the kernel accepts SectorGap.conditional : SectorGap.Claim," in out,
           "application kernel replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--sources-only", action="store_true")
    group.add_argument("--fresh", action="store_true")
    group.add_argument("--objects", type=Path, help="pinned GoT verifier output")
    group.add_argument("--replay-only", type=Path, help="earlier output of this application")
    parser.add_argument("--out", type=Path, help="keep build in this new directory")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compact", action="store_true",
                        help="use grouped dependencies with a reduced Mathlib import")
    parser.add_argument("--shared-reports", action="store_true",
                        help="compute individual axiom reports by shared graph traversal")
    parser.add_argument("--compiled-reader", action="store_true",
                        help="compile the Lean reader on Linux before replay")
    args = parser.parse_args()
    ensure(not (args.compact and args.objects), "a grouped build needs its own project objects")
    ensure(args.jobs > 0, "nonpositive worker count")
    ensure(not args.out or args.fresh or args.objects, "use --out with --fresh or --objects")
    sys.dont_write_bytecode = True
    with tempfile.TemporaryDirectory() as tmp:
        h1, base = Path(tmp) / "h1", Path(tmp) / "base"
        stage(h1, base, VREF)
        got = module("historical", h1 / GOT / "verify.py")
        statement = module("statement", base / ST / "verify.py")
        terminal_source(h1)
        independent_source()
        own = new_files(got)
        extra = more(base, own)
        registered_files(h1, got, extra[0])
        supply_files(base, extra[0])
        e4_files(base, got, extra[0])
        files = original_files(base, extra[0])
        ensure(all(p.is_file() for p in files.values()), "missing application source")
        texts, deps = check_graph(got, files)
        deferred = []
        if args.compact:
            compact = module("compact_inputs", HERE / "compact.py")
            deferred = compact.deferred(texts)
            print(f"Aggregate axiom list has {len(deferred)} named constants.", flush=True)
            texts, deps, rename = compact.compact(texts)
            files = dict.fromkeys(rename(n) for n in files)
        for test in ("check_four_point.py", "check_collision.py", "check_price.py",
                     "check_free.py", "check_moments.py", "check_paired.py", "check_axis.py"):
            subprocess.run([sys.executable, "-I", "-B", "-W", "error", HERE / test], check=True)
        if args.sources_only:
            print("PASS pinned inputs and finite checks. No Lean compilation.")
            return
        lean = got.compiler(args.lean)
        libs = compact.libraries(got, texts) if args.compact else got.libraries([])
        for folder in libs:
            for prefix in {x.split(".")[0] for x in texts}:
                ensure(not (folder / prefix).exists() and not (folder / (prefix + ".olean")).exists(),
                       f"project files in library {folder}: {prefix}")
        dest = (args.replay_only or args.out or Path(tmp) / "work").resolve()
        if args.replay_only:
            given_objects(dest, dest, texts)
            print("Using previously compiled project objects for replay.", flush=True)
        else:
            dest.mkdir()
            given = {}
            if args.objects:
                given = {n: t for n, t in texts.items() if n not in files}
                given_objects(args.objects.resolve(), dest, given)
                print(f"Using {len(given)} previously compiled GoT objects.", flush=True)
            build(got, lean, libs, dest, texts, deps, args.jobs, given)
        names = requested(statement, extra[1])
        if not args.shared_reports:
            axiom_check(statement, got, lean, libs, dest, files, names, args.out, args.jobs)
        replay(got, lean, libs, dest, texts, own[1], args.out, deferred,
               names if args.shared_reports else (), args.compiled_reader)
        print("PASS conditional application and auxiliary results. No unconditional lattice theorem.")


if __name__ == "__main__":
    main()
