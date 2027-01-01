import ChargeLimit.Results
import Lean

/-! Acceptance checks for this package. Audit the definitions on the
input side separately from the proof that relates them to the target. -/
open Lean Elab Command
open ChargeLimit.Physical

#check Cells.charge_criterion
#check CoreDomain.criterion
#check spin_law
#check CoreDomain.core_iff
#check construction_iff
#check closed_adjoint
#check real_supercharges
#check TestFamily.all_tests
#check TestFamily.counted_construction_iff
#check countable_reduction
#check TestFamily.determining
#check TestFamily.batch_construction_iff
#check Cells.energy_criterion
#check Cells.vacuum_response
#check Cells.one_entry
#check forced_normalization
#check normalization_unique
#check CompactVectors.supercharge_core
#check CompactVectors.momentum_graph
#check CompactVectors.mixed
#check CompactVectors.Localized.act
#check closed_covariance
#check TestFamily.determining_scalar
#check TestFamily.approximate_iff
#check TestFamily.mean_construction_iff
#check scalar_batches
#check ChargeLimit.Physical.prior_iff
#check ChargeLimit.Ordered.reconstruct_iff
#check ChargeLimit.Ordered.Equivalent.charge
#check ChargeLimit.Ordered.Equivalent.charge_star
#check ChargeLimit.Ordered.RunningData
#check ChargeLimit.Ordered.interacting_iff_two
#check ChargeLimit.Ordered.fixed_witness
#check ChargeLimit.Ordered.LogSample.running
#check ChargeLimit.Ordered.running_reduction
#check ChargeLimit.Ordered.SignedLimits.finite_construction
#check ChargeLimit.Ordered.finite_law
#check ChargeLimit.Ordered.class_mass
#check ChargeLimit.GNS.Dominates.spectrum
#check ChargeLimit.GNS.WordMean.energy_iff
#check ChargeLimit.GNS.CompactMean.fixed
#check ChargeLimit.Ordered.dominated_law
#check ChargeLimit.Ordered.SignedLimits.rank_construction
#check ChargeLimit.Tubes.moment_kernel
#check ChargeLimit.Tubes.integrate_waves
#check ChargeLimit.GNS.CompactMean.rank_iff
#check ChargeLimit.Tubes.spectral_continuation
#check ChargeLimit.GNS.wightman_moments_iff
#check ChargeLimit.Ordered.moment_criterion
#check ChargeLimit.Ordered.moment_reduction
#check ChargeLimit.GNS.sector_split
#check ChargeLimit.GNS.SpectralMoments.split
#check ChargeLimit.GNS.split_iff
#check ChargeLimit.Ordered.AggregateLimit.atomic
#check ChargeLimit.Ordered.aggregate_iff
#check ChargeLimit.Ordered.aggregate_construction
#check ChargeLimit.Ordered.aggregate_reproduction
#check ChargeLimit.Tubes.ordered_limit
#check ChargeLimit.Ordered.WightmanData.reflection_bound
#check ChargeLimit.Ordered.WightmanData.euclidean_diagonal
#check ChargeLimit.Ordered.SignedLimits.estimate_sample
#check ChargeLimit.Ordered.SignedLimits.construct_euclidean
#check ChargeLimit.Ordered.separated_construction
#check ChargeLimit.Ordered.separated_suffices
#check ChargeLimit.Free.block_kernel
#check ChargeLimit.Free.same_vanish
#check ChargeLimit.Free.propagator_det
#check ChargeLimit.Free.wickPf_eq
#check ChargeLimit.Free.pair_pfaffian
#check ChargeLimit.Free.four_pfaffian
#check ChargeLimit.Free.pair_eq
#check ChargeLimit.Free.Probe.density_integral_pos
#check ChargeLimit.Free.Probe.mean_ne
#check ChargeLimit.Free.doubleMean_eq
#check ChargeLimit.Free.mean_dilate
#check ChargeLimit.Free.doubleMean_dilate
#check ChargeLimit.Free.Probe.cluster
#check ChargeLimit.Free.sample_probe
#check ChargeLimit.Free.Comparison.of_matched
#check ChargeLimit.Free.LatticeComparison.estimates
#check ChargeLimit.Free.construct
#check ChargeLimit.Free.construct_mean
#check ChargeLimit.Ordered.Regulators.counted_iff
#check ChargeLimit.Ordered.Regulators.bounds_iff
#check ChargeLimit.Ordered.Regulators.SampleBounds.extract
#check ChargeLimit.Ordered.LocalFamily.samples_iff
#check ChargeLimit.Ordered.counted_signed_iff
#check ChargeLimit.Ordered.sampled_criterion
#check ChargeLimit.Free.construct_samples
#check ChargeLimit.Free.construct_subsequence
#check ChargeLimit.Finite.always_normalized
#check ChargeLimit.Finite.normalized_empty
#check ChargeLimit.Finite.odd_vanishes
#check ChargeLimit.Finite.Parts.collapse
#check ChargeLimit.Finite.average_word
#check ChargeLimit.Finite.fiber_word
#check ChargeLimit.Finite.Axial.symmetry
#check ChargeLimit.Finite.lattice_selection
#check ChargeLimit.Finite.Protected.odd_moment
#check ChargeLimit.Finite.Protected.odd_mean
#check ChargeLimit.Finite.protected_sequence
#check ChargeLimit.GNS.Split.frame_iff
#check ChargeLimit.GNS.Split.even_common
#check ChargeLimit.GNS.Split.dichotomy
#check ChargeLimit.GNS.AxialFrame.rank_two
#check ChargeLimit.GNS.axial_rank_iff
#check ChargeLimit.GNS.axial_projection_iff
#check ChargeLimit.Ordered.AxialLimit.construct
#check ChargeLimit.Ordered.pair_criterion
#check ChargeLimit.Ordered.WightmanData.remote_cluster
#check ChargeLimit.Ordered.SignedLimits.remote
#check ChargeLimit.Ordered.SignedLimits.long_pair
#check ChargeLimit.Ordered.AggregateLimit.remote
#check ChargeLimit.Ordered.LongPair.two
#check ChargeLimit.Ordered.two_scales_suffice
#check ChargeLimit.Ordered.two_scales_free
#check ChargeLimit.Vacua.Image.compressed
#check ChargeLimit.Vacua.projection_cost
#check ChargeLimit.Vacua.odd_parallel
#check ChargeLimit.GNS.AxialSpan.pair
#check ChargeLimit.GNS.AxialSpan.rank_two
#check ChargeLimit.GNS.axial_span_iff
#check ChargeLimit.Ordered.one_pair_suffices
#check ChargeLimit.Vacua.rows_iff
#check ChargeLimit.Vacua.family_iff
#check ChargeLimit.Vacua.scalars_iff
#check ChargeLimit.Vacua.Family.commute
#check ChargeLimit.Spectral.Joint.integral
#check ChargeLimit.Vacua.Family.mean
#check ChargeLimit.Vacua.Family.second
#check ChargeLimit.GNS.WordMean.sharp
#check ChargeLimit.GNS.WordMean.pure
#check ChargeLimit.GNS.SpectralMoments.disintegrate
#check ChargeLimit.Ordered.vector_form
#check ChargeLimit.GNS.WordMean.local_mean
#check ChargeLimit.GNS.WordMean.spectral
#check ChargeLimit.GNS.WordMean.fixed
#check ChargeLimit.GNS.WordMean.vanishes
#check ChargeLimit.GNS.WordMean.bounds
#check ChargeLimit.GNS.WordMean.shear
#check ChargeLimit.GNS.compact_law_iff
#check ChargeLimit.GNS.bounded_law_iff
#check ChargeLimit.Tubes.wick_test
#check ChargeLimit.GNS.WordMean.joint
#check ChargeLimit.GNS.WordMean.euclidean
#check ChargeLimit.Ordered.MeasuredData.word
#check ChargeLimit.Ordered.signed_mean_iff
#check ChargeLimit.Ordered.bounded_limit_iff
#check ChargeLimit.Ordered.bounded_reproduction
#check ChargeLimit.Ordered.Matches.common
#check ChargeLimit.Ordered.SignedLimits.mean_construction
#check ChargeLimit.Ordered.AggregateLimit.bounded
#check ChargeLimit.Ordered.BoundedLimit.euclidean
#check ChargeLimit.Ordered.BoundedLimit.pair
#check ChargeLimit.Ordered.BoundedConstruction.construct
#check ChargeLimit.Free.construct_bounded
#check ChargeLimit.Free.bounded_subsequence
#check ChargeLimit.Vacua.defined_iff
#check ChargeLimit.Vacua.bounds_of_domain
#check ChargeLimit.Vacua.regular_iff
#check ChargeLimit.Physical.Unseparated.spectral
#check ChargeLimit.Physical.Unseparated.table
#check ChargeLimit.Physical.Unseparated.tests
#check ChargeLimit.GNS.WordMean.part_vector
#check ChargeLimit.Vacua.Family.preserves
#check ChargeLimit.GNS.WordMean.analytic
#check ChargeLimit.Vacua.Family.uniform_tube
#check ChargeLimit.Physical.Unseparated.resolve
#check ChargeLimit.Physical.Unseparated.resolve_smooth
#check ChargeLimit.Physical.insertion_iff
#check ChargeLimit.Physical.Moment.Represents.charges
#check ChargeLimit.Physical.Moment.Aggregate.charges_iff
#check ChargeLimit.Physical.OperatorLaw.charges_iff
#check ChargeLimit.Physical.OperatorLaw.restriction_iff
#check ChargeLimit.Physical.OperatorLaw.descend
#check ChargeLimit.Physical.OperatorLaw.physical
#check ChargeLimit.Physical.Unseparated.construct
#check ChargeLimit.GNS.Ward.criterion
#check ChargeLimit.GNS.Ward.Tests.spectral
#check ChargeLimit.GNS.Ward.counted_iff
#check ChargeLimit.GNS.WordMean.ward_iff
#check ChargeLimit.Ordered.ward_table
#check ChargeLimit.Ordered.ward_law_iff
#check ChargeLimit.Ordered.ward_limit_iff
#check ChargeLimit.Ordered.WardLimit.separated
#check ChargeLimit.Ordered.WardLimit.construct
#check ChargeLimit.Wedge.transform_support
#check ChargeLimit.Wedge.amplitude_boundary
#check ChargeLimit.Wedge.turn_value
#check ChargeLimit.Wedge.edge_swap
#check ChargeLimit.Wedge.turn_constant
#check ChargeLimit.Wedge.unique
#check ChargeLimit.Wedge.amplitude_injective
#check ChargeLimit.Wedge.boost_fixed
#check ChargeLimit.Wedge.scalars
#check ChargeLimit.Wedge.regular
#check ChargeLimit.GNS.SpectralMoments.shear
#check ChargeLimit.Reconstruction.controlled_iff
#check ChargeLimit.Reconstruction.sample_iff
#check ChargeLimit.Reconstruction.Realizes.unique
#check ChargeLimit.Reconstruction.Realizes.momentum
#check ChargeLimit.Reconstruction.envelope_iff
#check ChargeLimit.Reconstruction.Envelope.regular
#check ChargeLimit.Reconstruction.envelope_of_spectral
#check ChargeLimit.Reconstruction.patch_zero
#check ChargeLimit.Reconstruction.local_recovery
#check ChargeLimit.Reconstruction.asymptotic_iff
#check ChargeLimit.Reconstruction.Asymptotic.extract
#check ChargeLimit.Reconstruction.sparse_iff
#check ChargeLimit.Reconstruction.control_cofinal
#check ChargeLimit.Reconstruction.Checks.extension
#check ChargeLimit.Reconstruction.counted_bounds_iff
#check ChargeLimit.Reconstruction.CountedBounds.extract
#check ChargeLimit.Reconstruction.sampled_iff
#check ChargeLimit.Reconstruction.Patch.formula
#check ChargeLimit.Reconstruction.Patch.determines
#check ChargeLimit.Reconstruction.Sampled.decoded_eq
#check ChargeLimit.Reconstruction.sampled_bounded
#check ChargeLimit.Reconstruction.charged_law_iff
#check ChargeLimit.Reconstruction.Charges.construct
#check ChargeLimit.Reconstruction.Sampled.construct
#check ChargeLimit.Reconstruction.CountedBounds.construct
#check ChargeLimit.Finite.fieldStrength_reverse
#check ChargeLimit.Finite.lattice_reverse
#check ChargeLimit.Finite.lattice_diagonal
#check ChargeLimit.Coordinates.card_label
#check ChargeLimit.Coordinates.contract_expand
#check ChargeLimit.Coordinates.mixed_contract
#check ChargeLimit.Coordinates.independent_exact
#check ChargeLimit.Coordinates.correlation_contract
#check ChargeLimit.Reconstruction.moment_relation
#check ChargeLimit.Coordinates.schwinger_reduction
#check ChargeLimit.Coordinates.Independent.signed
#check ChargeLimit.Coordinates.independent_criterion
#check ChargeLimit.Coordinates.nested_of_limits
#check ChargeLimit.Coordinates.diagonal
#check ChargeLimit.Coordinates.Grid.select
#check ChargeLimit.Coordinates.Grid.FixedPeriods.signed
#check ChargeLimit.Coordinates.Grid.Selected.aggregate
#check ChargeLimit.Coordinates.Grid.FixedPeriods.construct
#check ChargeLimit.Coordinates.Grid.FixedPeriods.charged
#check ChargeLimit.Reflection.AnalyticKernel.positive
#check ChargeLimit.Reflection.ReflectionPositive.compact
#check ChargeLimit.Reflection.ReflectionPositive.boundary
#check ChargeLimit.GNS.MomentumCuts.spectrum
#check ChargeLimit.GNS.LocalMoments.spectral_iff
#check ChargeLimit.Reconstruction.Envelope.spectral
#check ChargeLimit.Reflection.reflection_iff
#check ChargeLimit.Reflection.lattice_positive_iff
#check ChargeLimit.Physical.Frames.conjugation_covariance
#check ChargeLimit.GNS.Positive.invariant_iff
#check ChargeLimit.Reconstruction.Envelope.translations
#check ChargeLimit.Reconstruction.Envelope.invariant_iff
#check ChargeLimit.Coordinates.canonical_antisymmetric
#check ChargeLimit.Ordered.EuclideanEstimates.normalized
#check ChargeLimit.Reconstruction.scheme_checks_iff
#check ChargeLimit.Reconstruction.scheme_bounded_iff
#check ChargeLimit.Reconstruction.scheme_charged_iff
#check ChargeLimit.Reconstruction.Sampled.from_comparison
#check ChargeLimit.Rotation.FixedOrder.extend
#check ChargeLimit.Rotation.Crossed.extend
#check ChargeLimit.Rotation.Angular.boost_row
#check ChargeLimit.Rotation.Isotropic.row
#check ChargeLimit.Rotation.decompose
#check ChargeLimit.Rotation.Angular.lorentz
#check ChargeLimit.Rotation.orient
#check ChargeLimit.Tubes.Weak.edge
#check ChargeLimit.Tubes.Weak.continuation
#check ChargeLimit.Rotation.close_gap
#check ChargeLimit.Rotation.close_rest
#check ChargeLimit.Rotation.Angular.wedge
#check ChargeLimit.Rotation.Angular.exchange
#check ChargeLimit.Rotation.Angular.rows
#check ChargeLimit.Reconstruction.Sampled.rotations
#check ChargeLimit.Rotation.probes_countable
#check ChargeLimit.Rotation.chart_tests_iff
#check ChargeLimit.Rotation.ChartTests.rows
#check ChargeLimit.Rotation.recover_fixed
#check ChargeLimit.Rotation.recover_isotropic
#check ChargeLimit.Rotation.slide_integral
#check ChargeLimit.Rotation.face_exchange
#check ChargeLimit.Rotation.recover_crossed
#check ChargeLimit.Rotation.charts_iff
#check ChargeLimit.Rotation.rotation_iff
#check ChargeLimit.Reconstruction.euclidean_local_iff
#check ChargeLimit.Reconstruction.EuclideanChecks.spectral
#check ChargeLimit.Reconstruction.euclidean_bounded_iff
#check ChargeLimit.Reconstruction.euclidean_charged_iff
#check ChargeLimit.Reconstruction.Sampled.from_charts
#check ChargeLimit.Observation.selected_iff
#check ChargeLimit.Reflection.selected_grams
#check ChargeLimit.Reflection.counted_reflection_iff
#check ChargeLimit.GNS.average_project
#check ChargeLimit.GNS.LocalMoments.sweep_limits
#check ChargeLimit.GNS.LocalMoments.sweep_iff
#check ChargeLimit.GNS.LocalMoments.calibrate
#check ChargeLimit.Physical.TestFamily.transfer
#check ChargeLimit.GNS.row_countable
#check ChargeLimit.GNS.counted_vacuum_iff
#check ChargeLimit.Reconstruction.small_local_iff
#check ChargeLimit.Reconstruction.small_bounded_iff
#check ChargeLimit.Reconstruction.small_charged_iff
#check ChargeLimit.Reconstruction.SmallChecks.charged
#check ChargeLimit.Reconstruction.approx_outer
#check ChargeLimit.Reconstruction.finite_rows_iff
#check ChargeLimit.Reconstruction.raw_ward_iff
#check ChargeLimit.Reconstruction.raw_charts_iff
#check ChargeLimit.Reconstruction.RawTests.along
#check ChargeLimit.Reconstruction.raw_iff
#check ChargeLimit.Reconstruction.RawTests.extract
#check ChargeLimit.Reconstruction.RawTests.construct
#check ChargeLimit.Ordered.norming
#check ChargeLimit.Ordered.Panel.controls
#check ChargeLimit.Ordered.Panel.finite_bounds_iff
#check ChargeLimit.Feasibility.lists_iff
#check ChargeLimit.Feasibility.feasible_iff
#check ChargeLimit.Feasibility.criterion
#check ChargeLimit.Feasibility.Feasible.construct
#check ChargeLimit.Heat.Bound.transport
#check ChargeLimit.Heat.Bound.exists_boundary
#check ChargeLimit.Heat.Boundary.unique
#check ChargeLimit.Heat.Boundary.total
#check ChargeLimit.Heat.Boundary.restricted
#check ChargeLimit.Heat.Boundary.identifies
#check ChargeLimit.Heat.Bound.reconstruction
#check ChargeLimit.Heat.Boundary.realizes
#check ChargeLimit.Heat.Table.envelope
#check ChargeLimit.Heat.Table.canonical
#check ChargeLimit.Heat.Flow.displacement
#check ChargeLimit.Heat.SmearEstimate.uniform
#check ChargeLimit.Heat.SmearEstimate.point_exists
#check ChargeLimit.Heat.Smeared.local_extension
#check ChargeLimit.Heat.Smeared.estimate
#check ChargeLimit.Heat.Smeared.bound
#check ChargeLimit.Heat.Smeared.rate
#check ChargeLimit.Heat.Smeared.compatibility
#check ChargeLimit.Heat.Smeared.atPoint_split
#check ChargeLimit.Heat.Smeared.resmear
#check ChargeLimit.Heat.Smeared.atPoint_unique
#check ChargeLimit.Heat.Rows.chain_heat
#check ChargeLimit.Heat.Rows.kernel_bound
#check ChargeLimit.Heat.integral_split
#check ChargeLimit.Heat.timed_integral
#check ChargeLimit.Heat.Rows.euclidean_value
#check ChargeLimit.Heat.Rows.clock_integral
#check ChargeLimit.Heat.BoxReads.all
#check ChargeLimit.Heat.reads_iff
#check ChargeLimit.Heat.Reads.table
#check ChargeLimit.Heat.Reads.envelope
#check ChargeLimit.Heat.Reads.sampled
#check ChargeLimit.Heat.Boundary.any_edge
#check ChargeLimit.Heat.Bound.product_edge
#check ChargeLimit.Heat.Rows.regular_read
#check ChargeLimit.Heat.Rows.run_limit
#check ChargeLimit.Heat.Flow.constant
#check ChargeLimit.Heat.Reflected.regular
#check ChargeLimit.Heat.Reflected.pair_limit
#check ChargeLimit.Heat.Reflected.vector_limit
#check ChargeLimit.Heat.Reflected.gram_pair
#check ChargeLimit.Heat.Reflected.positive
#check ChargeLimit.Heat.Reflected.fixed_row
#check ChargeLimit.Heat.Reflected.translation
#check ChargeLimit.Heat.Reflected.cyclic_recovered
#check ChargeLimit.Heat.Reflected.heat_pair
#check ChargeLimit.Heat.Reflected.projection
#check ChargeLimit.Heat.Reflected.projection_cost
#check ChargeLimit.Heat.Reflected.vacuum_bounds
#check ChargeLimit.Heat.Reads.hilbert
#check ChargeLimit.Heat.Reads.normalized
#check ChargeLimit.Heat.Reads.checks
#check ChargeLimit.Heat.Reads.bounded
#check ChargeLimit.Heat.Reads.charged
#check ChargeLimit.Heat.Reads.interacting
#check ChargeLimit.Heat.Reads.construct
#check ChargeLimit.Heat.packet_zero
#check ChargeLimit.Heat.packet_cauchy
#check ChargeLimit.Heat.packet_bounded
#check ChargeLimit.Heat.products_converge
#check ChargeLimit.Heat.products_bounded
#check ChargeLimit.Heat.ProductsBounded.extract
#check ChargeLimit.Heat.chosen_countable
#check ChargeLimit.Heat.piece_bound_iff
#check ChargeLimit.Heat.piece_convergence
#check ChargeLimit.Heat.same_pieces_iff
#check ChargeLimit.Heat.all_products_iff
#check ChargeLimit.Heat.chosen_products_iff
#check ChargeLimit.Heat.ChosenProducts.all_orders
#check ChargeLimit.Heat.Reflected.ward_iff
#check ChargeLimit.Heat.AllProducts.charts_iff
#check ChargeLimit.Heat.AllProducts.construct
#check ChargeLimit.Heat.CarrierChecks.charged
#check ChargeLimit.Heat.CarrierChecks.construct
#check ChargeLimit.Heat.Forward.of_core
#check ChargeLimit.Heat.Live.allowed
#check ChargeLimit.Heat.Vanishing.realize
#check ChargeLimit.Heat.symbol_quadratic
#check ChargeLimit.Heat.Forward.analytic
#check ChargeLimit.Heat.Forward.flow
#check ChargeLimit.Heat.Forward.reflected
#check ChargeLimit.Heat.Forward.fixed_space
#check ChargeLimit.Heat.Forward.smear_rate
#check ChargeLimit.Heat.Forward.recovery
#check ChargeLimit.Heat.Forward.boundary
#check ChargeLimit.Heat.Realizes.translate
#check ChargeLimit.Heat.Realizes.joint
#check ChargeLimit.Heat.Realizes.unique
#check ChargeLimit.Heat.Realizes.forward
#check ChargeLimit.Heat.forward_iff
#check ChargeLimit.Heat.core_iff
#check ChargeLimit.Heat.Words.operator
#check ChargeLimit.Heat.Words.norm_iff
#check ChargeLimit.Heat.Model.smeared
#check ChargeLimit.Heat.Model.reflected_iff
#check ChargeLimit.Heat.Model.bound_iff
#check ChargeLimit.Heat.Model.lift_restrict
#check ChargeLimit.Heat.Model.restrict_lift
#check ChargeLimit.Heat.Nondegenerate.estimate
#check ChargeLimit.Heat.Nondegenerate.rep
#check ChargeLimit.Heat.Nondegenerate.forward
#check ChargeLimit.Heat.Nondegenerate.fixed
#check ChargeLimit.Heat.nondegenerate_iff
#check ChargeLimit.Heat.Comparisons.test_iff
#check ChargeLimit.Heat.Nondegenerate.difference
#check ChargeLimit.Heat.ScalarStep.classify
#check ChargeLimit.Heat.observations_embedding
#check ChargeLimit.Heat.Equations.continuous_read
#check ChargeLimit.Heat.ConeSymbols.differentiable
#check ChargeLimit.Heat.Equations.represents
#check ChargeLimit.Heat.Matches.unique
#check ChargeLimit.Heat.extension_iff
#check ChargeLimit.Heat.calculus_iff
#check ChargeLimit.Heat.euclidean_iff
#check ChargeLimit.Heat.Doubling.contract
#check ChargeLimit.Heat.Gram.complete
#check ChargeLimit.Heat.ShiftLaw.contract
#check ChargeLimit.Heat.ShiftLaw.recovery
#check ChargeLimit.Heat.ShiftLaw.criterion
#check ChargeLimit.Heat.Evolution.unique
#check ChargeLimit.Heat.words_iff
#check ChargeLimit.Heat.Evolution.vacuum_iff
#check ChargeLimit.Heat.WordInput.reflected
#check ChargeLimit.Heat.GramChecks.charged
#check ChargeLimit.Heat.GramChecks.construct
#check ChargeLimit.Heat.Carrier.unitary_unique
#check ChargeLimit.Heat.Evolution.intertwine
#check ChargeLimit.Heat.Generation.test_iff
#check ChargeLimit.Heat.Generation.words_iff
#check ChargeLimit.Heat.Generation.intertwine
#check ChargeLimit.Heat.Generation.vacuum_iff
#check ChargeLimit.Heat.Generation.agree_iff
#check ChargeLimit.Heat.Generation.kernel
#check ChargeLimit.Heat.WordMap.data
#check ChargeLimit.Heat.WordMap.checks
#check ChargeLimit.Heat.Comparisons.quadratic_iff
#check ChargeLimit.Heat.ShiftLaw.diagonal_iff
#check ChargeLimit.Heat.energy_secant
#check ChargeLimit.Heat.ShiftLaw.energy
#check ChargeLimit.Heat.Tangent.mixed_bound
#check ChargeLimit.Heat.Tangent.gradient
#check ChargeLimit.Heat.Tangent.spatial
#check ChargeLimit.Heat.Tangent.step
#check ChargeLimit.Heat.Evolution.first_order
#check ChargeLimit.Heat.ShiftLaw.tangent_iff
#check ChargeLimit.Heat.ShiftLaw.residual
#check ChargeLimit.Heat.Axes.direction
#check ChargeLimit.Heat.Axes.unique
#check ChargeLimit.Heat.PauliTest.step
#check ChargeLimit.Heat.ShiftLaw.pauli_iff
#check ChargeLimit.Heat.ShiftLaw.evolution_iff
#check ChargeLimit.Heat.Flux.target_test
#check ChargeLimit.Heat.Flux.positive
#check ChargeLimit.Heat.Flux.Squares.half
#check ChargeLimit.Heat.Flux.Reading.squares
#check ChargeLimit.Heat.Flux.Test.words
#check ChargeLimit.Heat.Flux.Action.Built.close
#check ChargeLimit.Heat.Flux.Coordinates.real
#check ChargeLimit.Heat.Flux.Action.exact_reading
#check ChargeLimit.Heat.Flux.Patches.words
#check ChargeLimit.Heat.Generation.pauli_iff
#check ChargeLimit.Heat.Generation.flux
#check ChargeLimit.Heat.Generation.patches
#check ChargeLimit.Selection.LogRate.positive
#check ChargeLimit.Selection.Box.balance
#check ChargeLimit.Selection.Recursion.vanishes
#check ChargeLimit.Selection.Matching.uniform
#check ChargeLimit.Selection.Matching.vanishing
#check ChargeLimit.Selection.Deficit.cutoff
#check ChargeLimit.Selection.Deficit.vanishes
#check ChargeLimit.Selection.bounded_subsequence
#check ChargeLimit.Selection.common_costs
#check ChargeLimit.Selection.Selected.energy
#check ChargeLimit.Selection.Selected.further
#check ChargeLimit.Selection.Matching.select
#check ChargeLimit.Selection.Matching.choose
#check ChargeLimit.Selection.Disk.kernel_integral
#check ChargeLimit.Selection.Disk.harmonic_bound
#check ChargeLimit.Selection.Disk.Cap.remove_cap
#check ChargeLimit.Selection.Disk.mix
#check ChargeLimit.Selection.Disk.Window.moment_bound
#check ChargeLimit.Selection.Disk.Window.exponential
#check ChargeLimit.Selection.Scalar.integrable
#check ChargeLimit.Selection.Trial.select
#check ChargeLimit.Selection.Trial.zero
#check ChargeLimit.VacuumSign.predict_bound
#check ChargeLimit.VacuumSign.midpoint_decrease
#check ChargeLimit.VacuumSign.Hankel.all_differences
#check ChargeLimit.VacuumSign.Hankel.extrapolate
#check ChargeLimit.VacuumSign.Jet.remainder
#check ChargeLimit.VacuumSign.predict_trace
#check ChargeLimit.VacuumSign.split_bound
#check ChargeLimit.VacuumSign.exponent_eq
#check ChargeLimit.VacuumSign.Balance.sign
#check ChargeLimit.VacuumSign.Balance.rate
#check ChargeLimit.VacuumSign.cut
#check ChargeLimit.VacuumSign.decay_bound
#check ChargeLimit.VacuumSign.near_bound
#check ChargeLimit.VacuumSign.diff_integral
#check ChargeLimit.VacuumSign.far_bound
#check ChargeLimit.VacuumSign.Reading.balance
#check ChargeLimit.VacuumSign.Reading.sign
#check ChargeLimit.VacuumSign.Reading.rate
#check ChargeLimit.VacuumSign.collar_smooth
#check ChargeLimit.VacuumSign.collar_compact
#check ChargeLimit.VacuumSign.collar_near
#check ChargeLimit.VacuumSign.edge_unique
#check ChargeLimit.VacuumSign.response_trace
#check ChargeLimit.VacuumSign.Shells.readout
#check ChargeLimit.VacuumSign.trace_remainder
#check ChargeLimit.VacuumSign.Tested.outward
#check ChargeLimit.VacuumSign.Tested.energy
#check ChargeLimit.VacuumSign.Tested.rate
#check ChargeLimit.VacuumSign.quadratic
#check ChargeLimit.VacuumSign.corr_scale
#check ChargeLimit.VacuumSign.Shape.window
#check ChargeLimit.VacuumSign.fixed_shape
#check ChargeLimit.VacuumSign.pair_corr
#check ChargeLimit.VacuumSign.pair_panel
#check ChargeLimit.VacuumSign.Inversion.reflected
#check ChargeLimit.VacuumSign.pulse_limit
#check ChargeLimit.VacuumSign.Smeared.hankel
#check ChargeLimit.VacuumSign.Inversion.pair_eq
#check ChargeLimit.VacuumSign.Inversion.hankel
#check ChargeLimit.VacuumSign.reflection_limit
#check ChargeLimit.VacuumSign.odd_jet
#check ChargeLimit.VacuumSign.Separated.tested
#check ChargeLimit.VacuumSign.Separated.sign
#check ChargeLimit.VacuumSign.Separated.rate
#check ChargeLimit.VacuumSign.Calibration.sign
#check ChargeLimit.VacuumSign.Calibration.zero
#check ChargeLimit.VacuumSign.Measured.sign
#check ChargeLimit.VacuumSign.Measured.decay
#check ChargeLimit.VacuumSign.diagonal_runs
#check ChargeLimit.VacuumSign.Sources.sign
#check ChargeLimit.VacuumSign.Sources.joint
#check ChargeLimit.VacuumSign.Sources.select
#check ChargeLimit.VacuumSign.Joint.resolve
#check ChargeLimit.VacuumSign.Sources.resolved
#check ChargeLimit.VacuumSign.Sources.zero
#check ChargeLimit.Flat.current_bound
#check ChargeLimit.Flat.WordKernel.extrapolate
#check ChargeLimit.Flat.WordKernel.bound
#check ChargeLimit.Flat.MatrixTest.point
#check ChargeLimit.Flat.mixed_bound
#check ChargeLimit.Flat.side_elimination
#check ChargeLimit.Flat.mixed_ward
#check ChargeLimit.Flat.ward
#check ChargeLimit.Flat.current_estimate
#check ChargeLimit.Flat.primitive_bound
#check ChargeLimit.Flat.Band.primitive
#check ChargeLimit.Flat.Annular.band
#check ChargeLimit.Flat.weight_mass
#check ChargeLimit.Flat.boundary_bound
#check ChargeLimit.Flat.scaled_gradient
#check ChargeLimit.Flat.fixed_gradient
#check ChargeLimit.Flat.Average.spread_unit
#check ChargeLimit.Flat.Average.inside
#check ChargeLimit.Flat.spread_gradient
#check ChargeLimit.Flat.TwoSided.kernel
#check ChargeLimit.Flat.TwoSided.sum_pair
#check ChargeLimit.Flat.Oriented.polarized
#check ChargeLimit.Flat.Thin.zero
#check ChargeLimit.Flat.measured
#check ChargeLimit.Flat.selected
#check ChargeLimit.Flat.complex_measured
#check ChargeLimit.Flat.WeakSlab.strong
#check ChargeLimit.Flat.TestedWord.thin
#check ChargeLimit.Flat.TestedWord.vanish
#check ChargeLimit.Flat.Components.vanish
#check ChargeLimit.Heat.Jets.Motion.sym_time
#check ChargeLimit.Heat.Jets.Motion.sym_space
#check ChargeLimit.Heat.Jets.Motion.from_flux
#check ChargeLimit.Heat.Jets.Motion.square
#check ChargeLimit.Heat.Jets.Motion.iterate
#check ChargeLimit.Heat.Jets.Motion.estimate
#check ChargeLimit.Heat.Jets.Motion.factorial
#check ChargeLimit.Heat.Jets.expansion
#check ChargeLimit.Heat.Jets.analytic
#check ChargeLimit.Heat.Jets.identity
#check ChargeLimit.Heat.Jets.Motion.right
#check ChargeLimit.Heat.Jets.Motion.left
#check ChargeLimit.Heat.Gaps.propagate
#check ChargeLimit.Heat.Gaps.middle
#check ChargeLimit.Heat.Gaps.induction
#check ChargeLimit.Heat.Gaps.Calculus.positive
#check ChargeLimit.Heat.Gaps.Insert.system
#check ChargeLimit.Heat.Gaps.System.ward
#check ChargeLimit.Heat.Gaps.System.mates
#check ChargeLimit.Heat.Gaps.System.pauli
#check ChargeLimit.Heat.Gaps.System.words
#check ChargeLimit.Heat.Gaps.recover_points
#check ChargeLimit.Heat.Gaps.recover_gaps
#check ChargeLimit.Heat.Gaps.place_line
#check ChargeLimit.Heat.Gaps.turn_det
#check ChargeLimit.Heat.Gaps.turn_norm
#check ChargeLimit.Heat.Gaps.distinct
#check ChargeLimit.Heat.Gaps.Turns.plane
#check ChargeLimit.Heat.Gaps.Vanishes.distinct
#check ChargeLimit.Heat.Gaps.Data.slice
#check ChargeLimit.Heat.Gaps.Data.laws
#check ChargeLimit.Heat.Gaps.Data.selected
#check ChargeLimit.Heat.Paired.zero
#check ChargeLimit.Heat.Paired.commutes
#check ChargeLimit.Heat.Paired.maximal
#check ChargeLimit.Heat.Paired.closed_adjoint
#check ChargeLimit.Heat.Gaps.Calculus.energy
#check ChargeLimit.Heat.Gaps.Calculus.half_order
#check ChargeLimit.Heat.Gaps.Calculus.maximal
#check ChargeLimit.Heat.Gaps.Expression.regular
#check ChargeLimit.Heat.Gaps.Expression.maximal
#check ChargeLimit.Heat.Gaps.Expression.closed_adjoint
#check ChargeLimit.Heat.Gaps.Expression.selfadjoint
#check ChargeLimit.Heat.Gaps.Expression.momentum
#check ChargeLimit.Heat.Evolution.word_derivative
#check ChargeLimit.Heat.Evolution.generator
#check ChargeLimit.Heat.Evolution.domain
#check ChargeLimit.Heat.Evolution.generator_value
#check ChargeLimit.Heat.Gaps.Expression.intersection
#check ChargeLimit.Heat.Gaps.Expression.same_closure
#check ChargeLimit.Heat.Gaps.Expression.formal
#check ChargeLimit.Heat.Gaps.Calculus.mixed
#check ChargeLimit.Heat.Gaps.Calculus.inverse
#check ChargeLimit.Heat.Evolution.smooth_iff
#check ChargeLimit.Heat.Evolution.preserves
#check ChargeLimit.Heat.Evolution.momentum
#check ChargeLimit.Heat.Gaps.Calculus.pure
#check ChargeLimit.Heat.Gaps.Calculus.polynomial_central
#check ChargeLimit.Heat.Evolution.time_graph
#check ChargeLimit.Heat.Evolution.translation_iff
#check ChargeLimit.Heat.Evolution.covariant
#check ChargeLimit.Heat.Evolution.ground
#check ChargeLimit.Heat.Evolution.kernel
#check ChargeLimit.Heat.ShiftLaw.faithful
#check ChargeLimit.Heat.ShiftLaw.one_level
#check ChargeLimit.Heat.Gaps.three_rays_iff
#check ChargeLimit.Heat.Gaps.one_ray_iff
#check ChargeLimit.Heat.Gaps.Calculus.form_domain
#check ChargeLimit.Heat.Gaps.Calculus.secant
#check ChargeLimit.Heat.Gaps.Calculus.slope
#check ChargeLimit.Heat.Gaps.Calculus.diverges
#check ChargeLimit.Heat.Evolution.form_invariant
#check ChargeLimit.Heat.Evolution.form_norm
#check ChargeLimit.Heat.Evolution.form_derivative
#check ChargeLimit.Heat.Evolution.form_mixed
#check ChargeLimit.Heat.Evolution.form_pure
#check ChargeLimit.Heat.Gaps.Expression.at_heat
#check ChargeLimit.Heat.Gaps.Expression.separated
#check ChargeLimit.Heat.Bridge.compare_iff
#check ChargeLimit.Heat.Bridge.Placement.translates
#check ChargeLimit.Heat.Bridge.Placement.momentum
#check ChargeLimit.Heat.Bridge.Placement.trace
#check ChargeLimit.Heat.Bridge.Placement.schwartz
#check ChargeLimit.Heat.Bridge.Placement.joint
#check ChargeLimit.Heat.Bridge.Placement.algebra
#check ChargeLimit.Heat.Bridge.Placement.algebra_zero
#check ChargeLimit.Heat.Bridge.Placement.charges
#check ChargeLimit.Heat.Bridge.ward
#check ChargeLimit.Heat.Bridge.complete
#check ChargeLimit.Heat.Bridge.Checks.construct
#check ChargeLimit.Heat.Bridge.probe_iff
#check ChargeLimit.Heat.Bridge.spin_iff
#check ChargeLimit.Heat.Bridge.single_ray_iff
#check ChargeLimit.Heat.Bridge.list_iff
#check ChargeLimit.Heat.Bridge.counted_iff
#check ChargeLimit.Heat.Bridge.Counted.construct
#check ChargeLimit.Heat.Period.extract
#check ChargeLimit.Heat.Period.GramTest.limit
#check ChargeLimit.Heat.Period.Panels.extract
#check ChargeLimit.Heat.Period.ReadsGram.calculus_iff
#check ChargeLimit.Heat.Period.ReadsGram.matrix
#check ChargeLimit.Heat.Period.ReadsGram.flat
#check ChargeLimit.Heat.Period.Record.result
#check ChargeLimit.Heat.Period.Bounds.extract
#check ChargeLimit.Heat.Period.Bounds.refine
#check ChargeLimit.Heat.Period.Clusters.full
#check ChargeLimit.Heat.Period.Supply.full
#check ChargeLimit.Heat.Period.Supply.synchronize
#check ChargeLimit.Heat.Period.simultaneous_ae
#check ChargeLimit.Heat.Period.simultaneous_exists
#check ChargeLimit.Coordinates.Track.threshold_iff
#check ChargeLimit.Coordinates.Track.all_periods
#check ChargeLimit.Coordinates.panel_bound
#check ChargeLimit.Heat.Mesh.track_iff
#check ChargeLimit.Heat.Mesh.tight_iff
#check ChargeLimit.Heat.Mesh.joint_iff
#check ChargeLimit.Heat.Mesh.robust_iff
#check ChargeLimit.Heat.Mesh.robust_heat_iff
#check ChargeLimit.Heat.Mesh.Signed.threshold
#check ChargeLimit.Heat.Mesh.Signed.each_period
#check ChargeLimit.Coordinates.Example.iterated
#check ChargeLimit.Coordinates.Example.finite_support
#check ChargeLimit.Coordinates.Example.unbounded
#check ChargeLimit.Coordinates.Example.impossible
#check ChargeLimit.Heat.Assembly.Ensemble.keep
#check ChargeLimit.Heat.Assembly.shared
#check ChargeLimit.Heat.Assembly.pure_iff
#check ChargeLimit.Heat.Assembly.component_iff
#check ChargeLimit.Heat.Assembly.counted
#check ChargeLimit.Heat.Assembly.ensemble
#check ChargeLimit.Heat.Assembly.Fit.retain
#check ChargeLimit.Heat.Assembly.Inputs.achieve
#check ChargeLimit.Heat.Assembly.Achieved.realized
#check ChargeLimit.Heat.Assembly.TrialChecks.realized_ae
#check ChargeLimit.Heat.Assembly.TrialChecks.realize
#check ChargeLimit.Heat.Assembly.TrialChecks.construct
#check ChargeLimit.Contact.average_fiber
#check ChargeLimit.Contact.Rule.unique
#check ChargeLimit.Contact.wick_add
#check ChargeLimit.Contact.wick_pair
#check ChargeLimit.Contact.transport
#check ChargeLimit.Contact.rotate_apply
#check ChargeLimit.Contact.rotate_four
#check ChargeLimit.Contact.anomalous
#check ChargeLimit.Contact.integral_invariant
#check ChargeLimit.Contact.complete_fold
#check ChargeLimit.Contact.words_integrable
#check ChargeLimit.Contact.ordered
#check ChargeLimit.Contact.selection
#check ChargeLimit.Contact.hierarchy_invariant
#check ChargeLimit.Contact.axial_pair
#check ChargeLimit.Contact.local_energy
#check ChargeLimit.Contact.density_continuous
#check ChargeLimit.Contact.coincident_eq
#check ChargeLimit.Contact.measured_pos
#check ChargeLimit.Contact.measured_le
#check ChargeLimit.Contact.diagonal_formula
#check ChargeLimit.Contact.literal_positive
#check ChargeLimit.Contact.distinct_extensions
#check ChargeLimit.Cubes.estimate
#check ChargeLimit.Cubes.Scaling.uniform
#check ChargeLimit.Cubes.Scaling.converges
#check ChargeLimit.Cubes.repeat_isometry
#check ChargeLimit.Cubes.restrict
#check ChargeLimit.Cubes.probe_compact
#check ChargeLimit.Cubes.probe_detects
#check ChargeLimit.Contact.measured_constant
#check ChargeLimit.Contact.homogeneous
#check ChargeLimit.Contact.scaled
#check ChargeLimit.Contact.Protected.distribution
#check ChargeLimit.Contact.Protected.detect
#check ChargeLimit.Contact.Protected.iff
#check ChargeLimit.Contact.Protected.probe_iff
#check ChargeLimit.Contact.prescribe
#check ChargeLimit.Contact.Protected.small
#check ChargeLimit.Contact.Protected.unscaled
#check ChargeLimit.Contact.Protected.realize
#check ChargeLimit.Contact.retune
#check ChargeLimit.Contact.trajectories
#check ChargeLimit.Contact.Channel.limit
#check ChargeLimit.Contact.Channel.criterion
#check ChargeLimit.Contact.obstruction
#check ChargeLimit.Cubes.Scaling.strong
#check ChargeLimit.Cubes.Scaling.along
#check ChargeLimit.Contact.delta_ne
#check ChargeLimit.Contact.Protected.strong
#check ChargeLimit.Contact.Protected.classify
#check ChargeLimit.Contact.Channel.strong
#check ChargeLimit.Cubes.slope_integral
#check ChargeLimit.Cubes.scan_integral
#check ChargeLimit.Cubes.no_tail
#check ChargeLimit.Cubes.high_order
#check ChargeLimit.Cubes.error_le
#check ChargeLimit.Cubes.Scaling.fast
#check ChargeLimit.Cubes.Scaling.compact
#check ChargeLimit.Contact.finite_part
#check ChargeLimit.Contact.classify_subtraction
#check ChargeLimit.Contact.Exact.subtracts
#check ChargeLimit.Contact.Exact.local_uniform
#check ChargeLimit.Contact.Exact.compact
#check ChargeLimit.Contact.Protected.exact
#check ChargeLimit.Contact.Channel.exact
#check ChargeLimit.Contact.Blind.seed_gap
#check ChargeLimit.Contact.Blind.shrink_gap
#check ChargeLimit.Contact.Blind.beyond
#check ChargeLimit.Contact.common_order
#check ChargeLimit.Contact.Exact.necessary
#check ChargeLimit.Contact.Exact.extract
#check ChargeLimit.Contact.Exact.finite
#check ChargeLimit.Contact.Exact.pointwise
#check ChargeLimit.Contact.Exact.strong_iff
#check ChargeLimit.Contact.Exact.cauchy_iff
#check ChargeLimit.Contact.Exact.admits
#check ChargeLimit.Contact.Exact.unbounded
#check ChargeLimit.Contact.Slow.sharp
#check ChargeLimit.Contact.moderate_of_length
#check ChargeLimit.Contact.Protected.mesh
#check ChargeLimit.Contact.Protected.engineering
#check ChargeLimit.Contact.compatible
#check ChargeLimit.Haar.put_law
#check ChargeLimit.Haar.Chart.read_law
#check ChargeLimit.Haar.Chart.joint
#check ChargeLimit.Haar.six
#check ChargeLimit.Haar.coarse_law
#check ChargeLimit.Haar.joint_law
#check ChargeLimit.Haar.retain_rebuild
#check ChargeLimit.Haar.rebuild_law
#check ChargeLimit.Haar.disintegrate
#check ChargeLimit.Haar.action_pos_iff
#check ChargeLimit.Haar.regular
#check ChargeLimit.Haar.window
#check ChargeLimit.Haar.vacuum_eq_weight
#check ChargeLimit.Haar.vacuum_free
#check ChargeLimit.Haar.numerator
#check ChargeLimit.Haar.reduced_ne
#check ChargeLimit.Haar.both_words
#check ChargeLimit.Haar.table_eq
#check ChargeLimit.Haar.transfer
#check ChargeLimit.Haar.mean_one
#check ChargeLimit.Haar.mean_positive
#check ChargeLimit.Haar.mean_sum
#check ChargeLimit.Haar.mean_mono
#check ChargeLimit.Plaquette.positive
#check ChargeLimit.Plaquette.nonsingular
#check ChargeLimit.Plaquette.full_rank
#check ChargeLimit.Plaquette.quadratic
#check ChargeLimit.Plaquette.isolate
#check ChargeLimit.Plaquette.contract
#check ChargeLimit.Plaquette.expectation_pair
#check ChargeLimit.Plaquette.strict
#check ChargeLimit.Plaquette.bounded
#check ChargeLimit.Plaquette.block_positive
#check ChargeLimit.Plaquette.constant
#check ChargeLimit.Plaquette.upper_entry
#check ChargeLimit.Plaquette.lower_entry
#check ChargeLimit.Plaquette.scaled
#check ChargeLimit.Plaquette.Chiral.expand
#check ChargeLimit.Plaquette.twoPoint_eq
#check ChargeLimit.Plaquette.twoPoint_alt
#check ChargeLimit.Plaquette.twoPoint_rank
#check ChargeLimit.Plaquette.transported_det
#check ChargeLimit.Plaquette.transported_unit
#check ChargeLimit.Plaquette.mixed_formula
#check ChargeLimit.Plaquette.Sector.exact
#check ChargeLimit.Plaquette.Sector.admits
#check ChargeLimit.Plaquette.Sector.strong_iff
#check ChargeLimit.Plaquette.Sector.unsubtracted
#check ChargeLimit.Plaquette.Sector.cauchy_iff
#check ChargeLimit.Skew.peel
#check ChargeLimit.Skew.decompose
#check ChargeLimit.Skew.congruence
#check ChargeLimit.Plaquette.synthesize
#check ChargeLimit.Plaquette.synthesize_scaled
#check ChargeLimit.Plaquette.program_iff
#check ChargeLimit.Plaquette.probe_recovers
#check ChargeLimit.Plaquette.prescribed
#check ChargeLimit.Plaquette.Achieves.sector
#check ChargeLimit.Plaquette.Achieves.samples
#check ChargeLimit.Plaquette.Achieves.active
#check ChargeLimit.Plaquette.Achieves.ordered_zero
#check ChargeLimit.Plaquette.Achieves.completed
#check ChargeLimit.Plaquette.exact_range
#check ChargeLimit.Plaquette.pointwise_range
#check ChargeLimit.Minor.compare
#check ChargeLimit.Minor.orientation
#check ChargeLimit.Minor.determinant
#check ChargeLimit.Minor.norm_sq
#check ChargeLimit.Minor.det_bound
#check ChargeLimit.Minor.vacuum_bound
#check ChargeLimit.Minor.physical
#check ChargeLimit.Minor.massless_bound
#check ChargeLimit.Minor.insert
#check ChargeLimit.Minor.replace_bound
#check ChargeLimit.Minor.fill_exact
#check ChargeLimit.Minor.fill_alt
#check ChargeLimit.Minor.fill_bound
#check ChargeLimit.Minor.word_ratio
#check ChargeLimit.Minor.word_sq
#check ChargeLimit.Minor.word_bound
#check ChargeLimit.Minor.gluinos
#check ChargeLimit.Minor.massless_words
#check ChargeLimit.Minor.unitary_words
#check ChargeLimit.Minor.hadamard
#check ChargeLimit.Minor.products
#check ChargeLimit.Minor.Cover.bound
#check ChargeLimit.Minor.bilinear_cover
#check ChargeLimit.Minor.strength_cover
#check ChargeLimit.Minor.words_cover
#check ChargeLimit.Minor.words_bound
#check ChargeLimit.Minor.pf_bound
#check ChargeLimit.Minor.comparison
#check ChargeLimit.Minor.one_le_loss
#check ChargeLimit.Minor.numerator
#check ChargeLimit.Minor.expectation_bound
#check ChargeLimit.Minor.labels_bound
#check ChargeLimit.Minor.correlation
#check ChargeLimit.Minor.uniform
#check ChargeLimit.Minor.vanishes
#check ChargeLimit.Pressure.det_exp
#check ChargeLimit.Pressure.norm_seven
#check ChargeLimit.Pressure.deficit
#check ChargeLimit.Pressure.directed_sum
#check ChargeLimit.Pressure.disjoint
#check ChargeLimit.Pressure.wilson_exact
#check ChargeLimit.Pressure.overlap_upper
#check ChargeLimit.Pressure.vacuum_decay
#check ChargeLimit.Pressure.fermionic_gap
#check ChargeLimit.Pressure.loss_lower
#check ChargeLimit.Pressure.residual_ge
#check ChargeLimit.Pressure.pure_loss
#check ChargeLimit.Pressure.superpolynomial
#check ChargeLimit.MassBound.det_mono
#check ChargeLimit.MassBound.determinant_le
#check ChargeLimit.MassBound.mass_mono
#check ChargeLimit.MassBound.scale_weight
#check ChargeLimit.MassBound.fill_weight
#check ChargeLimit.MassBound.word_weight
#check ChargeLimit.MassBound.hadamard
#check ChargeLimit.MassBound.products
#check ChargeLimit.MassBound.physical_gram
#check ChargeLimit.MassBound.physical_weight
#check ChargeLimit.MassBound.vacuum_mono
#check ChargeLimit.MassBound.compare_reading
#check ChargeLimit.Minor.bilinear_priced
#check ChargeLimit.Minor.strength_priced
#check ChargeLimit.MassBound.words
#check ChargeLimit.MassBound.oriented
#check ChargeLimit.MassBound.partition_continuous
#check ChargeLimit.MassBound.range_ratio
#check ChargeLimit.MassBound.interpolate
#check ChargeLimit.MassBound.numerator
#check ChargeLimit.MassBound.normalized
#check ChargeLimit.MassBound.improves
#check ChargeLimit.MassBound.labels
#check ChargeLimit.MassBound.correlation
#check ChargeLimit.MassBound.uniform
#check ChargeLimit.MassBound.vanishes
#check ChargeLimit.MassBound.spectrum
#check ChargeLimit.MassBound.weight_gap
#check ChargeLimit.MassBound.vacuum_gap
#check ChargeLimit.MassBound.partition_gap
#check ChargeLimit.MassBound.ratio_gap
#check ChargeLimit.MassBound.ratio_lower
#check ChargeLimit.MassBound.ratio_strict
#check ChargeLimit.MassBound.log_gap
#check ChargeLimit.MassBound.required_scale
#check ChargeLimit.MassBound.unique_mass
#check ChargeLimit.MassBound.slope
#check ChargeLimit.MassBound.obstruction
#check ChargeLimit.MassBound.unmixed
#check ChargeLimit.MassBound.bill_expand
#check ChargeLimit.MassBound.window_upper
#check ChargeLimit.MassBound.window_necessary
#check ChargeLimit.MassBound.sufficient
#check ChargeLimit.MassBound.window_iff
#check ChargeLimit.Ultraviolet.witness
#check ChargeLimit.Ultraviolet.finite_read
#check ChargeLimit.Ultraviolet.scaled_read
#check ChargeLimit.Ultraviolet.signal
#check ChargeLimit.Ultraviolet.locate
#check ChargeLimit.Ultraviolet.separated_sites
#check ChargeLimit.Ultraviolet.nested_sites
#check ChargeLimit.Ultraviolet.must_grow
#check ChargeLimit.Ultraviolet.separated_growth
#check ChargeLimit.Ultraviolet.absolute_growth
#check ChargeLimit.Ultraviolet.bare_growth
#check ChargeLimit.Ultraviolet.nested_growth
#check ChargeLimit.Ultraviolet.annulus
#check ChargeLimit.Ultraviolet.necessary
#check ChargeLimit.Ultraviolet.grid_necessary
#check ChargeLimit.Ultraviolet.power
#check ChargeLimit.Ultraviolet.from_ordered
#check ChargeLimit.Ultraviolet.estimates
#check ChargeLimit.Sector.phase_ext
#check ChargeLimit.Sector.letter
#check ChargeLimit.Sector.Homogeneous.support
#check ChargeLimit.Sector.vacuum
#check ChargeLimit.Sector.word_charge
#check ChargeLimit.Sector.expansion
#check ChargeLimit.Sector.weighted_sum
#check ChargeLimit.Sector.support
#check ChargeLimit.Sector.integrable
#check ChargeLimit.Sector.formula
#check ChargeLimit.Sector.pure
#check ChargeLimit.Sector.theta
#check ChargeLimit.Sector.vacuum_source
#check ChargeLimit.Sector.theta_vacuum
#check ChargeLimit.Sector.smear
#check ChargeLimit.Sector.ordered_theta
#check ChargeLimit.Sector.ordered_sum
#check ChargeLimit.Sector.orthogonal
#check ChargeLimit.Sector.recover
#check ChargeLimit.Sector.ordered_recover
#check ChargeLimit.Sector.outside
#check ChargeLimit.Sector.Degree.contracted
#check ChargeLimit.Sector.Degree.index_bound
#check ChargeLimit.Sector.Degree.literal
#check ChargeLimit.Sector.action_add
#check ChargeLimit.Sector.action_join
#check ChargeLimit.Sector.action_read
#check ChargeLimit.Sector.calculus_mul
#check ChargeLimit.Sector.calculus_angle
#check ChargeLimit.Sector.calculus_sector
#check ChargeLimit.Sector.calculus_read
#check ChargeLimit.Sector.measured_integrable
#check ChargeLimit.Sector.measured_eq
#check ChargeLimit.Sector.measured_theta
#check ChargeLimit.Sector.measured_sector
#check ChargeLimit.Sector.resolution
#check ChargeLimit.Sector.literal_recover
#check ChargeLimit.Sector.literal_ordered
#check ChargeLimit.Sector.literal_unweighted
#check ChargeLimit.Sector.observed_sum
#check ChargeLimit.Sector.sector_limits
#check ChargeLimit.Sector.criterion
#check ChargeLimit.Sector.uniform
#check ChargeLimit.Sector.uniform_theta
#check ChargeLimit.Sector.series_deriv
#check ChargeLimit.Sector.derivatives
#check ChargeLimit.Sector.at_zero
#check ChargeLimit.Sector.measured_zero
#check ChargeLimit.Sector.short_orthogonal
#check ChargeLimit.Sector.short_recover
#check ChargeLimit.Sector.short_le
#check ChargeLimit.Sector.compressed
#check ChargeLimit.Sector.same_recovery
#check ChargeLimit.Sector.eigenvector
#check ChargeLimit.Sector.lagrange_pick
#check ChargeLimit.Sector.matrix_action
#check ChargeLimit.Sector.matrix_recovery
#check ChargeLimit.Sector.stable_of_respects
#check ChargeLimit.Sector.Stable.limit
#check ChargeLimit.Sector.Stable.samples
#check ChargeLimit.Sector.Stable.agrees
#check ChargeLimit.Sector.Stable.response_limit
#check ChargeLimit.Sector.Stable.unit
#check ChargeLimit.Sector.Stable.action
#check ChargeLimit.Sector.Stable.eigen
#check ChargeLimit.Sector.sharp_support
#check ChargeLimit.Sector.low
#check ChargeLimit.Sector.strength_pair
#check ChargeLimit.Sector.Respects.ordered
#check ChargeLimit.Sector.pure_limit
#check ChargeLimit.LatticeWard.variation_sum
#check ChargeLimit.LatticeWard.strength
#check ChargeLimit.LatticeWard.one_site
#check ChargeLimit.LatticeWard.product
#check ChargeLimit.LatticeWard.away
#check ChargeLimit.LatticeWard.marked_tame
#check ChargeLimit.LatticeWard.contact_sum
#check ChargeLimit.LatticeWard.profile_contacts
#check ChargeLimit.LatticeWard.change
#check ChargeLimit.LatticeWard.response_identity
#check ChargeLimit.LatticeWard.balance
#check ChargeLimit.LatticeWard.summation
#check ChargeLimit.LatticeWard.ward
#check ChargeLimit.LatticeWard.constant
#check ChargeLimit.LatticeWard.disjoint
#check ChargeLimit.LatticeWard.probe_zero
#check ChargeLimit.LatticeWard.pair_coupled
#check ChargeLimit.LatticeWard.flux_jump
#check ChargeLimit.LatticeWard.joint
#check ChargeLimit.LatticeWard.common_panel
#check ChargeLimit.LatticeWard.small_shift
#check ChargeLimit.LatticeWard.secant_limit
#check ChargeLimit.LatticeWard.moving_error
#check ChargeLimit.LatticeWard.moving
#check ChargeLimit.LatticeWard.sample_shift
#check ChargeLimit.LatticeWard.edge_limit
#check ChargeLimit.LatticeWard.breaking_limit
#check ChargeLimit.LatticeWard.breaking_iff
#check ChargeLimit.LatticeWard.at_order
#check ChargeLimit.LatticeWard.diff_box
#check ChargeLimit.LatticeWard.derivative_probe
#check ChargeLimit.LatticeWard.sample_diff
#check ChargeLimit.LatticeWard.response_node
#check ChargeLimit.LatticeWard.at_height
#check ChargeLimit.LatticeWard.gradient
#check ChargeLimit.LatticeWard.boundary
#check ChargeLimit.LatticeWard.wick_current
#check ChargeLimit.LatticeWard.recover_height
#check ChargeLimit.LatticeWard.height_limit
#check ChargeLimit.LatticeWard.amplitude_eq
#check ChargeLimit.LatticeWard.pairing_eq
#check ChargeLimit.LatticeWard.square_eq
#check ChargeLimit.LatticeWard.square_norm
#check ChargeLimit.LatticeWard.detect
#check ChargeLimit.LatticeWard.character
#check ChargeLimit.LatticeWard.square_agrees
#check ChargeLimit.LatticeWard.original_iff
#check ChargeLimit.LatticeWard.from_original
#check ChargeLimit.LatticeWard.phase_translate
#check ChargeLimit.LatticeWard.differentiated_wave
#check ChargeLimit.LatticeWard.wave_derivative
#check ChargeLimit.LatticeWard.shifted_derivative
#check ChargeLimit.LatticeWard.centered
#check ChargeLimit.LatticeWard.wave_across
#check ChargeLimit.LatticeWard.mixed_limit
#check ChargeLimit.LatticeWard.mixed_zero
#check ChargeLimit.LatticeWard.score_limit
#check ChargeLimit.LatticeWard.score_nonneg
#check ChargeLimit.LatticeWard.reflection_inequality
#check ChargeLimit.LatticeWard.splitProbe
#check ChargeLimit.LatticeWard.score_mean
#check ChargeLimit.LatticeWard.no_cancellation
#check ChargeLimit.LatticeWard.mean_nonneg
#check ChargeLimit.LatticeWard.reflected
#check ChargeLimit.LatticeWard.reflected_mean
#check ChargeLimit.LatticeWard.signal_limit
#check ChargeLimit.LatticeWard.test_one
#check ChargeLimit.LatticeWard.test_iff
#check ChargeLimit.LatticeWard.aggregate_law
#check ChargeLimit.LatticeWard.promote
#check ChargeLimit.LatticeWard.word_test
#check ChargeLimit.LatticeWard.lift_residual
#check ChargeLimit.LatticeWard.heat_iff
#check ChargeLimit.LatticeWard.empty_mean
#check ChargeLimit.LatticeWard.singles
#check ChargeLimit.LatticeWard.unit_all
#check ChargeLimit.LatticeWard.quiet_iff
#check ChargeLimit.LatticeWard.first_iff
#check ChargeLimit.Heat.Assembly.microscopic_iff
#check ChargeLimit.Heat.Assembly.Microscopic.any_curve
#check ChargeLimit.Heat.Assembly.micro_iff
#check ChargeLimit.Heat.Assembly.MicroTrials.realized_ae
#check ChargeLimit.Heat.Assembly.MicroTrials.construct
#check ChargeLimit.LatticeWard.joint_zero
#check ChargeLimit.LatticeWard.cut_sum
#check ChargeLimit.LatticeWard.hierarchy
#check ChargeLimit.LatticeWard.two_point_iff
#check ChargeLimit.LatticeWard.averaged_hierarchy
#check ChargeLimit.LatticeWard.averaged_iff
#check ChargeLimit.LatticeWard.original_mean
#check ChargeLimit.LatticeWard.higher
#check ChargeLimit.LatticeWard.law_iff
#check ChargeLimit.LatticeWard.all_orders
#check ChargeLimit.LatticeWard.recover
#check ChargeLimit.LatticeWard.pass
#check ChargeLimit.LatticeWard.probe_zero
#check ChargeLimit.LatticeWard.breaking_at
#check ChargeLimit.LatticeWard.divergence_at
#check ChargeLimit.Clover.four_loops
#check ChargeLimit.Clover.alternating
#check ChargeLimit.Clover.curvature_gauge
#check ChargeLimit.Clover.Axes.odd
#check ChargeLimit.Clover.Axes.pull_chain
#check ChargeLimit.Clover.Axes.strength_pull
#check ChargeLimit.Clover.Axes.fermion_pull
#check ChargeLimit.Clover.invariant
#check ChargeLimit.Clover.smooth
#check ChargeLimit.Clover.replacement
#check ChargeLimit.Clover.contacts
#check ChargeLimit.LatticeWard.Reads.stepped_limit
#check ChargeLimit.LatticeWard.measured_eq
#check ChargeLimit.LatticeWard.Calibrated.divergence
#check ChargeLimit.Ordered.sampleZero_iff
#check ChargeLimit.LatticeWard.compared_iff
#check ChargeLimit.LatticeWard.ComparePairs.test
#check ChargeLimit.LatticeWard.ComparePairs.all_orders
#check ChargeLimit.Clover.orders
#check ChargeLimit.Clover.check_iff
#check ChargeLimit.Clover.Columns.transfer
#check ChargeLimit.Heat.Assembly.CloverTrials.realized_ae
#check ChargeLimit.Heat.Assembly.CloverTrials.construct
#check ChargeLimit.Cube.Current.classify
#check ChargeLimit.Cube.unique
#check ChargeLimit.Cube.dimension
#check ChargeLimit.Cube.independent
#check ChargeLimit.Cube.project_S
#check ChargeLimit.Cube.project_T
#check ChargeLimit.Cube.project_project
#check ChargeLimit.Cube.exterior_minor
#check ChargeLimit.Cube.Rows.compress
#check ChargeLimit.Cube.unknowns
#check ChargeLimit.Cube.equations
#check ChargeLimit.Cube.nullity
#check ChargeLimit.Cube.rank
#check ChargeLimit.Cube.Equivariant.diagonal
#check ChargeLimit.Cube.actual
#check ChargeLimit.Cube.Equivariant.actual
#check ChargeLimit.Cube.Equivariant.current_eq
#check ChargeLimit.Cube.Calibration.both
#check ChargeLimit.Cube.Calibration.nonzero
#check ChargeLimit.Cube.Calibration.quiet
#check ChargeLimit.Cube.Calibration.first_iff
#check ChargeLimit.Cube.Calibration.all_orders
#check ChargeLimit.Born.slash_square
#check ChargeLimit.Born.from_potential
#check ChargeLimit.Born.harmonic
#check ChargeLimit.Born.spin_gradient
#check ChargeLimit.Born.dirac
#check ChargeLimit.Born.exterior
#check ChargeLimit.Born.curvature_sandwich
#check ChargeLimit.Born.expand_S
#check ChargeLimit.Born.expand_T
#check ChargeLimit.Born.first_div
#check ChargeLimit.Born.second_div
#check ChargeLimit.Born.Diverges.test
#check ChargeLimit.Born.size_pos
#check ChargeLimit.Born.reference
#check ChargeLimit.Born.explicit
#check ChargeLimit.Born.first_contract
#check ChargeLimit.Born.second_contract
#check ChargeLimit.Born.column_first
#check ChargeLimit.Born.column_second
#check ChargeLimit.Born.Within.bound
#check ChargeLimit.Born.Within.witness
#check ChargeLimit.Born.UV.fixed
#check ChargeLimit.Born.UV.constraint
#check ChargeLimit.Born.Witness.cancellation
#check ChargeLimit.Born.Witness.independent
#check ChargeLimit.Born.Witness.rigid
#check ChargeLimit.Born.signed_columns
#check ChargeLimit.Born.clover_columns
#check ChargeLimit.Born.Columns.bound
#check ChargeLimit.Born.Columns.limit
#check ChargeLimit.Born.Columns.selection
#check ChargeLimit.Born.Columns.all_orders
#check ChargeLimit.Born.exact_signed
#check ChargeLimit.Born.exact_clover
#check ChargeLimit.Born.compatible
#check ChargeLimit.Born.Witness.nonzero
#check ChargeLimit.Born.Witness.phase
#check ChargeLimit.Born.Phase.unique
#check ChargeLimit.Born.rotate_phase
#check ChargeLimit.Born.energy_identity
#check ChargeLimit.Born.finite_upper
#check ChargeLimit.Born.response_countable
#check ChargeLimit.Born.mean_response
#check ChargeLimit.Born.observe
#check ChargeLimit.Born.Observed.modulus
#check ChargeLimit.Born.identified
#check ChargeLimit.Born.unique_positive
#check ChargeLimit.Born.extraction
#check ChargeLimit.Born.Observed.magnitude
#check ChargeLimit.Born.Observed.leading
#check ChargeLimit.Born.reconstruct
#check ChargeLimit.Born.calibrated
#check ChargeLimit.Born.fixed_iff
#check ChargeLimit.Born.FixedTest.construct
#check ChargeLimit.Anomaly.massless
#check ChargeLimit.Anomaly.orbital
#check ChargeLimit.Anomaly.scale_equation
#check ChargeLimit.Anomaly.boost_invariant
#check ChargeLimit.Anomaly.powers
#check ChargeLimit.Anomaly.no_running
#check ChargeLimit.Anomaly.nonconservation
#check ChargeLimit.Intrinsic.sector_iff
#check ChargeLimit.Intrinsic.mean_iff
#check ChargeLimit.Intrinsic.bounded_iff
#check ChargeLimit.Intrinsic.sector_active
#check ChargeLimit.Intrinsic.active
#check ChargeLimit.Intrinsic.z_ne
#check ChargeLimit.Intrinsic.unique_phase
#check ChargeLimit.Intrinsic.normalized
#check ChargeLimit.Intrinsic.Active.born
#check ChargeLimit.Intrinsic.index_countable
#check ChargeLimit.Intrinsic.system
#check ChargeLimit.Intrinsic.good_exists
#check ChargeLimit.Intrinsic.System.invertible
#check ChargeLimit.Intrinsic.System.decode_z
#check ChargeLimit.Intrinsic.System.decode_y
#check ChargeLimit.Intrinsic.Approximates.eventually
#check ChargeLimit.Intrinsic.identify_six
#check ChargeLimit.Intrinsic.identify
#check ChargeLimit.Intrinsic.law_z
#check ChargeLimit.Intrinsic.recover
#check ChargeLimit.Intrinsic.canonical_law
#check ChargeLimit.Intrinsic.fixed_iff
#check ChargeLimit.Intrinsic.FixedLimit.construct
#check ChargeLimit.Intrinsic.criterion
#check ChargeLimit.Intrinsic.measurable
#check ChargeLimit.Intrinsic.measured_criterion
#check ChargeLimit.Intrinsic.WordTests.axioms
#check ChargeLimit.Intrinsic.word_criterion
#check ChargeLimit.Intrinsic.accessible_momentum
#check ChargeLimit.Intrinsic.accessible_test
#check ChargeLimit.Intrinsic.accessible_words
#check ChargeLimit.Intrinsic.finite_limit
#check ChargeLimit.Intrinsic.finite_six
#check ChargeLimit.Intrinsic.schedule
#check ChargeLimit.Intrinsic.subtotal_limit
#check ChargeLimit.Intrinsic.estimate_limit
#check ChargeLimit.Intrinsic.pool_limit
#check ChargeLimit.Intrinsic.estimate_signed
#check ChargeLimit.Intrinsic.shared_schedule
#check ChargeLimit.Intrinsic.estimate_canonical
#check ChargeLimit.Intrinsic.numerical_iff
#check ChargeLimit.Intrinsic.Numerical.construct
#check ChargeLimit.Intrinsic.identify_patches
#check ChargeLimit.FreeGram.axis
#check ChargeLimit.FreeGram.order
#check ChargeLimit.FreeGram.hermitian
#check ChargeLimit.FreeGram.reference
#check ChargeLimit.FreeGram.nonsingular
#check ChargeLimit.FreeGram.mirror_unit
#check ChargeLimit.FreeGram.gamma_trace
#check ChargeLimit.FreeGram.normalize
#check ChargeLimit.FreeGram.mirror_normalize
#check ChargeLimit.FreeGram.compare_eq
#check ChargeLimit.FreeGram.unnormalized_eq
#check ChargeLimit.FreeGram.swap
#check ChargeLimit.FreeGram.os_entry
#check ChargeLimit.FreeGram.os_test
#check ChargeLimit.FreeGram.bare_test
#check ChargeLimit.FreeGram.bare_unit
#check ChargeLimit.FreeGram.Within.component
#check ChargeLimit.FreeGram.reads_iff
#check ChargeLimit.FreeGram.Entries.matched
#check ChargeLimit.FreeGram.Matched.fixed
#check ChargeLimit.FreeGram.Control.columns
#check ChargeLimit.FreeGram.lower_power
#check ChargeLimit.FreeGram.upper_power
#check ChargeLimit.FreeGram.Growth.eliminate
#check ChargeLimit.FreeGram.Split.scalar
#check ChargeLimit.FreeGram.step25
#check ChargeLimit.FreeGram.calibrated
#check ChargeLimit.FreeGram.threshold
#check ChargeLimit.Channel.low_dim
#check ChargeLimit.Channel.Lowest.wrong
#check ChargeLimit.Channel.opposite
#check ChargeLimit.Channel.ordered_products
#check ChargeLimit.Channel.annihilator
#check ChargeLimit.Channel.weak_iff
#check ChargeLimit.Channel.Weak.unique
#check ChargeLimit.Channel.cubic_zero
#check ChargeLimit.Channel.Color.single_zero
#check ChargeLimit.Channel.Color.invariant₂_iff
#check ChargeLimit.Channel.Color.Invariant₃.swap₁
#check ChargeLimit.Channel.Color.Invariant₃.swap₂
#check ChargeLimit.Channel.Color.colored_zero
#check ChargeLimit.Channel.closed_dim
#check ChargeLimit.Channel.jet_dim
#check ChargeLimit.Channel.readings
#check ChargeLimit.Channel.five
#check ChargeLimit.Channel.curl_primitive
#check ChargeLimit.Channel.hessian_iff
#check ChargeLimit.Channel.realize
#check ChargeLimit.Channel.detect
#check ChargeLimit.Channel.unique_stencil
#check ChargeLimit.Channel.product_jet
#check ChargeLimit.Channel.hasReadings_iff
#check ChargeLimit.Channel.unique_bare
#check ChargeLimit.Channel.fermion_matrix
#check ChargeLimit.Channel.gauge_matrix
#check ChargeLimit.Channel.dirac
#check ChargeLimit.Channel.maxwell
#check ChargeLimit.Channel.bare_injective
#check ChargeLimit.Channel.physical
#check ChargeLimit.Channel.centered_exact
#check ChargeLimit.Channel.profile_cost
#check ChargeLimit.Channel.error_bound
#check ChargeLimit.Transport.schedule_ratio
#check ChargeLimit.Transport.Ratio.fine
#check ChargeLimit.Transport.Near.lower
#check ChargeLimit.Transport.Near.inverse
#check ChargeLimit.Transport.Step.near
#check ChargeLimit.Transport.Estimates.sections
#check ChargeLimit.Transport.Estimates.transport
#check ChargeLimit.Transport.Estimates.inverse_product
#check ChargeLimit.Transport.Tower.formula
#check ChargeLimit.Transport.Estimates.decompose
#check ChargeLimit.Transport.Estimates.cancel
#check ChargeLimit.Transport.Estimates.step_bound
#check ChargeLimit.Transport.Estimates.high_leak
#check ChargeLimit.Transport.Estimates.charge_bound
#check ChargeLimit.Transport.Estimates.remove_bound
#check ChargeLimit.Transport.Estimates.absolute
#check ChargeLimit.Transport.Estimates.schedule
#check ChargeLimit.Transport.Close.unique_unit
#check ChargeLimit.Transport.Close.cancel
#check ChargeLimit.Transport.Close.coefficient
#check ChargeLimit.Transport.Run.normalized_breaking
#check ChargeLimit.Transport.Run.Valid.physical
#check ChargeLimit.Transport.Run.Valid.current
#check ChargeLimit.Transport.Schedule.q
#check ChargeLimit.Transport.Schedule.first
#check ChargeLimit.Transport.Schedule.second
#check ChargeLimit.Transport.Schedule.weight
#check ChargeLimit.Transport.Schedule.survivor
#check ChargeLimit.Transport.ordered
#check ChargeLimit.Transport.ordered_ratio
#check ChargeLimit.Transport.Current.normal_explicit
#check ChargeLimit.Transport.Budget.uniform
#check ChargeLimit.Transport.Budget.paper
#check ChargeLimit.Transport.Expanded.cost
#check ChargeLimit.Transport.Children.step
#check ChargeLimit.Mixing.determined
#check ChargeLimit.Mixing.escape_iff
#check ChargeLimit.Mixing.stable
#check ChargeLimit.Mixing.Columns.active
#check ChargeLimit.Mixing.Columns.inactive
#check ChargeLimit.Mixing.minor_criterion
#check ChargeLimit.Mixing.Columns.projective
#check ChargeLimit.Mixing.linear
#check ChargeLimit.Mixing.criterion
#check ChargeLimit.Mixing.selection
#check ChargeLimit.Mixing.dichotomy
#check ChargeLimit.Mixing.fitted_iff
#check ChargeLimit.Mixing.orders
#check ChargeLimit.Mixing.Columns.local_iff
#check ChargeLimit.Mixing.pair_criterion
#check ChargeLimit.Mixing.determinants_iff
#check ChargeLimit.Mixing.agrees
#check ChargeLimit.Mixing.second_cost
#check ChargeLimit.Screen.scalar_iff
#check ChargeLimit.Screen.sector_test
#check ChargeLimit.Screen.supported
#check ChargeLimit.Screen.same_error
#check ChargeLimit.Screen.panel_limit
#check ChargeLimit.Screen.cost_limit
#check ChargeLimit.Screen.value_local
#check ChargeLimit.Screen.recovers
#check ChargeLimit.Screen.evaluate
#check ChargeLimit.Screen.criterion
#check ChargeLimit.Screen.Pass.construct
#check ChargeLimit.Screen.Pass.full
#check ChargeLimit.Screen.independent
#check ChargeLimit.Screen.pair_iff
#check ChargeLimit.Screen.point_congr
#check ChargeLimit.Screen.exact_criterion
#check ChargeLimit.OneField.Single.words
#check ChargeLimit.OneField.Single.separating
#check ChargeLimit.OneField.prior_iff
#check ChargeLimit.OneField.rigid
#check ChargeLimit.OneField.criterion
#check ChargeLimit.OneField.NonnegativeOn.support
#check ChargeLimit.OneField.Inequalities.single
#check ChargeLimit.OneField.balance_of_tests
#check ChargeLimit.OneField.balance_congr
#check ChargeLimit.OneField.algebra_iff
#check ChargeLimit.OneField.finite_iff
#check ChargeLimit.OneField.scalar_criterion
#check ChargeLimit.OneField.common
#check ChargeLimit.OneField.budget
#check ChargeLimit.OneField.feasible
#check ChargeLimit.OneField.moving
#check ChargeLimit.OneField.Approx.energy
#check ChargeLimit.OneField.Single.silent
#check ChargeLimit.OneField.invisible
#check ChargeLimit.OneField.unbounded_iff
#check ChargeLimit.OneField.Approx.spectral
#check ChargeLimit.OneField.nonzero
#check ChargeLimit.OneField.approximate_iff
#check ChargeLimit.OneField.batch_criterion
#check ChargeLimit.OneField.law_nonzero
#check ChargeLimit.OneField.common_approx
#check ChargeLimit.OneField.search_iff
#check ChargeLimit.OneField.decision
#check ChargeLimit.OneField.Screened.construct
#check ChargeLimit.Stability.Frame.Calibrated.estimate
#check ChargeLimit.Stability.Port.stability
#check ChargeLimit.Stability.Port.phase
#check ChargeLimit.Stability.Port.no_escape
#check ChargeLimit.Stability.Port.dilation
#check ChargeLimit.Stability.Port.compact
#check ChargeLimit.Stability.Port.solution
#check ChargeLimit.Stability.visible_sector
#check ChargeLimit.Stability.exists_signal
#check ChargeLimit.Stability.law_signal
#check ChargeLimit.Stability.four_iff
#check ChargeLimit.Stability.criterion
#check ChargeLimit.Stability.decision
#check ChargeLimit.Stability.Pass.construct
#check ChargeLimit.Stability.Port.probes
#check ChargeLimit.Stability.Port.short_signal
#check ChargeLimit.Stability.grid_estimate
#check ChargeLimit.Stability.Port.mixed
#check ChargeLimit.Stability.Port.perturb
#check ChargeLimit.Stability.Port.recovery
#check ChargeLimit.Stability.signed
#check ChargeLimit.Stability.stable_measurements
#check ChargeLimit.Stability.Port.numerical
#check ChargeLimit.Stability.Port.numbers_short
#check ChargeLimit.Stability.Port.certified
#check ChargeLimit.Stability.Port.guard_iff
#check ChargeLimit.Stability.Port.compare
#check ChargeLimit.Stability.measured_criterion
#check ChargeLimit.Stability.Measured.construct
#check ChargeLimit.Equation.haar_slope
#check ChargeLimit.Equation.transport
#check ChargeLimit.Equation.oriented
#check ChargeLimit.Equation.right_slope
#check ChargeLimit.Equation.dirac_left
#check ChargeLimit.Equation.kernel_skew
#check ChargeLimit.Equation.undivided
#check ChargeLimit.Equation.force_left
#check ChargeLimit.Equation.raw_slope
#check ChargeLimit.Equation.coefficient
#check ChargeLimit.Equation.links
#check ChargeLimit.Equation.shift_rule
#check ChargeLimit.Equation.link_rule
#check ChargeLimit.Equation.square_fixed
#check ChargeLimit.Equation.incoming_null
#check ChargeLimit.Equation.link_half
#check ChargeLimit.Equation.separate
#check ChargeLimit.Equation.profile
#check ChargeLimit.Equation.change
#check ChargeLimit.Equation.reading_eq
#check ChargeLimit.Equation.limit
#check ChargeLimit.Equation.signal_eq
#check ChargeLimit.Equation.transfer
#check ChargeLimit.Equation.fitted_orders
#check ChargeLimit.Push.fill_law
#check ChargeLimit.Push.commute
#check ChargeLimit.Push.one_law
#check ChargeLimit.Push.mean_coeff
#check ChargeLimit.Push.derivative
#check ChargeLimit.Push.total
#check ChargeLimit.Push.pushdown
#check ChargeLimit.Push.product
#check ChargeLimit.Push.differentiated_action
#check ChargeLimit.Push.mass_iff
#check ChargeLimit.Push.flat
#check ChargeLimit.Push.spin_row
#check ChargeLimit.Push.gauge_row
#check ChargeLimit.Push.vacuum_ne
#check ChargeLimit.Push.equality
#check ChargeLimit.Push.differentiate
#check ChargeLimit.Push.separated
#check ChargeLimit.Push.reading_eq
#check ChargeLimit.Push.estimate_iff
#check ChargeLimit.Push.orders
#check ChargeLimit.Push.minors
#check ChargeLimit.Force.six_faces
#check ChargeLimit.Force.sine
#check ChargeLimit.Force.glaeser
#check ChargeLimit.Force.collar
#check ChargeLimit.Force.derivative
#check ChargeLimit.Force.weighted_score
#check ChargeLimit.Force.support
#check ChargeLimit.Force.square_cost
#check ChargeLimit.Force.full
#check ChargeLimit.Force.majorant
#check ChargeLimit.Force.joint
#check ChargeLimit.Force.conditional
#check ChargeLimit.Force.window
#check ChargeLimit.Force.weak_scale
#check ChargeLimit.Force.tile_injective
#check ChargeLimit.Force.action_lower
#check ChargeLimit.Force.fine_flags
#check ChargeLimit.Force.coarse_flags
#check ChargeLimit.Force.rare
#check ChargeLimit.Force.conditional_hard
#check ChargeLimit.Force.threshold_zero
#check ChargeLimit.Force.paid
#check ChargeLimit.Force.fixed_loss
#check ChargeLimit.Center.point
#check ChargeLimit.Center.nonzero
#check ChargeLimit.Center.ratio
#check ChargeLimit.Center.triple
#check ChargeLimit.Center.form_right
#check ChargeLimit.Center.internal
#check ChargeLimit.Center.full
#check ChargeLimit.Center.restricted
#check ChargeLimit.Center.ext_raw
#check ChargeLimit.Center.linear_restricted
#check ChargeLimit.Center.spin_identity
#check ChargeLimit.Center.spin_full
#check ChargeLimit.Center.hit_full
#check ChargeLimit.Center.link_full
#check ChargeLimit.Center.two_rows
#check ChargeLimit.Center.select
#check ChargeLimit.Center.read_select
#check ChargeLimit.Center.charged
#check ChargeLimit.Tail.power
#check ChargeLimit.Tail.rem_change
#check ChargeLimit.Tail.lipschitz
#check ChargeLimit.Tail.through
#check ChargeLimit.Tail.entry
#check ChargeLimit.Tail.hop_bound
#check ChargeLimit.Tail.velocity
#check ChargeLimit.Tail.poly_fixed
#check ChargeLimit.Tail.local_bound
#check ChargeLimit.Tail.endpoint
#check ChargeLimit.Tail.swap
#check ChargeLimit.Tail.rooted_bound
#check ChargeLimit.Tail.overlap_bound
#check ChargeLimit.Tail.shell_card
#check ChargeLimit.Tail.radial
#check ChargeLimit.Tail.sum_ray
#check ChargeLimit.Tail.ordinary_sum
#check ChargeLimit.Tail.derivative_sum
#check ChargeLimit.Tail.derivative_rows
#check ChargeLimit.Cross.words
#check ChargeLimit.Cross.undo_extra
#check ChargeLimit.Cross.small
#check ChargeLimit.Cross.normalized_link
#check ChargeLimit.Cross.normalized_spin
#check ChargeLimit.Cross.rows
#check ChargeLimit.Cross.charged
#check ChargeLimit.ScalarMass.Balanced.truncate
#check ChargeLimit.ScalarMass.literal
#check ChargeLimit.ScalarMass.product
#check ChargeLimit.ScalarMass.nonnegative
#check ChargeLimit.ScalarMass.measure
#check ChargeLimit.ScalarMass.mean_nonneg
#check ChargeLimit.ScalarMass.fixed
#check ChargeLimit.ScalarMass.normalized
#check ChargeLimit.ScalarMass.labels
#check ChargeLimit.Separated.rows
#check ChargeLimit.Separated.charged
#check ChargeLimit.Separated.twist
#check ChargeLimit.Separated.mixed
#check ChargeLimit.Separated.bound
#check ChargeLimit.Separated.smear_bound
#check ChargeLimit.Separated.paid
#check ChargeLimit.Separated.uniform
#check ChargeLimit.Separated.vanish
#check ChargeLimit.Separated.clover
#check ChargeLimit.Separated.comparison
#check ChargeLimit.Separated.compact
#check ChargeLimit.Separated.error
#check ChargeLimit.Separated.limit
#check ChargeLimit.Separated.test_iff
#check ChargeLimit.Separated.orders
#check ChargeLimit.Susceptibility.recurrence
#check ChargeLimit.Susceptibility.vanish
#check ChargeLimit.Susceptibility.first_mean
#check ChargeLimit.Susceptibility.third_mean
#check ChargeLimit.Susceptibility.volume
#check ChargeLimit.Susceptibility.two_point
#check ChargeLimit.Susceptibility.triangle
#check ChargeLimit.Susceptibility.even_iff
#check ChargeLimit.Susceptibility.identity
#check ChargeLimit.Susceptibility.test_iff
#check ChargeLimit.Susceptibility.compare
#check ChargeLimit.Susceptibility.orders
#check ChargeLimit.Neutral.separate
#check ChargeLimit.Neutral.degree_zero
#check ChargeLimit.Neutral.retained
#check ChargeLimit.Neutral.filtered
#check ChargeLimit.Neutral.between
#check ChargeLimit.Neutral.measurement
#check ChargeLimit.Neutral.normalized
#check ChargeLimit.Neutral.degrees
#check ChargeLimit.Neutral.rows
#check ChargeLimit.Neutral.selected
#check ChargeLimit.Neutral.quadratic
#check ChargeLimit.Neutral.extensive
#check ChargeLimit.Neutral.equivalent
#check ChargeLimit.Neutral.uniform
#check ChargeLimit.Neutral.paid
#check ChargeLimit.Neutral.relative
#check ChargeLimit.Neutral.joint
#check ChargeLimit.Neutral.compare
#check ChargeLimit.Neutral.orders
#check ChargeLimit.Jacobi.columns
#check ChargeLimit.Jacobi.word_bound
#check ChargeLimit.Jacobi.test
#check ChargeLimit.Curvature.roots
#check ChargeLimit.Curvature.physical
#check ChargeLimit.Curvature.right_inverse
#check ChargeLimit.Curvature.controlled
#check ChargeLimit.Curvature.on_vacuum
#check ChargeLimit.Curvature.zero
#check ChargeLimit.Curvature.one_pair
#check ChargeLimit.Curvature.two_pairs
#check ChargeLimit.Curvature.measure
#check ChargeLimit.Curvature.normalized
#check ChargeLimit.Curvature.fourth
#check ChargeLimit.Neutral.slow_price
#check ChargeLimit.Whitney.node_eq
#check ChargeLimit.Whitney.down_grad
#check ChargeLimit.Whitney.block
#check ChargeLimit.Whitney.halves
#check ChargeLimit.Whitney.down_up
#check ChargeLimit.Whitney.curl_up
#check ChargeLimit.Whitney.lower
#check ChargeLimit.Whitney.upper
#check ChargeLimit.Whitney.attained
#check ChargeLimit.Whitney.normal
#check ChargeLimit.Whitney.pythagoras
#check ChargeLimit.Whitney.equality
#check ChargeLimit.Whitney.bounds
#check ChargeLimit.Whitney.variance
#check ChargeLimit.Whitney.trial
#check ChargeLimit.Whitney.bridge
#check ChargeLimit.Whitney.flux_price
#check ChargeLimit.Whitney.off
#check ChargeLimit.Whitney.close
#check ChargeLimit.Whitney.kinetic
#check ChargeLimit.Whitney.flat
#check ChargeLimit.Whitney.mixed
#check ChargeLimit.Whitney.force
#check ChargeLimit.Whitney.shift_schur
#check ChargeLimit.Whitney.transfer
#check ChargeLimit.Whitney.strong
#check ChargeLimit.Whitney.principal
#check ChargeLimit.Whitney.eigen
#check ChargeLimit.Adapter.tangent
#check ChargeLimit.Adapter.outgoing
#check ChargeLimit.Adapter.incoming
#check ChargeLimit.Adapter.slope
#check ChargeLimit.Adapter.signed
#check ChargeLimit.Adapter.normalized
#check ChargeLimit.Adapter.paper
#check ChargeLimit.Adapter.coefficient
#check ChargeLimit.Adapter.witness
#check ChargeLimit.Adapter.sign
#check ChargeLimit.Adapter.spin_normalized
#check ChargeLimit.Adapter.fitted
#check ChargeLimit.Push.invariant
#check ChargeLimit.Tree.coordinates_iff
#check ChargeLimit.Tree.smooth_iff
#check ChargeLimit.Tree.realize
#check ChargeLimit.Tree.fiber
#check ChargeLimit.Tree.color
#check ChargeLimit.Tree.face
#check ChargeLimit.Tree.Tangent.cost
#check ChargeLimit.Tree.realizing
#check ChargeLimit.Tree.minimum
#check ChargeLimit.Tree.Tangent.weight
#check ChargeLimit.Tree.actual_minimum
#check ChargeLimit.Tree.eventual
#check ChargeLimit.Tree.schedule
#check ChargeLimit.Tree.Tangent.clover
#check ChargeLimit.Tree.Tangent.reference
#check ChargeLimit.Whitney.two_strips
#check ChargeLimit.Whitney.gain
#check ChargeLimit.Whitney.mode
#check ChargeLimit.Tree.quarter
#check ChargeLimit.Tree.forward_error
#check ChargeLimit.Tree.joint
#check ChargeLimit.Tree.Tangent.spin_row
#check ChargeLimit.Tree.Tangent.paper_current
#check ChargeLimit.Tree.Tangent.clover_current
#check ChargeLimit.Tree.spin_minimum
#check ChargeLimit.Tree.Tangent.weighted_optimal
#check ChargeLimit.Tree.mixed
#check ChargeLimit.Tree.pulse_tangent
#check ChargeLimit.Tree.Tangent.strike
#check ChargeLimit.Tree.Tangent.logSlope
#check ChargeLimit.Tree.Tangent.force
#check ChargeLimit.Tree.divergence
#check ChargeLimit.Tree.all_links
#check ChargeLimit.Tree.table
#check ChargeLimit.Tree.actual_force
#check ChargeLimit.Tree.bound
#check ChargeLimit.Tree.equations
#check ChargeLimit.Tree.nonvanishing
#check ChargeLimit.Tree.tree_sign
#check ChargeLimit.Dispersion.Unitary.quartic
#check ChargeLimit.Dispersion.Joint.square
#check ChargeLimit.Dispersion.Joint.action
#check ChargeLimit.Dispersion.Unitary.scalar_bound
#check ChargeLimit.Dispersion.Unitary.norm_eq
#check ChargeLimit.Dispersion.Anti.plane_action
#check ChargeLimit.Dispersion.antiperiodic
#check ChargeLimit.Dispersion.even_bound
#check ChargeLimit.Dispersion.principal
#check ChargeLimit.Dispersion.odd_centered
#check ChargeLimit.Dispersion.odd_bound
#check ChargeLimit.Dispersion.velocity
#check ChargeLimit.Dispersion.measured
#check ChargeLimit.Dispersion.discrete
#check ChargeLimit.Dispersion.channel_limit
#check ChargeLimit.Dispersion.Anti.spin
#check ChargeLimit.Dispersion.Anti.force
#check ChargeLimit.Dispersion.alternating
#check ChargeLimit.Dispersion.Anti.project
#check ChargeLimit.Dispersion.equations
#check ChargeLimit.Forest.section_exists
#check ChargeLimit.Forest.invariant
#check ChargeLimit.Forest.orbit
#check ChargeLimit.Forest.rectangle
#check ChargeLimit.Forest.Length.residual_le
#check ChargeLimit.Forest.Length.global_bound
#check ChargeLimit.Forest.Length.reduced
#check ChargeLimit.Forest.actual
#check ChargeLimit.Forest.su_section
#check ChargeLimit.Forest.fixed_wilson
#check ChargeLimit.Forest.control
#check ChargeLimit.Forest.exact_fiber
#check ChargeLimit.Forest.bounded
#check ChargeLimit.Forest.isolated
#check ChargeLimit.Forest.flat_orbit
#check ChargeLimit.Forest.relative
#check ChargeLimit.Forest.gap
#check ChargeLimit.Forest.stability
#check ChargeLimit.Forest.unique_minimum
#check ChargeLimit.Forest.excess
#check ChargeLimit.Forest.tight
#check ChargeLimit.Forest.uniform_gap
#check ChargeLimit.Forest.estimate
#check ChargeLimit.Optimum.Slope.recover
#check ChargeLimit.Optimum.compact
#check ChargeLimit.Optimum.automatic
#check ChargeLimit.Optimum.minimize
#check ChargeLimit.Optimum.maximize
#check ChargeLimit.Optimum.reserve
#check ChargeLimit.Optimum.minimizer
#check ChargeLimit.Optimum.minimum_limit
#check ChargeLimit.Optimum.approximate_minimum
#check ChargeLimit.Optimum.maximizer
#check ChargeLimit.Optimum.maximum_limit
#check ChargeLimit.Optimum.approximate_maximum
#check ChargeLimit.Optimum.exchange
#check ChargeLimit.Optimum.weighted
#check ChargeLimit.Optimum.for_cutoff
#check ChargeLimit.Optimum.response_anchored
#check ChargeLimit.Optimum.force_bound
#check ChargeLimit.Optimum.equations
#check ChargeLimit.Optimum.modes
#check ChargeLimit.Optimum.signed
#check ChargeLimit.Optimum.witnesses
#check ChargeLimit.TreeHaar.card_child
#check ChargeLimit.TreeHaar.card_free
#check ChargeLimit.TreeHaar.read_law
#check ChargeLimit.TreeHaar.joint
#check ChargeLimit.TreeHaar.fixed
#check ChargeLimit.TreeHaar.product
#check ChargeLimit.TreeHaar.read_fill
#check ChargeLimit.TreeHaar.fill_read
#check ChargeLimit.TreeHaar.conditional
#check ChargeLimit.TreeHaar.left
#check ChargeLimit.TreeHaar.right
#check ChargeLimit.TreeHaar.encode_law
#check ChargeLimit.TreeHaar.decode_law
#check ChargeLimit.TreeHaar.on_fiber
#check ChargeLimit.TreeHaar.reduced_law
#check ChargeLimit.TreeHaar.full_mean
#check ChargeLimit.TreeHaar.fixed_mean
#check ChargeLimit.TreeHaar.total
#check ChargeLimit.TreeHaar.response
#check ChargeLimit.TreeHaar.value
#check ChargeLimit.TreeHaar.gaussian
#check ChargeLimit.TreeHaar.load
#check ChargeLimit.TreeHaar.numerator
#check ChargeLimit.TreeHaar.continuous
#check ChargeLimit.TreeHaar.upper
#check ChargeLimit.TreeHaar.positive
#check ChargeLimit.TreeHaar.exists_positive
#check ChargeLimit.TreeHaar.regular
#check ChargeLimit.TreeHaar.observable
#check ChargeLimit.TreeHaar.vacuum
#check ChargeLimit.TreeHaar.nonvanishing
#check ChargeLimit.TreeHaar.commute
#check ChargeLimit.TreeHaar.act_law
#check ChargeLimit.TreeHaar.invariant
#check ChargeLimit.Laplace.tube
#check ChargeLimit.Laplace.compare
#check ChargeLimit.Laplace.mass
#check ChargeLimit.Laplace.doubling
#check ChargeLimit.Laplace.small_ball
#check ChargeLimit.Laplace.lower
#check ChargeLimit.Laplace.upper
#check ChargeLimit.Laplace.dyadic
#check ChargeLimit.Laplace.exact_density
#check ChargeLimit.Laplace.positive
#check ChargeLimit.Laplace.reserve
#check ChargeLimit.Laplace.comparison
#check ChargeLimit.Laplace.isolated
#check ChargeLimit.Laplace.global_bound
#check ChargeLimit.Laplace.moment
#check ChargeLimit.Laplace.vanish
#check ChargeLimit.Laplace.concentrate
#check ChargeLimit.Laplace.average_eq
#check ChargeLimit.Laplace.gibbs
#check ChargeLimit.Laplace.gibbs_remainder
#check ChargeLimit.Laplace.available_iff
#check ChargeLimit.Laplace.attained
#check ChargeLimit.Laplace.threshold
#check ChargeLimit.Laplace.valid
#check ChargeLimit.Laplace.near_one
#check ChargeLimit.Laplace.upper_exp
#check ChargeLimit.Laplace.lower_exp
#check ChargeLimit.Laplace.free_limit
#check ChargeLimit.Laplace.rate_eq
#check ChargeLimit.Laplace.rate_limit
#check ChargeLimit.Laplace.cold_limit
#check ChargeLimit.Laplace.inner
#check ChargeLimit.Laplace.ordered
#check ChargeLimit.Thermal.Joint.mean_limit
#check ChargeLimit.Thermal.Joint.half_zero
#check ChargeLimit.Thermal.half_scaled
#check ChargeLimit.Thermal.Phase.stationary
#check ChargeLimit.Thermal.Phase.absorb
#check ChargeLimit.Thermal.Expansion.mass_limit
#check ChargeLimit.Thermal.Expansion.error_zero
#check ChargeLimit.Thermal.Expansion.lower
#check ChargeLimit.Thermal.Expansion.upper
#check ChargeLimit.Thermal.Expansion.log_bound
#check ChargeLimit.Thermal.Expansion.negligible
#check ChargeLimit.Thermal.Expansion.convert_rate
#check ChargeLimit.Thermal.Expansion.joint
#check ChargeLimit.Thermal.Taylor.exact_eq
#check ChargeLimit.Thermal.Taylor.continuous
#check ChargeLimit.Thermal.Expansion.exact_relative
#check ChargeLimit.Thermal.Expansion.at_zero
#check ChargeLimit.Thermal.Expansion.centered
#check ChargeLimit.Thermal.Expansion.fluctuation
#check ChargeLimit.Thermal.Expansion.fluctuation_zero
#check ChargeLimit.Thermal.Expansion.coefficient_limit
#check ChargeLimit.Thermal.Expansion.small_field
#check ChargeLimit.Thermal.Expansion.reversed
#check ChargeLimit.Thermal.Expansion.agree
#check ChargeLimit.Thermal.Model.velocity
#check ChargeLimit.Thermal.Model.path_cost
#check ChargeLimit.Thermal.Model.lifted
#check ChargeLimit.Thermal.Model.smooth_path
#check ChargeLimit.Thermal.Model.coordinates
#check ChargeLimit.Thermal.Model.energy_value
#check ChargeLimit.Thermal.Model.cutoff_value
#check ChargeLimit.Thermal.Model.minimum
#check ChargeLimit.Thermal.Model.cold
#check ChargeLimit.Thermal.Model.min_rate
#check ChargeLimit.Thermal.Model.twirl
#check ChargeLimit.Thermal.Model.cancel
#check ChargeLimit.Thermal.Model.four
#check ChargeLimit.Thermal.Model.cancel_cutoff
#check ChargeLimit.Thermal.Model.cancel_action
#check ChargeLimit.Thermal.Model.shift_eq
#check ChargeLimit.Thermal.Model.represents
#check ChargeLimit.Thermal.Model.positive
#check ChargeLimit.Thermal.Model.exact_coefficient
#check ChargeLimit.Thermal.Model.fixed_temperature
#check ChargeLimit.Thermal.Model.agree
#check ChargeLimit.Thermal.Model.integrated
#check ChargeLimit.Thermal.Model.canonical
#check ChargeLimit.Thermal.Model.response
#check ChargeLimit.Thermal.Insertion.reserve
#check ChargeLimit.Thermal.Insertion.cancel
#check ChargeLimit.Thermal.Insertion.tail_limit
#check ChargeLimit.Thermal.Insertion.negligible
#check ChargeLimit.Thermal.Insertion.transfer
#check ChargeLimit.Thermal.Model.probe_bound
#check ChargeLimit.Thermal.Model.marked
#check ChargeLimit.Thermal.Model.exact_derivative
#check ChargeLimit.Thermal.Model.responds
#check ChargeLimit.Thermal.Responds.reversed
#check ChargeLimit.Thermal.Model.average_response
#check ChargeLimit.Thermal.Model.strength
#check ChargeLimit.Thermal.Model.physical
#check ChargeLimit.Thermal.Model.clover_read
#check ChargeLimit.Thermal.Model.physical_read
#check ChargeLimit.Thermal.Model.spin_read
#check ChargeLimit.Thermal.Model.spin_row
#check ChargeLimit.Thermal.Model.undivided_slope
#check ChargeLimit.Thermal.Model.split_link
#check ChargeLimit.Thermal.Model.bulk_reading
#check ChargeLimit.Thermal.Model.split_average
#check ChargeLimit.Thermal.Model.single
#check ChargeLimit.Thermal.Model.ward
#check ChargeLimit.Thermal.Model.literal
#check ChargeLimit.Thermal.Model.equations
#check ChargeLimit.Thermal.Model.sign_test
#check ChargeLimit.Thermal.Model.estimates
#check ChargeLimit.Thermal.Model.fitted
#check ChargeLimit.Thermal.Projection.equations
#check ChargeLimit.Thermal.Signed.gaussian
#check ChargeLimit.Thermal.Signed.cold
#check ChargeLimit.Thermal.Signed.positive
#check ChargeLimit.Thermal.Signed.partition_eq
#check ChargeLimit.Thermal.Signed.partition_ne
#check ChargeLimit.Thermal.Signed.reduce
#check ChargeLimit.Thermal.Signed.tame
#check ChargeLimit.Thermal.Signed.transfer
#check ChargeLimit.Thermal.Signed.equations
#check ChargeLimit.Thermal.Signed.fitted
#check ChargeLimit.Thermal.Signed.amputated
#check ChargeLimit.Thermal.Signed.projected
#check ChargeLimit.Thermal.Signed.sign_test
#check ChargeLimit.Thermal.Signed.undivided_response
#check ChargeLimit.Thermal.Signed.fine_integrable
#check ChargeLimit.Thermal.Signed.coarse_integrable
#check ChargeLimit.Thermal.Signed.full
#check ChargeLimit.Thermal.Signed.orientation
#check ChargeLimit.Thermal.Signed.normalizer
#check ChargeLimit.Thermal.Signed.disintegrate
#check ChargeLimit.Thermal.Signed.weighted_integrable
#check ChargeLimit.Thermal.Signed.expectation_eq
#check ChargeLimit.Thermal.Vacuum.at_regular
#check ChargeLimit.Thermal.Vacuum.dirac_smooth
#check ChargeLimit.Thermal.Vacuum.factor_smooth
#check ChargeLimit.Thermal.Vacuum.regularity
#check ChargeLimit.Thermal.Vacuum.stationary
#check ChargeLimit.Thermal.Vacuum.quadratic
#check ChargeLimit.Thermal.Vacuum.variation
#check ChargeLimit.Thermal.Vacuum.support
#check ChargeLimit.Thermal.Vacuum.fixed_temperature
#check ChargeLimit.Thermal.Vacuum.exact_coefficient
#check ChargeLimit.Thermal.Vacuum.inner
#check ChargeLimit.Thermal.Vacuum.joint
#check ChargeLimit.Thermal.Vacuum.reversed
#check ChargeLimit.Thermal.Vacuum.ordered
#check ChargeLimit.Thermal.Vacuum.agree
#check ChargeLimit.Thermal.Vacuum.integrated
#check ChargeLimit.Chart.bounds
#check ChargeLimit.Chart.incidence
#check ChargeLimit.Chart.classical
#check ChargeLimit.Chart.Free.gap
#check ChargeLimit.Chart.Ready.second
#check ChargeLimit.Chart.Bounds.stationary
#check ChargeLimit.Chart.Bounds.flat
#check ChargeLimit.Chart.Bounds.drift
#check ChargeLimit.Chart.Bounds.coercive
#check ChargeLimit.Chart.Bounds.unique
#check ChargeLimit.Chart.Bounds.minimum
#check ChargeLimit.Chart.Fiber.fixed
#check ChargeLimit.Chart.Fiber.product
#check ChargeLimit.Chart.Bounds.weight
#check ChargeLimit.Chart.Bounds.maximum
#check ChargeLimit.Chart.uniform
#check ChargeLimit.Chart.Bounds.lipschitz
#check ChargeLimit.Chart.Bounds.contraction
#check ChargeLimit.Chart.growth
#check ChargeLimit.Chart.local_gradient
#check ChargeLimit.Chart.Bounds.iterations
#check ChargeLimit.Chart.Bounds.exponential
#check ChargeLimit.Chart.Bounds.Mixes.fixed
#check ChargeLimit.Chart.Bounds.Mixes.residual
#check ChargeLimit.Chart.Bounds.euler
#check ChargeLimit.Chart.Bounds.spatial
#check ChargeLimit.Chart.Bounds.greatest
#check ChargeLimit.Chart.Bounds.only
#check ChargeLimit.Chart.stationary_section
#check ChargeLimit.Chart.Ready.derivative
#check ChargeLimit.Chart.fiber_iff
#check ChargeLimit.Chart.Bounds.right
#check ChargeLimit.Chart.Bounds.left
#check ChargeLimit.Chart.Bounds.operator
#check ChargeLimit.Chart.Bounds.rows_exp
#check ChargeLimit.Chart.Bounds.response_exp
#check ChargeLimit.Chart.Bounds.differential
#check ChargeLimit.Chart.Bounds.lift_derivative
#check ChargeLimit.Chart.Bounds.variational
#check ChargeLimit.Chart.Bounds.identify
#check ChargeLimit.Chart.Bounds.tangent
#check ChargeLimit.Chart.Bounds.tangent_energy
#check ChargeLimit.Chart.Bounds.analytic_lift
#check ChargeLimit.Chart.Bounds.smooth_lift
#check ChargeLimit.Chart.Bounds.envelope
#check ChargeLimit.Chart.Bounds.envelope_second
#check ChargeLimit.Chart.Bounds.schur
#check ChargeLimit.Chart.Bounds.value_row
#check ChargeLimit.Chart.Bounds.value_exp
#check ChargeLimit.Chart.Bounds.reduced_schur
#check ChargeLimit.Chart.Bounds.coarse_tail
#check ChargeLimit.Chart.Bounds.classical_hessian
#check ChargeLimit.Chart.Bounds.classical_bounds
#check ChargeLimit.Chart.Bounds.integrated
#check ChargeLimit.Chart.Bounds.locality
#check ChargeLimit.Chart.Coordinates.genuine
#check ChargeLimit.Chart.Coordinates.patch
#check ChargeLimit.Chart.Coordinates.seed_mass
#check ChargeLimit.Chart.Coordinates.mass_le
#check ChargeLimit.Chart.Coordinates.group_fiber
#check ChargeLimit.Chart.Coordinates.control
#check ChargeLimit.Chart.Coordinates.Control.gap
#check ChargeLimit.Chart.Coordinates.Control.best
#check ChargeLimit.Chart.Coordinates.Control.minimizes_iff
#check ChargeLimit.Chart.Coordinates.Control.maximizes_iff
#check ChargeLimit.Chart.Coordinates.Control.gaussian
#check ChargeLimit.Chart.Coordinates.Control.profile
#check ChargeLimit.Chart.Coordinates.Control.classical_gap
#check ChargeLimit.Chart.Coordinates.global_extrema
#check ChargeLimit.Gibbs.upper
#check ChargeLimit.Gibbs.product
#check ChargeLimit.Gibbs.exact_distance
#check ChargeLimit.Gibbs.pinned
#check ChargeLimit.Gibbs.Pinned.lower
#check ChargeLimit.Gibbs.uniform
#check ChargeLimit.Gibbs.log_estimate
#check ChargeLimit.Gibbs.exponential_moment
#check ChargeLimit.Gibbs.per_link
#check ChargeLimit.Gibbs.average_distance
#check ChargeLimit.Gibbs.tail
#check ChargeLimit.Gibbs.large_deviation
#check ChargeLimit.Gibbs.concentration
#check ChargeLimit.Chart.Bounds.small_slope
#check ChargeLimit.Chart.Coordinates.Control.Zone.lift_mass
#check ChargeLimit.Chart.Coordinates.Control.Zone.profile_change
#check ChargeLimit.Gibbs.classical_bound
#check ChargeLimit.Gibbs.classical_limit
#check ChargeLimit.Chart.Bounds.modulus
#check ChargeLimit.Chart.Bounds.Modulus.diagonal
#check ChargeLimit.Chart.Bounds.Modulus.expand
#check ChargeLimit.Chart.Bounds.Modulus.opt_bound
#check ChargeLimit.Chart.Bounds.Modulus.size
#check ChargeLimit.Chart.Bounds.Modulus.pinch
#check ChargeLimit.Chart.Bounds.Modulus.response_size
#check ChargeLimit.Chart.Bounds.Modulus.hessian_bound
#check ChargeLimit.Chart.Bounds.Modulus.stable
#check ChargeLimit.Chart.Bounds.Modulus.displacement
#check ChargeLimit.Chart.Bounds.Modulus.differential
#check ChargeLimit.Chart.Bounds.cubic
#check ChargeLimit.Chart.Coordinates.parametrize
#check ChargeLimit.Chart.Coordinates.total_small
#check ChargeLimit.Gibbs.schur_estimate
#check ChargeLimit.Gibbs.relative
#check ChargeLimit.Gibbs.ray_error
#check ChargeLimit.Gibbs.varying
#check ChargeLimit.Gibbs.Volume.swap
#check ChargeLimit.Gibbs.Volume.cubic_mass
#check ChargeLimit.Gibbs.Volume.thermal_scale
#check ChargeLimit.Gibbs.entropy
#check ChargeLimit.Gibbs.entropy_limit
#check ChargeLimit.LocalHaar.good
#check ChargeLimit.LocalHaar.jac_one
#check ChargeLimit.LocalHaar.regular
#check ChargeLimit.LocalHaar.Regular.core
#check ChargeLimit.LocalHaar.Regular.Core.change
#check ChargeLimit.LocalHaar.Regular.Core.formula
#check ChargeLimit.LocalHaar.Regular.Core.density_cont
#check ChargeLimit.LocalHaar.Regular.Core.density_pos
#check ChargeLimit.LocalHaar.coordinate_law
#check ChargeLimit.Asymptotic.dimension
#check ChargeLimit.Asymptotic.gaussian
#check ChargeLimit.Asymptotic.Phase.quadratic
#check ChargeLimit.Asymptotic.Window.quadratic_le
#check ChargeLimit.Asymptotic.Phase.gaussian_int
#check ChargeLimit.Asymptotic.Phase.integral_pos
#check ChargeLimit.Asymptotic.Window.interior
#check ChargeLimit.Asymptotic.Window.exterior
#check ChargeLimit.Asymptotic.Window.full
#check ChargeLimit.Asymptotic.Window.laplace
#check ChargeLimit.Asymptotic.prefactor
#check ChargeLimit.Fluctuation.identify
#check ChargeLimit.Fluctuation.intrinsic
#check ChargeLimit.Fluctuation.smooth
#check ChargeLimit.Fluctuation.phase
#check ChargeLimit.Fluctuation.coefficient_pos
#check ChargeLimit.Fluctuation.asymptotic
#check ChargeLimit.Fluctuation.unscaled
#check ChargeLimit.Fluctuation.difference
#check ChargeLimit.Fluctuation.first_order
#check ChargeLimit.Fluctuation.integrated
#check ChargeLimit.Fluctuation.near
#check ChargeLimit.Fluctuation.separation
#check ChargeLimit.Fluctuation.signed
#check ChargeLimit.Fluctuation.massless
#check ChargeLimit.Asymptotic.Gaussian.entries
#check ChargeLimit.Asymptotic.Gaussian.positive
#check ChargeLimit.Asymptotic.Gaussian.symmetric
#check ChargeLimit.Asymptotic.Gaussian.normalize
#check ChargeLimit.Asymptotic.Gaussian.Frame.congruence
#check ChargeLimit.Asymptotic.Gaussian.Frame.jacobian
#check ChargeLimit.Asymptotic.Gaussian.evaluate
#check ChargeLimit.Asymptotic.Gaussian.log_mass
#check ChargeLimit.Fluctuation.positive_det
#check ChargeLimit.Fluctuation.explicit
#check ChargeLimit.Fluctuation.relative
#check ChargeLimit.Fluctuation.signed_relative
#check ChargeLimit.Fluctuation.loops
#check ChargeLimit.ThermalJet.Regular.global
#check ChargeLimit.ThermalJet.scaled_upper
#check ChargeLimit.ThermalJet.Moving.remainder
#check ChargeLimit.ThermalJet.Moving.expansion
#check ChargeLimit.ThermalJet.Expansion.logs
#check ChargeLimit.Fluctuation.scaled_expansion
#check ChargeLimit.Fluctuation.gauge_exchange
#check ChargeLimit.Fluctuation.second_order
#check ChargeLimit.Fluctuation.rays
#check ChargeLimit.LogDet.Has.det
#check ChargeLimit.LogDet.jacobi
#check ChargeLimit.Fluctuation.loop_explicit
#check ChargeLimit.Fluctuation.formula
#check ChargeLimit.Fluctuation.explicit_rays
#check ChargeLimit.Fluctuation.cutoff_limit
#check ChargeLimit.Fluctuation.intrinsic_shift
#check ChargeLimit.Fluctuation.split_response
#check ChargeLimit.Fluctuation.shell_response
#check ChargeLimit.Fluctuation.shell_rays
#check ChargeLimit.Fluctuation.compare_cutoffs
#check ChargeLimit.Fluctuation.diagonal
#check ChargeLimit.Fluctuation.symmetric
#check ChargeLimit.Fluctuation.tangent_secants
#check ChargeLimit.Fluctuation.insensitive
#check ChargeLimit.Fluctuation.gauge_invariance
#check ChargeLimit.Fluctuation.signed_invariance
#check ChargeLimit.Fluctuation.gauge_identity
#check ChargeLimit.Fluctuation.gradients
#check ChargeLimit.Fluctuation.transverse
#check ChargeLimit.FreeHessian.action_eq
#check ChargeLimit.FreeHessian.joint
#check ChargeLimit.FreeHessian.entry
#check ChargeLimit.FreeHessian.entries
#check ChargeLimit.FreeHessian.row
#check ChargeLimit.FreeHessian.decay
#check ChargeLimit.FreeHessian.panel_sum
#check ChargeLimit.FreeHessian.potential_flip
#check ChargeLimit.FreeHessian.stationary
#check ChargeLimit.FreeHessian.reduction
#check ChargeLimit.FreeHessian.trace_bound
#check ChargeLimit.FreeHessian.shell_bound
#check ChargeLimit.FreeHessian.diagonal_bound
#check ChargeLimit.FreeHessian.gauge_bound
#check ChargeLimit.FreeHessian.uniform_ball
#check ChargeLimit.FreeHessian.inverse_ball
#check ChargeLimit.FreeHessian.segment_bound
#check ChargeLimit.FreeHessian.fine_bound
#check ChargeLimit.FreeHessian.third_bound
#check ChargeLimit.FreeHessian.log_cubic
#check ChargeLimit.FreeHessian.quad_bound
#check ChargeLimit.FreeHessian.fine_cubic
#check ChargeLimit.FreeHessian.loop_value
#check ChargeLimit.FreeHessian.branch_cubic
#check ChargeLimit.FreeHessian.coarse_estimate
#check ChargeLimit.FreeHessian.identify_leading
#check ChargeLimit.FreeHessian.branch_expansion
#check ChargeLimit.FreeHessian.gauge_cubic
#check ChargeLimit.FreeHessian.gauge_ray
#check ChargeLimit.FreeHessian.varying
#check ChargeLimit.FreeHessian.relative
#check ChargeLimit.LocalHaar.Regular.Core.density_jac
#check ChargeLimit.LocalHaar.Regular.Core.exact_density
#check ChargeLimit.LocalHaar.cosine
#check ChargeLimit.LocalHaar.factor
#check ChargeLimit.LocalHaar.positive
#check ChargeLimit.LocalHaar.log_bound
#check ChargeLimit.LocalHaar.sandwich
#check ChargeLimit.LocalHaar.uniform
#check ChargeLimit.LocalHaar.Window.law_on
#check ChargeLimit.FreeHessian.tile_bound
#check ChargeLimit.FreeHessian.tile_error
#check ChargeLimit.FreeHessian.extend_mass
#check ChargeLimit.FreeHessian.grab_mass
#check ChargeLimit.FreeHessian.form_sum
#check ChargeLimit.FreeHessian.shifted_error
#check ChargeLimit.FreeHessian.phase_error
#check ChargeLimit.FreeHessian.active_box
#check ChargeLimit.FreeHessian.amplitude_product
#check ChargeLimit.FreeHessian.amplitude_bound
#check ChargeLimit.Saddle.Model
#check ChargeLimit.Saddle.models
#check ChargeLimit.Saddle.geometry
#check ChargeLimit.Saddle.windows
#check ChargeLimit.Saddle.size_lower
#check ChargeLimit.Saddle.size_upper
#check ChargeLimit.Saddle.coercive
#check ChargeLimit.Saddle.zoom_error
#check ChargeLimit.Saddle.weighted
#check ChargeLimit.Saddle.mass
#check ChargeLimit.Saddle.integral_hi
#check ChargeLimit.Saddle.integral_lo
#check ChargeLimit.Saddle.global_hi
#check ChargeLimit.Saddle.comparison
#check ChargeLimit.Saddle.vacuum_bound
#check ChargeLimit.Saddle.scaled_bound
#check ChargeLimit.Saddle.to_scaled
#check ChargeLimit.Saddle.doubling
#check ChargeLimit.Saddle.cancel
#check ChargeLimit.Saddle.subtract
#check ChargeLimit.Saddle.common_error
#check ChargeLimit.Saddle.estimate
#check ChargeLimit.Saddle.width_pos
#check ChargeLimit.Saddle.scaled_tail
#check ChargeLimit.Saddle.quantitative
#check ChargeLimit.Saddle.width_limit
#check ChargeLimit.Saddle.scale_limit
#check ChargeLimit.Saddle.limits
#check ChargeLimit.Saddle.growing
#check ChargeLimit.Saddle.ray_law
#check ChargeLimit.Saddle.joint
#check ChargeLimit.Propagator.frequency_injective
#check ChargeLimit.Propagator.anti
#check ChargeLimit.Propagator.gap
#check ChargeLimit.Propagator.eigen_pos
#check ChargeLimit.Propagator.inverse_bound
#check ChargeLimit.Propagator.trace_bound
#check ChargeLimit.Propagator.moment_bound
#check ChargeLimit.Propagator.real_part
#check ChargeLimit.Propagator.star_flat
#check ChargeLimit.Propagator.gram_action
#check ChargeLimit.Propagator.orthogonal
#check ChargeLimit.Propagator.complete
#check ChargeLimit.Propagator.cancels
#check ChargeLimit.Propagator.green_action
#check ChargeLimit.Propagator.diagonal
#check ChargeLimit.Propagator.row
#check ChargeLimit.Propagator.col
#check ChargeLimit.Propagator.uniform
#check ChargeLimit.Schatten.square
#check ChargeLimit.Schatten.adjoint
#check ChargeLimit.Schatten.trace
#check ChargeLimit.Schatten.operator
#check ChargeLimit.Schatten.left
#check ChargeLimit.Schatten.right
#check ChargeLimit.Schatten.same
#check ChargeLimit.Schatten.insert
#check ChargeLimit.Schatten.sandwich
#check ChargeLimit.Schatten.weighted
#check ChargeLimit.Schatten.entry
#check ChargeLimit.Propagator.spin_basis
#check ChargeLimit.Propagator.wilson_free
#check ChargeLimit.Propagator.flat_free
#check ChargeLimit.Propagator.green_clean
#check ChargeLimit.Propagator.weighted_square
#check ChargeLimit.Propagator.probe
#check ChargeLimit.Propagator.color_trace
#check ChargeLimit.Propagator.trace_pair
#check ChargeLimit.Relative.Bound.mul
#check ChargeLimit.Relative.Bound.change
#check ChargeLimit.Relative.Cost.actual
#check ChargeLimit.Relative.Cost.mul
#check ChargeLimit.Relative.Cost.pow
#check ChargeLimit.Relative.limit_bound
#check ChargeLimit.Relative.Cost.series
#check ChargeLimit.Relative.contract
#check ChargeLimit.Relative.inverse_root
#check ChargeLimit.Relative.sign
#check ChargeLimit.Relative.physical
#check ChargeLimit.Relative.variation
#check ChargeLimit.Relative.linear
#check ChargeLimit.Relative.Bound.det
#check ChargeLimit.Relative.Bound.unit
#check ChargeLimit.Relative.ratio_eq
#check ChargeLimit.Relative.bounded
#check ChargeLimit.Relative.nonzero
#check ChargeLimit.Relative.invertible
#check ChargeLimit.Relative.relative_pf
#check ChargeLimit.Relative.positive
#check ChargeLimit.Relative.complex_dirac
#check ChargeLimit.Relative.analytic
#check ChargeLimit.ComplexLink.real_color
#check ChargeLimit.ComplexLink.local_bound
#check ChargeLimit.ComplexLink.orthogonal
#check ChargeLimit.ComplexLink.column_identity
#check ChargeLimit.ComplexLink.color_quadratic
#check ChargeLimit.ComplexLink.Small.price
#check ChargeLimit.ComplexLink.backward_real
#check ChargeLimit.ComplexLink.orientations
#check ChargeLimit.ComplexLink.wilson_real
#check ChargeLimit.ComplexLink.assemble
#check ChargeLimit.ComplexLink.wilson_diff
#check ChargeLimit.ComplexLink.regular
#check ChargeLimit.ComplexLink.exists_domain
#check ChargeLimit.ComplexLink.Domain.disk
#check ChargeLimit.ComplexLink.Domain.physical
#check ChargeLimit.ComplexLink.from_field
#check ChargeLimit.ComplexLink.positive
#check ChargeLimit.ComplexLink.pf_positive
#check ChargeLimit.DiskJet.Region.slope
#check ChargeLimit.DiskJet.log_region
#check ChargeLimit.DiskJet.match_terms
#check ChargeLimit.DiskJet.expansion
#check ChargeLimit.DiskJet.Region.taylor
#check ChargeLimit.DiskJet.Region.series
#check ChargeLimit.DiskJet.Region.cubic
#check ChargeLimit.Massless.real_value
#check ChargeLimit.Massless.uniform
#check ChargeLimit.Massless.axis
#check ChargeLimit.Massless.second
#check ChargeLimit.Massless.leading
#check ChargeLimit.Massless.Chart.series
#check ChargeLimit.Massless.Chart.coefficients
#check ChargeLimit.Massless.Chart.curvature_bound
#check ChargeLimit.Massless.Chart.cubic
#check ChargeLimit.Massless.Chart.secant
#check ChargeLimit.Massless.rate
#check ChargeLimit.Massless.varying
#check ChargeLimit.Saddle.full_estimate
#check ChargeLimit.Saddle.full_growth
#check ChargeLimit.Saddle.full_joint
#check ChargeLimit.Saddle.fermion_eq
#check ChargeLimit.Saddle.fermion_bound
#check ChargeLimit.Saddle.signed_bound
#check ChargeLimit.Saddle.signed_ray
#check ChargeLimit.Saddle.signed_cubic
#check ChargeLimit.Saddle.full_rate
#check ChargeLimit.Laplace.Probe.restore_group
#check ChargeLimit.Laplace.Probe.restore_tangent
#check ChargeLimit.Laplace.Probe.zero_sum
#check ChargeLimit.Laplace.Probe.phase_eq
#check ChargeLimit.Laplace.Probe.stamp_total
#check ChargeLimit.Laplace.Probe.phase_control
#check ChargeLimit.Laplace.Probe.major_small
#check ChargeLimit.Laplace.Probe.Constants.tame
#check ChargeLimit.Laplace.Probe.turn_field
#check ChargeLimit.Laplace.Probe.turn_raw
#check ChargeLimit.Laplace.Probe.average_eq
#check ChargeLimit.Laplace.Probe.Regime.logs
#check ChargeLimit.Laplace.Probe.uniform
#check ChargeLimit.Laplace.Probe.coefficient
#check ChargeLimit.Saddle.Matching.Pair.zero
#check ChargeLimit.Saddle.Matching.Pair.all
#check ChargeLimit.Saddle.Matching.cancellation
#check ChargeLimit.Saddle.Matching.quantitative
#check ChargeLimit.Saddle.Matching.shrinking
#check ChargeLimit.Saddle.Matching.joint
#check ChargeLimit.Saddle.Matching.coefficients
#check ChargeLimit.Saddle.Matching.both
#check ChargeLimit.Screening.curvature
#check ChargeLimit.Screening.equations
#check ChargeLimit.Screening.polar
#check ChargeLimit.Screening.pf_trace
#check ChargeLimit.Screening.formula
#check ChargeLimit.Screening.along
#check ChargeLimit.Screening.g_diag
#check ChargeLimit.Screening.r_diag
#check ChargeLimit.Screening.Equations.vertex_eq
#check ChargeLimit.Screening.Equations.contact_eq
#check ChargeLimit.Screening.L_trace
#check ChargeLimit.Screening.longitudinal
#check ChargeLimit.Screening.difference
#check ChargeLimit.Screening.seam
#check ChargeLimit.Screening.discrete
#check ChargeLimit.Screening.wilson_limit
#check ChargeLimit.Screening.screening_eq
#check ChargeLimit.Screening.modes
#check ChargeLimit.Annulus.angular
#check ChargeLimit.Annulus.logarithm
#check ChargeLimit.Annulus.third
#check ChargeLimit.Annulus.fifth
#check ChargeLimit.Annulus.boundary
#check ChargeLimit.Annulus.midpoint
#check ChargeLimit.Infrared.smooth
#check ChargeLimit.Infrared.at_zero
#check ChargeLimit.Infrared.uniform
#check ChargeLimit.Infrared.term_bound
#check ChargeLimit.Infrared.logarithm
#check ChargeLimit.Infrared.replacement
#check ChargeLimit.Infrared.conventional
#check ChargeLimit.Infrared.fourfold
#check ChargeLimit.Infrared.limit
#check ChargeLimit.HardStep.measured
#check ChargeLimit.HardStep.form
#check ChargeLimit.HardStep.identity
#check ChargeLimit.HardStep.integrated
#check ChargeLimit.HardStep.logarithm
#check ChargeLimit.HardStep.limit
#check ChargeLimit.HardStep.quartic
#check ChargeLimit.HardStep.secant
#check ChargeLimit.HardStep.error
#check ChargeLimit.HardStep.measured_log
#check ChargeLimit.HardStep.measured_limit
#check ChargeLimit.LocalResponse.moments
#check ChargeLimit.LocalResponse.exists_core
#check ChargeLimit.LocalResponse.diagonal
#check ChargeLimit.LocalResponse.pair_bound
#check ChargeLimit.LocalResponse.schur
#check ChargeLimit.LocalResponse.identity
#check ChargeLimit.LocalResponse.exponential
#check ChargeLimit.LocalResponse.decay
#check ChargeLimit.LocalResponse.weighted
#check ChargeLimit.LocalResponse.row_sum
#check ChargeLimit.GaugeWave.travel
#check ChargeLimit.GaugeWave.ward
#check ChargeLimit.GaugeWave.area
#check ChargeLimit.GaugeWave.wilson
#check ChargeLimit.HardStep.split
#check ChargeLimit.HardStep.bounded
#check ChargeLimit.HardStep.signed_log
#check ChargeLimit.HardStep.signed_limit
#check ChargeLimit.HardStep.difference
#check ChargeLimit.HardStep.quantitative
#check ChargeLimit.HardStep.sixth
#check ChargeLimit.HardStep.simultaneous
#check ChargeLimit.HardStep.estimates
#check ChargeLimit.HardStep.joint
#check ChargeLimit.HardStep.original
#check ChargeLimit.HardStep.actual
#check ChargeLimit.HardStep.coefficient_limit
#check ChargeLimit.AxialSchur.source
#check ChargeLimit.AxialSchur.fine
#check ChargeLimit.AxialSchur.multiplier
#check ChargeLimit.AxialSchur.optimum
#check ChargeLimit.AxialSchur.cost
#check ChargeLimit.AxialSchur.physical
#check ChargeLimit.AxialSchur.strict
#check ChargeLimit.AxialSchur.correction
#check ChargeLimit.AxialSchur.defect
#check ChargeLimit.AxialSchur.logarithm
#check ChargeLimit.AxialSchur.joint
#check ChargeLimit.AxialSchur.coefficient_limit
#check ChargeLimit.Brascamp.Grid.Rates.poisson
#check ChargeLimit.Brascamp.Grid.commute_D
#check ChargeLimit.Brascamp.Grid.Rates.bochner
#check ChargeLimit.Brascamp.Grid.Rates.resolvent
#check ChargeLimit.Brascamp.Grid.Rates.covariance
#check ChargeLimit.Brascamp.Mesh.connected
#check ChargeLimit.Brascamp.Mesh.Jet.riemann
#check ChargeLimit.Brascamp.Mesh.bend_to
#check ChargeLimit.Brascamp.Mesh.Strong.lower
#check ChargeLimit.Brascamp.Mesh.Lower.covariance_bound
#check ChargeLimit.Brascamp.Mesh.Lower.product
#check ChargeLimit.Brascamp.Mesh.Lower.poincare
#check ChargeLimit.Brascamp.Mesh.hess_tilt
#check ChargeLimit.Brascamp.Mesh.tilted_variance
#check ChargeLimit.Brascamp.Mesh.Lower.laplace
#check ChargeLimit.Brascamp.Mesh.Lower.square
#check ChargeLimit.Brascamp.Mesh.Lower.tail
#check ChargeLimit.Brascamp.Mesh.Lower.excursion
#check ChargeLimit.BoxLaw.weighted_gap
#check ChargeLimit.BoxLaw.energy_second
#check ChargeLimit.BoxLaw.lower
#check ChargeLimit.BoxLaw.centered
#check ChargeLimit.BoxLaw.Region.mixed
#check ChargeLimit.BoxLaw.Region.square
#check ChargeLimit.BoxLaw.Region.excursion
#check ChargeLimit.BoxLaw.Region.tail
#check ChargeLimit.BoxLaw.Region.face
#check ChargeLimit.BoxLaw.Region.change
#check ChargeLimit.BoxLaw.rate_exists
#check ChargeLimit.BoxLaw.Rate.slow
#check ChargeLimit.BoxLaw.Rate.damp
#check ChargeLimit.BoxLaw.Region.stiff_bound
#check ChargeLimit.BoxLaw.optimal
#check ChargeLimit.BoxLaw.Region.score_covariance
#check ChargeLimit.BoxLaw.Valid.smooth
#check ChargeLimit.BoxLaw.Valid.second
#check ChargeLimit.BoxLaw.Region.identity
#check ChargeLimit.BoxLaw.exponential
#check ChargeLimit.BoxLaw.summable_rows
#check ChargeLimit.BoxLaw.profile
#check ChargeLimit.BoxLaw.SmallLoops.links
#check ChargeLimit.BoxLaw.volume_pack
#check ChargeLimit.BoxLaw.Fit.integrate
#check ChargeLimit.BoxLaw.Fit.coefficient
#check ChargeLimit.BoxLaw.Fit.uniform
#check ChargeLimit.BoxLaw.Fit.regular
#check ChargeLimit.BoxLaw.Fit.stationary
#check ChargeLimit.BoxLaw.Fit.frechet
#check ChargeLimit.BoxLaw.setup
#check ChargeLimit.BoxLaw.Setup.diagonal
#check ChargeLimit.BoxLaw.Setup.symmetric
#check ChargeLimit.BoxLaw.Invariant.stationary
#check ChargeLimit.BoxLaw.Tiles.weights
#check ChargeLimit.BoxLaw.Region.mass_error
#check ChargeLimit.BoxLaw.Setup.tail_second
#check ChargeLimit.BoxLaw.Setup.comparison
#check ChargeLimit.BoxLaw.Setup.entry_bound
#check ChargeLimit.BoxLaw.Setup.entries
#check ChargeLimit.BoxLaw.Setup.rows
#check ChargeLimit.BoxLaw.Setup.variation
#check ChargeLimit.BoxLaw.Setup.gradients
#check ChargeLimit.BoxLaw.Setup.divergence
#check ChargeLimit.BoxLaw.Setup.area
#check ChargeLimit.BoxLaw.Setup.measured
#check ChargeLimit.BoxLaw.Setup.estimates
#check ChargeLimit.BoxLaw.Setup.readings
#check ChargeLimit.BoxLaw.logarithm
#check ChargeLimit.BoxLaw.Readings.joint
#check ChargeLimit.BoxLaw.Readings.at_log
#check ChargeLimit.BoxLaw.Region.half
#check ChargeLimit.BoxLaw.Region.radial
#check ChargeLimit.BoxLaw.Controlled.poincare
#check ChargeLimit.BoxLaw.Controlled.twice
#check ChargeLimit.BoxLaw.Controlled.moment
#check ChargeLimit.BoxLaw.Controlled.cover_bound
#check ChargeLimit.BoxLaw.fourth_cover
#check ChargeLimit.BoxLaw.fourth_moment
#check ChargeLimit.BoxLaw.excess_bound
#check ChargeLimit.BoxLaw.haar_bound
#check ChargeLimit.BoxLaw.phase_bound
#check ChargeLimit.BoxLaw.phase_zero
#check ChargeLimit.BoxLaw.phase_physical
#check ChargeLimit.BoxLaw.centeredScore_eq
#check ChargeLimit.BoxLaw.Region.partial_centered
#check ChargeLimit.BoxLaw.Region.column
#check ChargeLimit.BoxLaw.scores
#check ChargeLimit.BoxLaw.Scores.exponential
#check ChargeLimit.BoxLaw.Scores.uniform
#check ChargeLimit.BoxLaw.fourth_symmetric
#check ChargeLimit.BoxLaw.Profile.four
#check ChargeLimit.BoxLaw.PhaseBound.jet
#check ChargeLimit.BoxLaw.PhaseBound.layer_second
#check ChargeLimit.BoxLaw.PhaseBound.layer_fourth
#check ChargeLimit.BoxLaw.PhaseBound.taylor
#check ChargeLimit.BoxLaw.Scores.curvature
#check ChargeLimit.BoxLaw.Scores.taylor
#check ChargeLimit.BoxLaw.log_quadratic
#check ChargeLimit.BoxLaw.Scores.expansion
#check ChargeLimit.BoxLaw.Setup.expansion
#check ChargeLimit.BoxLaw.polarized_probe
#check ChargeLimit.BoxLaw.cubic_section
#check ChargeLimit.BoxLaw.quartic_section
#check ChargeLimit.BoxLaw.Expansion.compare
#check ChargeLimit.BoxLaw.minimum_quartic
#check ChargeLimit.BoxLaw.Setup.along
#check ChargeLimit.BoxLaw.Setup.normalized_ball
#check ChargeLimit.BoxLaw.Setup.rate_control
#check ChargeLimit.BoxLaw.Setup.slope
#check ChargeLimit.BoxLaw.Setup.increments
#check ChargeLimit.BoxLaw.Setup.finite_readings
#check ChargeLimit.BoxLaw.finite_logarithm
#check ChargeLimit.BoxLaw.amplitude_bounded
#check ChargeLimit.BoxLaw.FiniteReadings.joint
#check ChargeLimit.BoxLaw.classical_pair
#check ChargeLimit.BoxLaw.Channel.formula
#check ChargeLimit.BoxLaw.Setup.direct
#check ChargeLimit.BoxLaw.direct_logarithm
#check ChargeLimit.BoxLaw.DirectWindow.physical
#check ChargeLimit.BoxLaw.DirectWindow.error
#check ChargeLimit.BoxLaw.DirectWindow.tracking
#check ChargeLimit.BoxLaw.DirectWindow.joint
#check ChargeLimit.BoxLaw.DirectWindow.at_log
#check ChargeLimit.BoxLaw.DirectWindow.density_limit
#check ChargeLimit.BoxLaw.Channel.continuous
#check ChargeLimit.BoxLaw.AffineBound.spec
#check ChargeLimit.BoxLaw.AffineBound.strict
#check ChargeLimit.BoxLaw.fixed_multiplier
#check ChargeLimit.BoxLaw.Setup.calibration
#check ChargeLimit.BoxLaw.calibration
#check ChargeLimit.BoxLaw.Calibration.exact_fit
#check ChargeLimit.BoxLaw.Calibration.inverse_limit
#check ChargeLimit.BoxLaw.Calibration.fit_limit
#check ChargeLimit.BoxLaw.Calibration.shift
#check ChargeLimit.BoxLaw.Calibration.fit_error
#check ChargeLimit.VectorLoop.diff_eq
#check ChargeLimit.VectorLoop.bare_eq
#check ChargeLimit.VectorLoop.ghost_rules
#check ChargeLimit.VectorLoop.completed_flat
#check ChargeLimit.VectorLoop.free_inverses
#check ChargeLimit.VectorLoop.good_vector
#check ChargeLimit.VectorLoop.works_completion
#check ChargeLimit.VectorLoop.torus_real
#check ChargeLimit.VectorLoop.color_dual
#check ChargeLimit.VectorLoop.acted_right
#check ChargeLimit.VectorLoop.exponential_hessian
#check ChargeLimit.VectorLoop.transported_trace
#check ChargeLimit.VectorLoop.wilson_identity
#check ChargeLimit.VectorLoop.wilson_entries
#check ChargeLimit.VectorLoop.gradient_entries
#check ChargeLimit.VectorLoop.vector_rules
#check ChargeLimit.VectorLoop.works_vector
#check ChargeLimit.VectorLoop.scalar_hop
#check ChargeLimit.VectorLoop.vector_hop
#check ChargeLimit.VectorLoop.vector_both
#check ChargeLimit.VectorLoop.ghost_both
#check ChargeLimit.VectorLoop.vector_transverse
#check ChargeLimit.VectorLoop.plane_square
#check ChargeLimit.VectorLoop.total_limit
#check ChargeLimit.VectorLoop.model_smooth
#check ChargeLimit.VectorLoop.coefficient_s
#check ChargeLimit.VectorLoop.coefficient_limit
#check ChargeLimit.VectorLoop.angular
#check ChargeLimit.VectorLoop.chart_safe
#check ChargeLimit.VectorLoop.Change.gradient
#check ChargeLimit.VectorLoop.Change.wilson
#check ChargeLimit.VectorLoop.Change.reg
#check ChargeLimit.VectorLoop.Change.free
#check ChargeLimit.VectorLoop.Change.vector_law
#check ChargeLimit.VectorLoop.Change.total_eq
#check ChargeLimit.VectorLoop.Change.coefficient
#check ChargeLimit.VectorLoop.raw_entry
#check ChargeLimit.VectorLoop.mass_even
#check ChargeLimit.VectorLoop.estimates
#check ChargeLimit.VectorLoop.raw_eq
#check ChargeLimit.VectorLoop.hard_integral
#check ChargeLimit.VectorLoop.soft_integral
#check ChargeLimit.VectorLoop.band_integral
#check ChargeLimit.VectorLoop.assemble
#check ChargeLimit.VectorLoop.expansion
#check ChargeLimit.VectorLoop.subtracted_limit
#check ChargeLimit.VectorLoop.fixed_ratio
#check ChargeLimit.FiniteScreen.lattice_eq
#check ChargeLimit.FiniteScreen.summable_bound
#check ChargeLimit.FiniteScreen.radial_bound
#check ChargeLimit.FiniteScreen.fixed_discrete
#check ChargeLimit.FiniteScreen.low_eq
#check ChargeLimit.FiniteScreen.low_convergence
#check ChargeLimit.FiniteScreen.soft_int
#check ChargeLimit.FiniteScreen.cube_ae
#check ChargeLimit.FiniteScreen.high_limit
#check ChargeLimit.FiniteScreen.boundPart_int
#check ChargeLimit.FiniteScreen.reassemble
#check ChargeLimit.FiniteScreen.vacuum_limit
#check ChargeLimit.FiniteScreen.cost_limit
#check ChargeLimit.FiniteScreen.log_vanish
#check ChargeLimit.FiniteScreen.constant
#check ChargeLimit.FiniteScreen.partner
#check ChargeLimit.FiniteScreen.partner_step
#check ChargeLimit.FiniteScreen.combined
#check ChargeLimit.FiniteScreen.ap_step
#check ChargeLimit.FiniteScreen.step
#check ChargeLimit.FiniteScreen.amplitude
#check ChargeLimit.FiniteScreen.tiny_loss
#check ChargeLimit.FiniteScreen.exact_cost
#check ChargeLimit.FiniteScreen.difference
#check ChargeLimit.FiniteScreen.readout
#check ChargeLimit.FiniteScreen.translation
#check ChargeLimit.FiniteScreen.density_gap
#check ChargeLimit.FiniteScreen.translation_step
#check ChargeLimit.FiniteScreen.joint
#check ChargeLimit.FiniteScreen.prediction
#check ChargeLimit.VectorLoop.FiniteDet.normalized
#check ChargeLimit.VectorLoop.FiniteDet.jacobi
#check ChargeLimit.VectorLoop.FiniteDet.loop
#check ChargeLimit.VectorLoop.FiniteDet.routed
#check ChargeLimit.VectorLoop.FiniteDet.wrap
#check ChargeLimit.VectorLoop.FiniteDet.propagators
#check ChargeLimit.VectorLoop.FiniteDet.weight
#check ChargeLimit.VectorLoop.FiniteDet.finite
#check ChargeLimit.VectorLoop.FiniteDet.trace_eq
#check ChargeLimit.VectorLoop.FiniteDet.nonlinear
#check ChargeLimit.VectorLoop.FiniteDet.Data2.inverse
#check ChargeLimit.VectorLoop.FiniteDet.project
#check ChargeLimit.VectorLoop.FiniteDet.Sampled.realize
#check ChargeLimit.VectorLoop.FiniteDet.gradient_dual
#check ChargeLimit.VectorLoop.FiniteDet.Realizes.inv
#check ChargeLimit.VectorLoop.FiniteDet.replacement
#check ChargeLimit.VectorLoop.FiniteDet.ghost_op
#check ChargeLimit.VectorLoop.FiniteDet.completion_op
#check ChargeLimit.VectorLoop.FiniteDet.faces_ok
#check ChargeLimit.VectorLoop.FiniteDet.ghost_ok
#check ChargeLimit.VectorLoop.FiniteDet.vector_ok
#check ChargeLimit.VectorLoop.FiniteDet.full_loop
#check ChargeLimit.VectorLoop.FiniteDet.same
#check ChargeLimit.VectorLoop.FiniteDet.nonzero
#check ChargeLimit.VectorLoop.FiniteDet.regular
#check ChargeLimit.VectorLoop.MeshLimit.control
#check ChargeLimit.VectorLoop.MeshLimit.Control.taylor
#check ChargeLimit.VectorLoop.MeshLimit.origin
#check ChargeLimit.VectorLoop.MeshLimit.pointwise
#check ChargeLimit.VectorLoop.MeshLimit.far
#check ChargeLimit.VectorLoop.MeshLimit.remainder_int
#check ChargeLimit.VectorLoop.MeshLimit.low_converges
#check ChargeLimit.VectorLoop.MeshLimit.excess_limit
#check ChargeLimit.VectorLoop.MeshLimit.discrepancy
#check ChargeLimit.VectorLoop.MeshLimit.reading_eq
#check ChargeLimit.VectorLoop.MeshLimit.comparison
#check ChargeLimit.VectorLoop.MeshLimit.asymptotic
#check ChargeLimit.VectorLoop.MeshLimit.gauge_eq
#check ChargeLimit.VectorLoop.MeshLimit.gauge_limit
#check ChargeLimit.VectorLoop.MeshLimit.schur_limit
#check ChargeLimit.VectorLoop.MeshLimit.coupled_limit
#check ChargeLimit.VectorLoop.MeshLimit.measured_limit
#check ChargeLimit.VectorLoop.MeshLimit.unit_scale
#check ChargeLimit.VectorLoop.MeshLimit.gauge_step
#check ChargeLimit.VectorLoop.MeshLimit.coupled_step
#check ChargeLimit.VectorLoop.MeshLimit.measured_step
#check ChargeLimit.VectorLoop.RealWave.polarize
#check ChargeLimit.VectorLoop.RealWave.backward_s
#check ChargeLimit.VectorLoop.RealWave.wilson_s
#check ChargeLimit.VectorLoop.RealWave.smooth
#check ChargeLimit.VectorLoop.RealWave.real_plane
#check ChargeLimit.VectorLoop.RealWave.signal_at
#check ChargeLimit.VectorLoop.RealWave.link_eq
#check ChargeLimit.VectorLoop.RealWave.first
#check ChargeLimit.VectorLoop.RealWave.invariant
#check ChargeLimit.VectorLoop.RealWave.corners_eq
#check ChargeLimit.VectorLoop.RealWave.forward_eq
#check ChargeLimit.VectorLoop.RealWave.backward_eq
#check ChargeLimit.VectorLoop.RealWave.wilson_eq
#check ChargeLimit.VectorLoop.RealWave.energy_eq
#check ChargeLimit.VectorLoop.RealWave.pair_eq
#check ChargeLimit.VectorLoop.RealWave.regular
#check ChargeLimit.VectorLoop.RealWave.twice_energy
#check ChargeLimit.VectorLoop.RealWave.mixed_neg
#check ChargeLimit.VectorLoop.RealWave.response_eq
#check ChargeLimit.VectorLoop.RealWave.joint_eq
#check ChargeLimit.VectorLoop.RealWave.joint_limit
#check ChargeLimit.VectorLoop.Holonomy.phase_shift
#check ChargeLimit.VectorLoop.Holonomy.wilson_shift
#check ChargeLimit.VectorLoop.Holonomy.gradient_diag
#check ChargeLimit.VectorLoop.Holonomy.wilson_diag
#check ChargeLimit.VectorLoop.Holonomy.ghost_diag
#check ChargeLimit.VectorLoop.Holonomy.vector_diag
#check ChargeLimit.VectorLoop.Holonomy.energy_sum
#check ChargeLimit.VectorLoop.Holonomy.lattice_period
#check ChargeLimit.VectorLoop.Holonomy.vanishes
#check ChargeLimit.VectorLoop.Holonomy.profile_scale
#check ChargeLimit.VectorLoop.Holonomy.bound
#check ChargeLimit.VectorLoop.Holonomy.stencil_bound
#check ChargeLimit.VectorLoop.Holonomy.subtracted
#check ChargeLimit.VectorLoop.Holonomy.tail
#check ChargeLimit.VectorLoop.Holonomy.absolute
#check ChargeLimit.VectorLoop.Holonomy.constant_limit
#check ChargeLimit.VectorLoop.Holonomy.finite_limit
#check ChargeLimit.VectorLoop.Holonomy.gauge_limit
#check ChargeLimit.VectorLoop.Holonomy.combined_limit
#check ChargeLimit.VectorLoop.Holonomy.measured_limit
#check ChargeLimit.VectorLoop.Holonomy.unit_mass
#check ChargeLimit.VectorLoop.Holonomy.gauge_step
#check ChargeLimit.VectorLoop.Holonomy.combined_step
#check ChargeLimit.VectorLoop.Holonomy.measured_step
#check ChargeLimit.VectorLoop.FlatGauge.step
#check ChargeLimit.VectorLoop.FlatGauge.longitudinal
#check ChargeLimit.VectorLoop.FlatGauge.Pure.prefix
#check ChargeLimit.VectorLoop.FlatGauge.action
#check ChargeLimit.VectorLoop.FlatGauge.unit
#check ChargeLimit.VectorLoop.FlatGauge.test_edge
#check ChargeLimit.VectorLoop.FlatGauge.Pure.R_eq
#check ChargeLimit.VectorLoop.FlatGauge.Pure.W_eq
#check ChargeLimit.VectorLoop.FlatGauge.Same.inv
#check ChargeLimit.VectorLoop.FlatGauge.Pure.gradient
#check ChargeLimit.VectorLoop.FlatGauge.Pure.wilson
#check ChargeLimit.VectorLoop.FlatGauge.Pure.ghost
#check ChargeLimit.VectorLoop.FlatGauge.Pure.vector
#check ChargeLimit.VectorLoop.FlatGauge.Pure.det
#check ChargeLimit.VectorLoop.FlatGauge.Pure.nonzero
#check ChargeLimit.VectorLoop.FlatGauge.ward
#check ChargeLimit.VectorLoop.FlatGauge.cancel
#check ChargeLimit.VectorLoop.FlatGauge.longitudinal_loop
#check ChargeLimit.VectorLoop.FlatGauge.combined_zero
#check ChargeLimit.VectorLoop.Secant.W_flip
#check ChargeLimit.VectorLoop.Secant.even
#check ChargeLimit.VectorLoop.Secant.stationary
#check ChargeLimit.VectorLoop.Secant.logarithm
#check ChargeLimit.VectorLoop.Secant.variation
#check ChargeLimit.VectorLoop.Secant.gauge_fixed
#check ChargeLimit.VectorLoop.Secant.joint_fixed
#check ChargeLimit.VectorLoop.Secant.near_all
#check ChargeLimit.VectorLoop.Secant.width
#check ChargeLimit.VectorLoop.Secant.Window.eventual
#check ChargeLimit.VectorLoop.Secant.Window.gauge_limit
#check ChargeLimit.VectorLoop.Secant.Window.joint_limit
#check ChargeLimit.VectorLoop.Secant.Window.step
#check ChargeLimit.VectorLoop.Secant.experiment
#check ChargeLimit.VectorLoop.WindowBound.zero_free
#check ChargeLimit.VectorLoop.WindowBound.Probe.linear_bound
#check ChargeLimit.VectorLoop.WindowBound.taylor
#check ChargeLimit.VectorLoop.WindowBound.wilson_cost
#check ChargeLimit.VectorLoop.WindowBound.joint_remainder
#check ChargeLimit.VectorLoop.WindowBound.polynomial
#check ChargeLimit.VectorLoop.WindowBound.simultaneous
#check ChargeLimit.VectorLoop.WindowBound.step
#check ChargeLimit.VectorLoop.WindowBound.explicit
#check ChargeLimit.Bulk.nodes
#check ChargeLimit.Bulk.analytic
#check ChargeLimit.Bulk.massless
#check ChargeLimit.Bulk.local_average
#check ChargeLimit.Bulk.fiber_bound
#check ChargeLimit.Bulk.cube_bound
#check ChargeLimit.Bulk.tree_law
#check ChargeLimit.Bulk.square_law
#check ChargeLimit.Bulk.lower
#check ChargeLimit.Bulk.upper
#check ChargeLimit.Bulk.pressure
#check ChargeLimit.Bulk.two_sided
#check ChargeLimit.Bulk.moment
#check ChargeLimit.Bulk.tail
#check ChargeLimit.Bulk.vacuum_tail
#check ChargeLimit.Bulk.energy
#check ChargeLimit.Bulk.words
#check ChargeLimit.Bulk.joint
#check ChargeLimit.Bulk.strong
#check ChargeLimit.Bulk.denominator
#check ChargeLimit.Bulk.equivalence
#check ChargeLimit.Bulk.normalizers
#check ChargeLimit.Bulk.recover
#check ChargeLimit.Bulk.localize
#check ChargeLimit.Bulk.criterion
#check ChargeLimit.Bulk.cold_limit
#check ChargeLimit.Bulk.small_support
#check ChargeLimit.Bulk.standard_limit
#check ChargeLimit.Bulk.pressures
#check ChargeLimit.Plaquettes.density
#check ChargeLimit.Plaquettes.upper
#check ChargeLimit.Plaquettes.integral_mixed
#check ChargeLimit.Plaquettes.entropy
#check ChargeLimit.Plaquettes.resolution
#check ChargeLimit.Plaquettes.anti
#check ChargeLimit.Plaquettes.lower
#check ChargeLimit.Plaquettes.all_upper
#check ChargeLimit.Plaquettes.fluctuations
#check ChargeLimit.Plaquettes.collapse
#check ChargeLimit.Plaquettes.variational
#check ChargeLimit.Plaquettes.measured_sandwich
#check ChargeLimit.Plaquettes.Thermal.contact
#check ChargeLimit.Plaquettes.Thermal.signed
#check ChargeLimit.Plaquettes.Thermal.amplitude
#check ChargeLimit.Plaquettes.Path.vanish
#check ChargeLimit.Plaquettes.Path.moderate
#check ChargeLimit.Plaquettes.admits
#check ChargeLimit.Plaquettes.Path.subtract
#check ChargeLimit.Plaquettes.Path.diverge
#check ChargeLimit.Plaquettes.simultaneous
#check ChargeLimit.Plaquettes.ordered_zero
#check ChargeLimit.Plaquettes.supply
#check ChargeLimit.Plaquettes.physical
#check ChargeLimit.JointLaw.Aligned.law
#check ChargeLimit.JointLaw.conditional
#check ChargeLimit.JointLaw.closest
#check ChargeLimit.JointLaw.expense
#check ChargeLimit.JointLaw.prediction
#check ChargeLimit.JointLaw.coercive
#check ChargeLimit.JointLaw.quadratic
#check ChargeLimit.JointLaw.spectral
#check ChargeLimit.JointLaw.constant
#check ChargeLimit.JointLaw.Spectral.full
#check ChargeLimit.JointLaw.Spectral.eigenvalues
#check ChargeLimit.JointLaw.Spectral.determinant
#check ChargeLimit.JointLaw.chiral_scale
#check ChargeLimit.JointLaw.Spectral.chiral_det
#check ChargeLimit.JointLaw.compact
#check ChargeLimit.JointLaw.limit_bounds
#check ChargeLimit.JointLaw.positive
#check ChargeLimit.JointLaw.nonsingular
#check ChargeLimit.JointLaw.opposite
#check ChargeLimit.JointLaw.strong
#check ChargeLimit.JointLaw.simultaneous
#check ChargeLimit.JointLaw.physical
#check ChargeLimit.JointLaw.Budget.chain
#check ChargeLimit.JointLaw.zero
#check ChargeLimit.JointLaw.variational
#check ChargeLimit.FlatGauge.curvature
#check ChargeLimit.FlatGauge.advance
#check ChargeLimit.FlatGauge.transverse
#check ChargeLimit.FlatGauge.axial_cost
#check ChargeLimit.FlatGauge.partial_control
#check ChargeLimit.FlatGauge.control
#check ChargeLimit.FlatCost.Budget.change
#check ChargeLimit.FlatCost.Cost.mul
#check ChargeLimit.FlatCost.inverse_root
#check ChargeLimit.FlatCost.difference
#check ChargeLimit.FlatCost.physical
#check ChargeLimit.FlatDet.spectrum
#check ChargeLimit.FlatDet.displacement
#check ChargeLimit.FlatDet.lower
#check ChargeLimit.FlatDet.mass_inverse
#check ChargeLimit.FlatDet.relative_square
#check ChargeLimit.FlatDet.vacuum_upper
#check ChargeLimit.FlatDet.vacuum_lower
#check ChargeLimit.FlatDet.above
#check ChargeLimit.FlatDet.below
#check ChargeLimit.FlatPressure.partition_upper
#check ChargeLimit.FlatPressure.partition_lower
#check ChargeLimit.FlatPressure.rate
#check ChargeLimit.FlatPressure.optimize
#check ChargeLimit.FlatPressure.comparison
#check ChargeLimit.FlatPressure.Comparison.bound
#check ChargeLimit.FlatPressure.one_sided
#check ChargeLimit.FlatPressure.fixed
#check ChargeLimit.FlatPressure.moving
#check ChargeLimit.Brillouin.diagonalize
#check ChargeLimit.Brillouin.determinant
#check ChargeLimit.Brillouin.product
#check ChargeLimit.Brillouin.exact_log
#check ChargeLimit.Brillouin.smooth
#check ChargeLimit.Brillouin.lipschitz
#check ChargeLimit.Brillouin.tile_eq
#check ChargeLimit.Brillouin.choice
#check ChargeLimit.Brillouin.sum
#check ChargeLimit.Brillouin.mode_int
#check ChargeLimit.Brillouin.expression
#check ChargeLimit.Brillouin.sample_bound
#check ChargeLimit.Brillouin.continuity_bound
#check ChargeLimit.Brillouin.uniform
#check ChargeLimit.Brillouin.finite_limit
#check ChargeLimit.Brillouin.gap
#check ChargeLimit.Brillouin.negative
#check ChargeLimit.Brillouin.comparison
#check ChargeLimit.Brillouin.massless
#check ChargeLimit.Brillouin.continuous
#check ChargeLimit.Brillouin.moving
#check ChargeLimit.Brillouin.fixed
#check ChargeLimit.Brillouin.lower_loss
#check ChargeLimit.Brillouin.iterated
#check ChargeLimit.NearRay.kernel
#check ChargeLimit.NearRay.sharp
#check ChargeLimit.NearRay.disk
#check ChargeLimit.NearRay.backward
#check ChargeLimit.NearRay.across
#check ChargeLimit.NearRay.extrapolate
#check ChargeLimit.NearRay.witness
#check ChargeLimit.NearRay.good
#check ChargeLimit.NearRay.exact_sq
#check ChargeLimit.NearRay.transfer
#check ChargeLimit.NearRay.point
#check ChargeLimit.NearRay.grid
#check ChargeLimit.NearRay.jacobian
#check ChargeLimit.NearRay.volume_price
#check ChargeLimit.NearRay.Test.integrate
#check ChargeLimit.NearRay.Test.haar
#check ChargeLimit.NearRay.log_toll
#check ChargeLimit.OrbitPatch.gauge_dist
#check ChargeLimit.OrbitPatch.law_mean
#check ChargeLimit.OrbitPatch.unit
#check ChargeLimit.OrbitPatch.change
#check ChargeLimit.OrbitPatch.orbit
#check ChargeLimit.OrbitPatch.normalized
#check ChargeLimit.OrbitPatch.bound
#check ChargeLimit.OrbitPatch.room
#check ChargeLimit.OrbitPatch.guard_fixed
#check ChargeLimit.OrbitPatch.Room.product
#check ChargeLimit.OrbitPatch.marginal_integral
#check ChargeLimit.OrbitPatch.Room.marginal
#check ChargeLimit.OrbitPatch.compact
#check ChargeLimit.OrbitPatch.retained_le
#check ChargeLimit.OrbitPatch.source_ge
#check ChargeLimit.OrbitPatch.window
#check ChargeLimit.OrbitPatch.shift
#check ChargeLimit.OrbitPatch.Inputs.test
#check ChargeLimit.OrbitPatch.comparison
#check ChargeLimit.OrbitPatch.feasible
#check ChargeLimit.OrbitPatch.expense_le
#check ChargeLimit.OrbitPatch.law_exists
#check ChargeLimit.OrbitPatch.Law.lower
#check ChargeLimit.OrbitPatch.limit
#print axioms Cells.charge_criterion
#print axioms spin_law
#print axioms CoreDomain.core_iff
#print axioms construction_iff
#print axioms closed_adjoint
#print axioms real_supercharges
#print axioms countable_reduction
#print axioms TestFamily.batch_construction_iff
#print axioms Cells.vacuum_response
#print axioms Cells.one_entry
#print axioms forced_normalization
#print axioms normalization_unique
#print axioms CompactVectors.mixed
#print axioms CompactVectors.supercharge_core
#print axioms closed_covariance
#print axioms scalar_batches
#print axioms ChargeLimit.Physical.prior_iff
#print axioms ChargeLimit.Ordered.reconstruct_iff
#print axioms ChargeLimit.Ordered.Equivalent.charge
#print axioms ChargeLimit.Ordered.Equivalent.charge_star
#print axioms ChargeLimit.Ordered.interacting_iff_two
#print axioms ChargeLimit.Ordered.fixed_witness
#print axioms ChargeLimit.Ordered.LogSample.running
#print axioms ChargeLimit.Ordered.running_reduction
#print axioms ChargeLimit.Ordered.SignedLimits.finite_construction
#print axioms ChargeLimit.Ordered.finite_law
#print axioms ChargeLimit.Ordered.class_mass
#print axioms ChargeLimit.GNS.Dominates.spectrum
#print axioms ChargeLimit.GNS.WordMean.energy_iff
#print axioms ChargeLimit.GNS.CompactMean.fixed
#print axioms ChargeLimit.Ordered.dominated_law
#print axioms ChargeLimit.Ordered.SignedLimits.rank_construction
#print axioms ChargeLimit.Tubes.moment_kernel
#print axioms ChargeLimit.Tubes.integrate_waves
#print axioms ChargeLimit.GNS.CompactMean.rank_iff
#print axioms ChargeLimit.Tubes.spectral_continuation
#print axioms ChargeLimit.GNS.wightman_moments_iff
#print axioms ChargeLimit.Ordered.moment_criterion
#print axioms ChargeLimit.Ordered.moment_reduction
#print axioms ChargeLimit.GNS.sector_split
#print axioms ChargeLimit.GNS.SpectralMoments.split
#print axioms ChargeLimit.GNS.split_iff
#print axioms ChargeLimit.Ordered.AggregateLimit.atomic
#print axioms ChargeLimit.Ordered.aggregate_iff
#print axioms ChargeLimit.Ordered.aggregate_construction
#print axioms ChargeLimit.Ordered.aggregate_reproduction
#print axioms ChargeLimit.Tubes.ordered_limit
#print axioms ChargeLimit.Ordered.WightmanData.reflection_bound
#print axioms ChargeLimit.Ordered.WightmanData.euclidean_diagonal
#print axioms ChargeLimit.Ordered.SignedLimits.estimate_sample
#print axioms ChargeLimit.Ordered.SignedLimits.construct_euclidean
#print axioms ChargeLimit.Ordered.separated_construction
#print axioms ChargeLimit.Ordered.separated_suffices
#print axioms ChargeLimit.Free.block_kernel
#print axioms ChargeLimit.Free.same_vanish
#print axioms ChargeLimit.Free.propagator_det
#print axioms ChargeLimit.Free.wickPf_eq
#print axioms ChargeLimit.Free.pair_pfaffian
#print axioms ChargeLimit.Free.four_pfaffian
#print axioms ChargeLimit.Free.pair_eq
#print axioms ChargeLimit.Free.Probe.density_integral_pos
#print axioms ChargeLimit.Free.Probe.mean_ne
#print axioms ChargeLimit.Free.doubleMean_eq
#print axioms ChargeLimit.Free.mean_dilate
#print axioms ChargeLimit.Free.doubleMean_dilate
#print axioms ChargeLimit.Free.Probe.cluster
#print axioms ChargeLimit.Free.sample_probe
#print axioms ChargeLimit.Free.Comparison.of_matched
#print axioms ChargeLimit.Free.LatticeComparison.estimates
#print axioms ChargeLimit.Free.construct
#print axioms ChargeLimit.Free.construct_mean
#print axioms ChargeLimit.Ordered.Regulators.counted_iff
#print axioms ChargeLimit.Ordered.Regulators.bounds_iff
#print axioms ChargeLimit.Ordered.Regulators.SampleBounds.extract
#print axioms ChargeLimit.Ordered.LocalFamily.samples_iff
#print axioms ChargeLimit.Ordered.counted_signed_iff
#print axioms ChargeLimit.Ordered.sampled_criterion
#print axioms ChargeLimit.Free.construct_samples
#print axioms ChargeLimit.Free.construct_subsequence
#print axioms ChargeLimit.Finite.always_normalized
#print axioms ChargeLimit.Finite.normalized_empty
#print axioms ChargeLimit.Finite.odd_vanishes
#print axioms ChargeLimit.Finite.Parts.collapse
#print axioms ChargeLimit.Finite.average_word
#print axioms ChargeLimit.Finite.fiber_word
#print axioms ChargeLimit.Finite.Axial.symmetry
#print axioms ChargeLimit.Finite.lattice_selection
#print axioms ChargeLimit.Finite.Protected.odd_moment
#print axioms ChargeLimit.Finite.Protected.odd_mean
#print axioms ChargeLimit.Finite.protected_sequence
#print axioms ChargeLimit.GNS.Split.frame_iff
#print axioms ChargeLimit.GNS.Split.even_common
#print axioms ChargeLimit.GNS.Split.dichotomy
#print axioms ChargeLimit.GNS.AxialFrame.rank_two
#print axioms ChargeLimit.GNS.axial_rank_iff
#print axioms ChargeLimit.GNS.axial_projection_iff
#print axioms ChargeLimit.Ordered.AxialLimit.construct
#print axioms ChargeLimit.Ordered.pair_criterion
#print axioms ChargeLimit.Ordered.WightmanData.remote_cluster
#print axioms ChargeLimit.Ordered.SignedLimits.remote
#print axioms ChargeLimit.Ordered.SignedLimits.long_pair
#print axioms ChargeLimit.Ordered.AggregateLimit.remote
#print axioms ChargeLimit.Ordered.LongPair.two
#print axioms ChargeLimit.Ordered.two_scales_suffice
#print axioms ChargeLimit.Ordered.two_scales_free
#print axioms ChargeLimit.Vacua.Image.compressed
#print axioms ChargeLimit.Vacua.projection_cost
#print axioms ChargeLimit.Vacua.odd_parallel
#print axioms ChargeLimit.GNS.AxialSpan.pair
#print axioms ChargeLimit.GNS.AxialSpan.rank_two
#print axioms ChargeLimit.GNS.axial_span_iff
#print axioms ChargeLimit.Ordered.one_pair_suffices
#print axioms ChargeLimit.Vacua.rows_iff
#print axioms ChargeLimit.Vacua.family_iff
#print axioms ChargeLimit.Vacua.scalars_iff
#print axioms ChargeLimit.Vacua.Family.commute
#print axioms ChargeLimit.Spectral.Joint.integral
#print axioms ChargeLimit.Vacua.Family.mean
#print axioms ChargeLimit.Vacua.Family.second
#print axioms ChargeLimit.GNS.WordMean.sharp
#print axioms ChargeLimit.GNS.WordMean.pure
#print axioms ChargeLimit.GNS.SpectralMoments.disintegrate
#print axioms ChargeLimit.Ordered.vector_form
#print axioms ChargeLimit.GNS.WordMean.local_mean
#print axioms ChargeLimit.GNS.WordMean.spectral
#print axioms ChargeLimit.GNS.WordMean.fixed
#print axioms ChargeLimit.GNS.WordMean.vanishes
#print axioms ChargeLimit.GNS.WordMean.bounds
#print axioms ChargeLimit.GNS.WordMean.shear
#print axioms ChargeLimit.GNS.compact_law_iff
#print axioms ChargeLimit.GNS.bounded_law_iff
#print axioms ChargeLimit.Tubes.wick_test
#print axioms ChargeLimit.GNS.WordMean.joint
#print axioms ChargeLimit.GNS.WordMean.euclidean
#print axioms ChargeLimit.Ordered.MeasuredData.word
#print axioms ChargeLimit.Ordered.signed_mean_iff
#print axioms ChargeLimit.Ordered.bounded_limit_iff
#print axioms ChargeLimit.Ordered.bounded_reproduction
#print axioms ChargeLimit.Ordered.Matches.common
#print axioms ChargeLimit.Ordered.SignedLimits.mean_construction
#print axioms ChargeLimit.Ordered.AggregateLimit.bounded
#print axioms ChargeLimit.Ordered.BoundedLimit.euclidean
#print axioms ChargeLimit.Ordered.BoundedLimit.pair
#print axioms ChargeLimit.Ordered.BoundedConstruction.construct
#print axioms ChargeLimit.Free.construct_bounded
#print axioms ChargeLimit.Free.bounded_subsequence
#print axioms ChargeLimit.Vacua.defined_iff
#print axioms ChargeLimit.Vacua.bounds_of_domain
#print axioms ChargeLimit.Vacua.regular_iff
#print axioms ChargeLimit.Physical.Unseparated.spectral
#print axioms ChargeLimit.Physical.Unseparated.table
#print axioms ChargeLimit.Physical.Unseparated.tests
#print axioms ChargeLimit.GNS.WordMean.part_vector
#print axioms ChargeLimit.Vacua.Family.preserves
#print axioms ChargeLimit.GNS.WordMean.analytic
#print axioms ChargeLimit.Vacua.Family.uniform_tube
#print axioms ChargeLimit.Physical.Unseparated.resolve
#print axioms ChargeLimit.Physical.Unseparated.resolve_smooth
#print axioms ChargeLimit.Physical.insertion_iff
#print axioms ChargeLimit.Physical.Moment.Represents.charges
#print axioms ChargeLimit.Physical.Moment.Aggregate.charges_iff
#print axioms ChargeLimit.Physical.OperatorLaw.charges_iff
#print axioms ChargeLimit.Physical.OperatorLaw.restriction_iff
#print axioms ChargeLimit.Physical.OperatorLaw.descend
#print axioms ChargeLimit.Physical.OperatorLaw.physical
#print axioms ChargeLimit.Physical.Unseparated.construct
#print axioms ChargeLimit.GNS.Ward.criterion
#print axioms ChargeLimit.GNS.Ward.Tests.spectral
#print axioms ChargeLimit.GNS.Ward.counted_iff
#print axioms ChargeLimit.GNS.WordMean.ward_iff
#print axioms ChargeLimit.Ordered.ward_table
#print axioms ChargeLimit.Ordered.ward_law_iff
#print axioms ChargeLimit.Ordered.ward_limit_iff
#print axioms ChargeLimit.Ordered.WardLimit.separated
#print axioms ChargeLimit.Ordered.WardLimit.construct
#print axioms ChargeLimit.Wedge.transform_support
#print axioms ChargeLimit.Wedge.amplitude_boundary
#print axioms ChargeLimit.Wedge.turn_value
#print axioms ChargeLimit.Wedge.edge_swap
#print axioms ChargeLimit.Wedge.turn_constant
#print axioms ChargeLimit.Wedge.unique
#print axioms ChargeLimit.Wedge.amplitude_injective
#print axioms ChargeLimit.Wedge.boost_fixed
#print axioms ChargeLimit.Wedge.scalars
#print axioms ChargeLimit.Wedge.regular
#print axioms ChargeLimit.GNS.SpectralMoments.shear
#print axioms ChargeLimit.Reconstruction.controlled_iff
#print axioms ChargeLimit.Reconstruction.sample_iff
#print axioms ChargeLimit.Reconstruction.Realizes.unique
#print axioms ChargeLimit.Reconstruction.Realizes.momentum
#print axioms ChargeLimit.Reconstruction.envelope_iff
#print axioms ChargeLimit.Reconstruction.Envelope.regular
#print axioms ChargeLimit.Reconstruction.envelope_of_spectral
#print axioms ChargeLimit.Reconstruction.patch_zero
#print axioms ChargeLimit.Reconstruction.local_recovery
#print axioms ChargeLimit.Reconstruction.asymptotic_iff
#print axioms ChargeLimit.Reconstruction.Asymptotic.extract
#print axioms ChargeLimit.Reconstruction.sparse_iff
#print axioms ChargeLimit.Reconstruction.control_cofinal
#print axioms ChargeLimit.Reconstruction.Checks.extension
#print axioms ChargeLimit.Reconstruction.counted_bounds_iff
#print axioms ChargeLimit.Reconstruction.CountedBounds.extract
#print axioms ChargeLimit.Reconstruction.sampled_iff
#print axioms ChargeLimit.Reconstruction.Patch.formula
#print axioms ChargeLimit.Reconstruction.Patch.determines
#print axioms ChargeLimit.Reconstruction.Sampled.decoded_eq
#print axioms ChargeLimit.Reconstruction.sampled_bounded
#print axioms ChargeLimit.Reconstruction.charged_law_iff
#print axioms ChargeLimit.Reconstruction.Charges.construct
#print axioms ChargeLimit.Reconstruction.Sampled.construct
#print axioms ChargeLimit.Reconstruction.CountedBounds.construct
#print axioms ChargeLimit.Finite.fieldStrength_reverse
#print axioms ChargeLimit.Finite.lattice_reverse
#print axioms ChargeLimit.Finite.lattice_diagonal
#print axioms ChargeLimit.Coordinates.card_label
#print axioms ChargeLimit.Coordinates.contract_expand
#print axioms ChargeLimit.Coordinates.mixed_contract
#print axioms ChargeLimit.Coordinates.independent_exact
#print axioms ChargeLimit.Coordinates.correlation_contract
#print axioms ChargeLimit.Reconstruction.moment_relation
#print axioms ChargeLimit.Coordinates.schwinger_reduction
#print axioms ChargeLimit.Coordinates.Independent.signed
#print axioms ChargeLimit.Coordinates.independent_criterion
#print axioms ChargeLimit.Coordinates.nested_of_limits
#print axioms ChargeLimit.Coordinates.diagonal
#print axioms ChargeLimit.Coordinates.Grid.select
#print axioms ChargeLimit.Coordinates.Grid.FixedPeriods.signed
#print axioms ChargeLimit.Coordinates.Grid.Selected.aggregate
#print axioms ChargeLimit.Coordinates.Grid.FixedPeriods.construct
#print axioms ChargeLimit.Coordinates.Grid.FixedPeriods.charged
#print axioms ChargeLimit.Reflection.AnalyticKernel.positive
#print axioms ChargeLimit.Reflection.ReflectionPositive.compact
#print axioms ChargeLimit.Reflection.ReflectionPositive.boundary
#print axioms ChargeLimit.GNS.MomentumCuts.spectrum
#print axioms ChargeLimit.GNS.LocalMoments.spectral_iff
#print axioms ChargeLimit.Reconstruction.Envelope.spectral
#print axioms ChargeLimit.Reflection.reflection_iff
#print axioms ChargeLimit.Reflection.lattice_positive_iff
#print axioms ChargeLimit.Physical.Frames.conjugation_covariance
#print axioms ChargeLimit.GNS.Positive.invariant_iff
#print axioms ChargeLimit.Reconstruction.Envelope.translations
#print axioms ChargeLimit.Reconstruction.Envelope.invariant_iff
#print axioms ChargeLimit.Coordinates.canonical_antisymmetric
#print axioms ChargeLimit.Ordered.EuclideanEstimates.normalized
#print axioms ChargeLimit.Reconstruction.scheme_checks_iff
#print axioms ChargeLimit.Reconstruction.scheme_bounded_iff
#print axioms ChargeLimit.Reconstruction.scheme_charged_iff
#print axioms ChargeLimit.Reconstruction.Sampled.from_comparison
#print axioms ChargeLimit.Rotation.FixedOrder.extend
#print axioms ChargeLimit.Rotation.Crossed.extend
#print axioms ChargeLimit.Rotation.Angular.boost_row
#print axioms ChargeLimit.Rotation.Isotropic.row
#print axioms ChargeLimit.Rotation.decompose
#print axioms ChargeLimit.Rotation.Angular.lorentz
#print axioms ChargeLimit.Rotation.orient
#print axioms ChargeLimit.Tubes.Weak.edge
#print axioms ChargeLimit.Tubes.Weak.continuation
#print axioms ChargeLimit.Rotation.close_gap
#print axioms ChargeLimit.Rotation.close_rest
#print axioms ChargeLimit.Rotation.Angular.wedge
#print axioms ChargeLimit.Rotation.Angular.exchange
#print axioms ChargeLimit.Rotation.Angular.rows
#print axioms ChargeLimit.Reconstruction.Sampled.rotations
#print axioms ChargeLimit.Rotation.probes_countable
#print axioms ChargeLimit.Rotation.chart_tests_iff
#print axioms ChargeLimit.Rotation.ChartTests.rows
#print axioms ChargeLimit.Rotation.recover_fixed
#print axioms ChargeLimit.Rotation.recover_isotropic
#print axioms ChargeLimit.Rotation.slide_integral
#print axioms ChargeLimit.Rotation.face_exchange
#print axioms ChargeLimit.Rotation.recover_crossed
#print axioms ChargeLimit.Rotation.charts_iff
#print axioms ChargeLimit.Rotation.rotation_iff
#print axioms ChargeLimit.Reconstruction.euclidean_local_iff
#print axioms ChargeLimit.Reconstruction.EuclideanChecks.spectral
#print axioms ChargeLimit.Reconstruction.euclidean_bounded_iff
#print axioms ChargeLimit.Reconstruction.euclidean_charged_iff
#print axioms ChargeLimit.Reconstruction.Sampled.from_charts
#print axioms ChargeLimit.Observation.selected_iff
#print axioms ChargeLimit.Reflection.selected_grams
#print axioms ChargeLimit.Reflection.counted_reflection_iff
#print axioms ChargeLimit.GNS.average_project
#print axioms ChargeLimit.GNS.LocalMoments.sweep_limits
#print axioms ChargeLimit.GNS.LocalMoments.sweep_iff
#print axioms ChargeLimit.GNS.LocalMoments.calibrate
#print axioms ChargeLimit.Physical.TestFamily.transfer
#print axioms ChargeLimit.GNS.row_countable
#print axioms ChargeLimit.GNS.counted_vacuum_iff
#print axioms ChargeLimit.Reconstruction.small_local_iff
#print axioms ChargeLimit.Reconstruction.small_bounded_iff
#print axioms ChargeLimit.Reconstruction.small_charged_iff
#print axioms ChargeLimit.Reconstruction.SmallChecks.charged
#print axioms ChargeLimit.Reconstruction.approx_outer
#print axioms ChargeLimit.Reconstruction.finite_rows_iff
#print axioms ChargeLimit.Reconstruction.raw_ward_iff
#print axioms ChargeLimit.Reconstruction.raw_charts_iff
#print axioms ChargeLimit.Reconstruction.RawTests.along
#print axioms ChargeLimit.Reconstruction.raw_iff
#print axioms ChargeLimit.Reconstruction.RawTests.extract
#print axioms ChargeLimit.Reconstruction.RawTests.construct
#print axioms ChargeLimit.Ordered.norming
#print axioms ChargeLimit.Ordered.Panel.controls
#print axioms ChargeLimit.Ordered.Panel.finite_bounds_iff
#print axioms ChargeLimit.Feasibility.lists_iff
#print axioms ChargeLimit.Feasibility.feasible_iff
#print axioms ChargeLimit.Feasibility.criterion
#print axioms ChargeLimit.Feasibility.Feasible.construct
#print axioms ChargeLimit.Heat.Bound.transport
#print axioms ChargeLimit.Heat.Bound.exists_boundary
#print axioms ChargeLimit.Heat.Boundary.unique
#print axioms ChargeLimit.Heat.Boundary.total
#print axioms ChargeLimit.Heat.Boundary.restricted
#print axioms ChargeLimit.Heat.Boundary.identifies
#print axioms ChargeLimit.Heat.Bound.reconstruction
#print axioms ChargeLimit.Heat.Boundary.realizes
#print axioms ChargeLimit.Heat.Table.envelope
#print axioms ChargeLimit.Heat.Table.canonical
#print axioms ChargeLimit.Heat.Flow.displacement
#print axioms ChargeLimit.Heat.SmearEstimate.uniform
#print axioms ChargeLimit.Heat.SmearEstimate.point_exists
#print axioms ChargeLimit.Heat.Smeared.local_extension
#print axioms ChargeLimit.Heat.Smeared.estimate
#print axioms ChargeLimit.Heat.Smeared.bound
#print axioms ChargeLimit.Heat.Smeared.rate
#print axioms ChargeLimit.Heat.Smeared.compatibility
#print axioms ChargeLimit.Heat.Smeared.atPoint_split
#print axioms ChargeLimit.Heat.Smeared.resmear
#print axioms ChargeLimit.Heat.Smeared.atPoint_unique
#print axioms ChargeLimit.Heat.Rows.chain_heat
#print axioms ChargeLimit.Heat.Rows.kernel_bound
#print axioms ChargeLimit.Heat.integral_split
#print axioms ChargeLimit.Heat.timed_integral
#print axioms ChargeLimit.Heat.Rows.euclidean_value
#print axioms ChargeLimit.Heat.Rows.clock_integral
#print axioms ChargeLimit.Heat.BoxReads.all
#print axioms ChargeLimit.Heat.reads_iff
#print axioms ChargeLimit.Heat.Reads.table
#print axioms ChargeLimit.Heat.Reads.envelope
#print axioms ChargeLimit.Heat.Reads.sampled
#print axioms ChargeLimit.Heat.Boundary.any_edge
#print axioms ChargeLimit.Heat.Bound.product_edge
#print axioms ChargeLimit.Heat.Rows.regular_read
#print axioms ChargeLimit.Heat.Rows.run_limit
#print axioms ChargeLimit.Heat.Flow.constant
#print axioms ChargeLimit.Heat.Reflected.regular
#print axioms ChargeLimit.Heat.Reflected.pair_limit
#print axioms ChargeLimit.Heat.Reflected.vector_limit
#print axioms ChargeLimit.Heat.Reflected.gram_pair
#print axioms ChargeLimit.Heat.Reflected.positive
#print axioms ChargeLimit.Heat.Reflected.fixed_row
#print axioms ChargeLimit.Heat.Reflected.translation
#print axioms ChargeLimit.Heat.Reflected.cyclic_recovered
#print axioms ChargeLimit.Heat.Reflected.heat_pair
#print axioms ChargeLimit.Heat.Reflected.projection
#print axioms ChargeLimit.Heat.Reflected.projection_cost
#print axioms ChargeLimit.Heat.Reflected.vacuum_bounds
#print axioms ChargeLimit.Heat.Reads.hilbert
#print axioms ChargeLimit.Heat.Reads.normalized
#print axioms ChargeLimit.Heat.Reads.checks
#print axioms ChargeLimit.Heat.Reads.bounded
#print axioms ChargeLimit.Heat.Reads.charged
#print axioms ChargeLimit.Heat.Reads.interacting
#print axioms ChargeLimit.Heat.Reads.construct
#print axioms ChargeLimit.Heat.packet_zero
#print axioms ChargeLimit.Heat.packet_cauchy
#print axioms ChargeLimit.Heat.packet_bounded
#print axioms ChargeLimit.Heat.products_converge
#print axioms ChargeLimit.Heat.products_bounded
#print axioms ChargeLimit.Heat.ProductsBounded.extract
#print axioms ChargeLimit.Heat.chosen_countable
#print axioms ChargeLimit.Heat.piece_bound_iff
#print axioms ChargeLimit.Heat.piece_convergence
#print axioms ChargeLimit.Heat.same_pieces_iff
#print axioms ChargeLimit.Heat.all_products_iff
#print axioms ChargeLimit.Heat.chosen_products_iff
#print axioms ChargeLimit.Heat.ChosenProducts.all_orders
#print axioms ChargeLimit.Heat.Reflected.ward_iff
#print axioms ChargeLimit.Heat.AllProducts.charts_iff
#print axioms ChargeLimit.Heat.AllProducts.construct
#print axioms ChargeLimit.Heat.CarrierChecks.charged
#print axioms ChargeLimit.Heat.CarrierChecks.construct
#print axioms ChargeLimit.Heat.Forward.of_core
#print axioms ChargeLimit.Heat.Live.allowed
#print axioms ChargeLimit.Heat.Vanishing.realize
#print axioms ChargeLimit.Heat.symbol_quadratic
#print axioms ChargeLimit.Heat.Forward.analytic
#print axioms ChargeLimit.Heat.Forward.flow
#print axioms ChargeLimit.Heat.Forward.reflected
#print axioms ChargeLimit.Heat.Forward.fixed_space
#print axioms ChargeLimit.Heat.Forward.smear_rate
#print axioms ChargeLimit.Heat.Forward.recovery
#print axioms ChargeLimit.Heat.Forward.boundary
#print axioms ChargeLimit.Heat.Realizes.translate
#print axioms ChargeLimit.Heat.Realizes.joint
#print axioms ChargeLimit.Heat.Realizes.unique
#print axioms ChargeLimit.Heat.Realizes.forward
#print axioms ChargeLimit.Heat.forward_iff
#print axioms ChargeLimit.Heat.core_iff
#print axioms ChargeLimit.Heat.Words.operator
#print axioms ChargeLimit.Heat.Words.norm_iff
#print axioms ChargeLimit.Heat.Model.smeared
#print axioms ChargeLimit.Heat.Model.reflected_iff
#print axioms ChargeLimit.Heat.Model.bound_iff
#print axioms ChargeLimit.Heat.Model.lift_restrict
#print axioms ChargeLimit.Heat.Model.restrict_lift
#print axioms ChargeLimit.Heat.Nondegenerate.estimate
#print axioms ChargeLimit.Heat.Nondegenerate.rep
#print axioms ChargeLimit.Heat.Nondegenerate.forward
#print axioms ChargeLimit.Heat.Nondegenerate.fixed
#print axioms ChargeLimit.Heat.nondegenerate_iff
#print axioms ChargeLimit.Heat.Comparisons.test_iff
#print axioms ChargeLimit.Heat.Nondegenerate.difference
#print axioms ChargeLimit.Heat.ScalarStep.classify
#print axioms ChargeLimit.Heat.observations_embedding
#print axioms ChargeLimit.Heat.Equations.continuous_read
#print axioms ChargeLimit.Heat.ConeSymbols.differentiable
#print axioms ChargeLimit.Heat.Equations.represents
#print axioms ChargeLimit.Heat.Matches.unique
#print axioms ChargeLimit.Heat.extension_iff
#print axioms ChargeLimit.Heat.calculus_iff
#print axioms ChargeLimit.Heat.euclidean_iff
#print axioms ChargeLimit.Heat.Doubling.contract
#print axioms ChargeLimit.Heat.Gram.complete
#print axioms ChargeLimit.Heat.ShiftLaw.contract
#print axioms ChargeLimit.Heat.ShiftLaw.recovery
#print axioms ChargeLimit.Heat.ShiftLaw.criterion
#print axioms ChargeLimit.Heat.Evolution.unique
#print axioms ChargeLimit.Heat.words_iff
#print axioms ChargeLimit.Heat.Evolution.vacuum_iff
#print axioms ChargeLimit.Heat.WordInput.reflected
#print axioms ChargeLimit.Heat.GramChecks.charged
#print axioms ChargeLimit.Heat.GramChecks.construct
#print axioms ChargeLimit.Heat.Carrier.unitary_unique
#print axioms ChargeLimit.Heat.Evolution.intertwine
#print axioms ChargeLimit.Heat.Generation.test_iff
#print axioms ChargeLimit.Heat.Generation.words_iff
#print axioms ChargeLimit.Heat.Generation.intertwine
#print axioms ChargeLimit.Heat.Generation.vacuum_iff
#print axioms ChargeLimit.Heat.Generation.agree_iff
#print axioms ChargeLimit.Heat.Generation.kernel
#print axioms ChargeLimit.Heat.WordMap.data
#print axioms ChargeLimit.Heat.WordMap.checks
#print axioms ChargeLimit.Heat.Comparisons.quadratic_iff
#print axioms ChargeLimit.Heat.ShiftLaw.diagonal_iff
#print axioms ChargeLimit.Heat.energy_secant
#print axioms ChargeLimit.Heat.ShiftLaw.energy
#print axioms ChargeLimit.Heat.Tangent.mixed_bound
#print axioms ChargeLimit.Heat.Tangent.gradient
#print axioms ChargeLimit.Heat.Tangent.spatial
#print axioms ChargeLimit.Heat.Tangent.step
#print axioms ChargeLimit.Heat.Evolution.first_order
#print axioms ChargeLimit.Heat.ShiftLaw.tangent_iff
#print axioms ChargeLimit.Heat.ShiftLaw.residual
#print axioms ChargeLimit.Heat.Axes.direction
#print axioms ChargeLimit.Heat.Axes.unique
#print axioms ChargeLimit.Heat.PauliTest.step
#print axioms ChargeLimit.Heat.ShiftLaw.pauli_iff
#print axioms ChargeLimit.Heat.ShiftLaw.evolution_iff
#print axioms ChargeLimit.Heat.Flux.target_test
#print axioms ChargeLimit.Heat.Flux.positive
#print axioms ChargeLimit.Heat.Flux.Squares.half
#print axioms ChargeLimit.Heat.Flux.Reading.squares
#print axioms ChargeLimit.Heat.Flux.Test.words
#print axioms ChargeLimit.Heat.Flux.Action.Built.close
#print axioms ChargeLimit.Heat.Flux.Coordinates.real
#print axioms ChargeLimit.Heat.Flux.Action.exact_reading
#print axioms ChargeLimit.Heat.Flux.Patches.words
#print axioms ChargeLimit.Heat.Generation.pauli_iff
#print axioms ChargeLimit.Heat.Generation.flux
#print axioms ChargeLimit.Heat.Generation.patches
#print axioms ChargeLimit.Selection.LogRate.positive
#print axioms ChargeLimit.Selection.Box.balance
#print axioms ChargeLimit.Selection.Recursion.vanishes
#print axioms ChargeLimit.Selection.Matching.uniform
#print axioms ChargeLimit.Selection.Matching.vanishing
#print axioms ChargeLimit.Selection.Deficit.cutoff
#print axioms ChargeLimit.Selection.Deficit.vanishes
#print axioms ChargeLimit.Selection.bounded_subsequence
#print axioms ChargeLimit.Selection.common_costs
#print axioms ChargeLimit.Selection.Selected.energy
#print axioms ChargeLimit.Selection.Selected.further
#print axioms ChargeLimit.Selection.Matching.select
#print axioms ChargeLimit.Selection.Matching.choose
#print axioms ChargeLimit.Selection.Disk.kernel_integral
#print axioms ChargeLimit.Selection.Disk.harmonic_bound
#print axioms ChargeLimit.Selection.Disk.Cap.remove_cap
#print axioms ChargeLimit.Selection.Disk.mix
#print axioms ChargeLimit.Selection.Disk.Window.moment_bound
#print axioms ChargeLimit.Selection.Disk.Window.exponential
#print axioms ChargeLimit.Selection.Scalar.integrable
#print axioms ChargeLimit.Selection.Trial.select
#print axioms ChargeLimit.Selection.Trial.zero
#print axioms ChargeLimit.VacuumSign.predict_bound
#print axioms ChargeLimit.VacuumSign.midpoint_decrease
#print axioms ChargeLimit.VacuumSign.Hankel.all_differences
#print axioms ChargeLimit.VacuumSign.Hankel.extrapolate
#print axioms ChargeLimit.VacuumSign.Jet.remainder
#print axioms ChargeLimit.VacuumSign.predict_trace
#print axioms ChargeLimit.VacuumSign.split_bound
#print axioms ChargeLimit.VacuumSign.exponent_eq
#print axioms ChargeLimit.VacuumSign.Balance.sign
#print axioms ChargeLimit.VacuumSign.Balance.rate
#print axioms ChargeLimit.VacuumSign.cut
#print axioms ChargeLimit.VacuumSign.decay_bound
#print axioms ChargeLimit.VacuumSign.near_bound
#print axioms ChargeLimit.VacuumSign.diff_integral
#print axioms ChargeLimit.VacuumSign.far_bound
#print axioms ChargeLimit.VacuumSign.Reading.balance
#print axioms ChargeLimit.VacuumSign.Reading.sign
#print axioms ChargeLimit.VacuumSign.Reading.rate
#print axioms ChargeLimit.VacuumSign.collar_smooth
#print axioms ChargeLimit.VacuumSign.collar_compact
#print axioms ChargeLimit.VacuumSign.collar_near
#print axioms ChargeLimit.VacuumSign.edge_unique
#print axioms ChargeLimit.VacuumSign.response_trace
#print axioms ChargeLimit.VacuumSign.Shells.readout
#print axioms ChargeLimit.VacuumSign.trace_remainder
#print axioms ChargeLimit.VacuumSign.Tested.outward
#print axioms ChargeLimit.VacuumSign.Tested.energy
#print axioms ChargeLimit.VacuumSign.Tested.rate
#print axioms ChargeLimit.VacuumSign.quadratic
#print axioms ChargeLimit.VacuumSign.corr_scale
#print axioms ChargeLimit.VacuumSign.Shape.window
#print axioms ChargeLimit.VacuumSign.fixed_shape
#print axioms ChargeLimit.VacuumSign.pair_corr
#print axioms ChargeLimit.VacuumSign.pair_panel
#print axioms ChargeLimit.VacuumSign.Inversion.reflected
#print axioms ChargeLimit.VacuumSign.pulse_limit
#print axioms ChargeLimit.VacuumSign.Smeared.hankel
#print axioms ChargeLimit.VacuumSign.Inversion.pair_eq
#print axioms ChargeLimit.VacuumSign.Inversion.hankel
#print axioms ChargeLimit.VacuumSign.reflection_limit
#print axioms ChargeLimit.VacuumSign.odd_jet
#print axioms ChargeLimit.VacuumSign.Separated.tested
#print axioms ChargeLimit.VacuumSign.Separated.sign
#print axioms ChargeLimit.VacuumSign.Separated.rate
#print axioms ChargeLimit.VacuumSign.Calibration.sign
#print axioms ChargeLimit.VacuumSign.Calibration.zero
#print axioms ChargeLimit.VacuumSign.Measured.sign
#print axioms ChargeLimit.VacuumSign.Measured.decay
#print axioms ChargeLimit.VacuumSign.diagonal_runs
#print axioms ChargeLimit.VacuumSign.Sources.sign
#print axioms ChargeLimit.VacuumSign.Sources.joint
#print axioms ChargeLimit.VacuumSign.Sources.select
#print axioms ChargeLimit.VacuumSign.Joint.resolve
#print axioms ChargeLimit.VacuumSign.Sources.resolved
#print axioms ChargeLimit.VacuumSign.Sources.zero
#print axioms ChargeLimit.Flat.current_bound
#print axioms ChargeLimit.Flat.WordKernel.extrapolate
#print axioms ChargeLimit.Flat.WordKernel.bound
#print axioms ChargeLimit.Flat.MatrixTest.point
#print axioms ChargeLimit.Flat.mixed_bound
#print axioms ChargeLimit.Flat.side_elimination
#print axioms ChargeLimit.Flat.mixed_ward
#print axioms ChargeLimit.Flat.ward
#print axioms ChargeLimit.Flat.current_estimate
#print axioms ChargeLimit.Flat.primitive_bound
#print axioms ChargeLimit.Flat.Band.primitive
#print axioms ChargeLimit.Flat.Annular.band
#print axioms ChargeLimit.Flat.weight_mass
#print axioms ChargeLimit.Flat.boundary_bound
#print axioms ChargeLimit.Flat.scaled_gradient
#print axioms ChargeLimit.Flat.fixed_gradient
#print axioms ChargeLimit.Flat.Average.spread_unit
#print axioms ChargeLimit.Flat.Average.inside
#print axioms ChargeLimit.Flat.spread_gradient
#print axioms ChargeLimit.Flat.TwoSided.kernel
#print axioms ChargeLimit.Flat.TwoSided.sum_pair
#print axioms ChargeLimit.Flat.Oriented.polarized
#print axioms ChargeLimit.Flat.Thin.zero
#print axioms ChargeLimit.Flat.measured
#print axioms ChargeLimit.Flat.selected
#print axioms ChargeLimit.Flat.complex_measured
#print axioms ChargeLimit.Flat.WeakSlab.strong
#print axioms ChargeLimit.Flat.TestedWord.thin
#print axioms ChargeLimit.Flat.TestedWord.vanish
#print axioms ChargeLimit.Flat.Components.vanish
#print axioms ChargeLimit.Heat.Jets.Motion.sym_time
#print axioms ChargeLimit.Heat.Jets.Motion.sym_space
#print axioms ChargeLimit.Heat.Jets.Motion.from_flux
#print axioms ChargeLimit.Heat.Jets.Motion.square
#print axioms ChargeLimit.Heat.Jets.Motion.iterate
#print axioms ChargeLimit.Heat.Jets.Motion.estimate
#print axioms ChargeLimit.Heat.Jets.Motion.factorial
#print axioms ChargeLimit.Heat.Jets.expansion
#print axioms ChargeLimit.Heat.Jets.analytic
#print axioms ChargeLimit.Heat.Jets.identity
#print axioms ChargeLimit.Heat.Jets.Motion.right
#print axioms ChargeLimit.Heat.Jets.Motion.left
#print axioms ChargeLimit.Heat.Gaps.propagate
#print axioms ChargeLimit.Heat.Gaps.middle
#print axioms ChargeLimit.Heat.Gaps.induction
#print axioms ChargeLimit.Heat.Gaps.Calculus.positive
#print axioms ChargeLimit.Heat.Gaps.Insert.system
#print axioms ChargeLimit.Heat.Gaps.System.ward
#print axioms ChargeLimit.Heat.Gaps.System.mates
#print axioms ChargeLimit.Heat.Gaps.System.pauli
#print axioms ChargeLimit.Heat.Gaps.System.words
#print axioms ChargeLimit.Heat.Gaps.recover_points
#print axioms ChargeLimit.Heat.Gaps.recover_gaps
#print axioms ChargeLimit.Heat.Gaps.place_line
#print axioms ChargeLimit.Heat.Gaps.turn_det
#print axioms ChargeLimit.Heat.Gaps.turn_norm
#print axioms ChargeLimit.Heat.Gaps.distinct
#print axioms ChargeLimit.Heat.Gaps.Turns.plane
#print axioms ChargeLimit.Heat.Gaps.Vanishes.distinct
#print axioms ChargeLimit.Heat.Gaps.Data.slice
#print axioms ChargeLimit.Heat.Gaps.Data.laws
#print axioms ChargeLimit.Heat.Gaps.Data.selected
#print axioms ChargeLimit.Heat.Paired.zero
#print axioms ChargeLimit.Heat.Paired.commutes
#print axioms ChargeLimit.Heat.Paired.maximal
#print axioms ChargeLimit.Heat.Paired.closed_adjoint
#print axioms ChargeLimit.Heat.Gaps.Calculus.energy
#print axioms ChargeLimit.Heat.Gaps.Calculus.half_order
#print axioms ChargeLimit.Heat.Gaps.Calculus.maximal
#print axioms ChargeLimit.Heat.Gaps.Expression.regular
#print axioms ChargeLimit.Heat.Gaps.Expression.maximal
#print axioms ChargeLimit.Heat.Gaps.Expression.closed_adjoint
#print axioms ChargeLimit.Heat.Gaps.Expression.selfadjoint
#print axioms ChargeLimit.Heat.Gaps.Expression.momentum
#print axioms ChargeLimit.Heat.Evolution.word_derivative
#print axioms ChargeLimit.Heat.Evolution.generator
#print axioms ChargeLimit.Heat.Evolution.domain
#print axioms ChargeLimit.Heat.Evolution.generator_value
#print axioms ChargeLimit.Heat.Gaps.Expression.intersection
#print axioms ChargeLimit.Heat.Gaps.Expression.same_closure
#print axioms ChargeLimit.Heat.Gaps.Expression.formal
#print axioms ChargeLimit.Heat.Gaps.Calculus.mixed
#print axioms ChargeLimit.Heat.Gaps.Calculus.inverse
#print axioms ChargeLimit.Heat.Evolution.smooth_iff
#print axioms ChargeLimit.Heat.Evolution.preserves
#print axioms ChargeLimit.Heat.Evolution.momentum
#print axioms ChargeLimit.Heat.Gaps.Calculus.pure
#print axioms ChargeLimit.Heat.Gaps.Calculus.polynomial_central
#print axioms ChargeLimit.Heat.Evolution.time_graph
#print axioms ChargeLimit.Heat.Evolution.translation_iff
#print axioms ChargeLimit.Heat.Evolution.covariant
#print axioms ChargeLimit.Heat.Evolution.ground
#print axioms ChargeLimit.Heat.Evolution.kernel
#print axioms ChargeLimit.Heat.ShiftLaw.faithful
#print axioms ChargeLimit.Heat.ShiftLaw.one_level
#print axioms ChargeLimit.Heat.Gaps.three_rays_iff
#print axioms ChargeLimit.Heat.Gaps.one_ray_iff
#print axioms ChargeLimit.Heat.Gaps.Calculus.form_domain
#print axioms ChargeLimit.Heat.Gaps.Calculus.secant
#print axioms ChargeLimit.Heat.Gaps.Calculus.slope
#print axioms ChargeLimit.Heat.Gaps.Calculus.diverges
#print axioms ChargeLimit.Heat.Evolution.form_invariant
#print axioms ChargeLimit.Heat.Evolution.form_norm
#print axioms ChargeLimit.Heat.Evolution.form_derivative
#print axioms ChargeLimit.Heat.Evolution.form_mixed
#print axioms ChargeLimit.Heat.Evolution.form_pure
#print axioms ChargeLimit.Heat.Gaps.Expression.at_heat
#print axioms ChargeLimit.Heat.Gaps.Expression.separated
#print axioms ChargeLimit.Heat.Bridge.compare_iff
#print axioms ChargeLimit.Heat.Bridge.Placement.translates
#print axioms ChargeLimit.Heat.Bridge.Placement.momentum
#print axioms ChargeLimit.Heat.Bridge.Placement.trace
#print axioms ChargeLimit.Heat.Bridge.Placement.schwartz
#print axioms ChargeLimit.Heat.Bridge.Placement.joint
#print axioms ChargeLimit.Heat.Bridge.Placement.algebra
#print axioms ChargeLimit.Heat.Bridge.Placement.algebra_zero
#print axioms ChargeLimit.Heat.Bridge.Placement.charges
#print axioms ChargeLimit.Heat.Bridge.ward
#print axioms ChargeLimit.Heat.Bridge.complete
#print axioms ChargeLimit.Heat.Bridge.Checks.construct
#print axioms ChargeLimit.Heat.Bridge.probe_iff
#print axioms ChargeLimit.Heat.Bridge.spin_iff
#print axioms ChargeLimit.Heat.Bridge.single_ray_iff
#print axioms ChargeLimit.Heat.Bridge.list_iff
#print axioms ChargeLimit.Heat.Bridge.counted_iff
#print axioms ChargeLimit.Heat.Bridge.Counted.construct
#print axioms ChargeLimit.Heat.Period.extract
#print axioms ChargeLimit.Heat.Period.GramTest.limit
#print axioms ChargeLimit.Heat.Period.Panels.extract
#print axioms ChargeLimit.Heat.Period.ReadsGram.calculus_iff
#print axioms ChargeLimit.Heat.Period.ReadsGram.matrix
#print axioms ChargeLimit.Heat.Period.ReadsGram.flat
#print axioms ChargeLimit.Heat.Period.Record.result
#print axioms ChargeLimit.Heat.Period.Bounds.extract
#print axioms ChargeLimit.Heat.Period.Bounds.refine
#print axioms ChargeLimit.Heat.Period.Clusters.full
#print axioms ChargeLimit.Heat.Period.Supply.full
#print axioms ChargeLimit.Heat.Period.Supply.synchronize
#print axioms ChargeLimit.Heat.Period.simultaneous_ae
#print axioms ChargeLimit.Heat.Period.simultaneous_exists
#print axioms ChargeLimit.Coordinates.Track.threshold_iff
#print axioms ChargeLimit.Coordinates.Track.all_periods
#print axioms ChargeLimit.Coordinates.panel_bound
#print axioms ChargeLimit.Heat.Mesh.track_iff
#print axioms ChargeLimit.Heat.Mesh.tight_iff
#print axioms ChargeLimit.Heat.Mesh.joint_iff
#print axioms ChargeLimit.Heat.Mesh.robust_iff
#print axioms ChargeLimit.Heat.Mesh.robust_heat_iff
#print axioms ChargeLimit.Heat.Mesh.Signed.threshold
#print axioms ChargeLimit.Heat.Mesh.Signed.each_period
#print axioms ChargeLimit.Coordinates.Example.iterated
#print axioms ChargeLimit.Coordinates.Example.finite_support
#print axioms ChargeLimit.Coordinates.Example.unbounded
#print axioms ChargeLimit.Coordinates.Example.impossible
#print axioms ChargeLimit.Heat.Assembly.Ensemble.keep
#print axioms ChargeLimit.Heat.Assembly.shared
#print axioms ChargeLimit.Heat.Assembly.pure_iff
#print axioms ChargeLimit.Heat.Assembly.component_iff
#print axioms ChargeLimit.Heat.Assembly.counted
#print axioms ChargeLimit.Heat.Assembly.ensemble
#print axioms ChargeLimit.Heat.Assembly.Fit.retain
#print axioms ChargeLimit.Heat.Assembly.Inputs.achieve
#print axioms ChargeLimit.Heat.Assembly.Achieved.realized
#print axioms ChargeLimit.Heat.Assembly.TrialChecks.realized_ae
#print axioms ChargeLimit.Heat.Assembly.TrialChecks.realize
#print axioms ChargeLimit.Heat.Assembly.TrialChecks.construct
#print axioms ChargeLimit.Contact.average_fiber
#print axioms ChargeLimit.Contact.Rule.unique
#print axioms ChargeLimit.Contact.wick_add
#print axioms ChargeLimit.Contact.wick_pair
#print axioms ChargeLimit.Contact.transport
#print axioms ChargeLimit.Contact.rotate_apply
#print axioms ChargeLimit.Contact.rotate_four
#print axioms ChargeLimit.Contact.anomalous
#print axioms ChargeLimit.Contact.integral_invariant
#print axioms ChargeLimit.Contact.complete_fold
#print axioms ChargeLimit.Contact.words_integrable
#print axioms ChargeLimit.Contact.ordered
#print axioms ChargeLimit.Contact.selection
#print axioms ChargeLimit.Contact.hierarchy_invariant
#print axioms ChargeLimit.Contact.axial_pair
#print axioms ChargeLimit.Contact.local_energy
#print axioms ChargeLimit.Contact.density_continuous
#print axioms ChargeLimit.Contact.coincident_eq
#print axioms ChargeLimit.Contact.measured_pos
#print axioms ChargeLimit.Contact.measured_le
#print axioms ChargeLimit.Contact.diagonal_formula
#print axioms ChargeLimit.Contact.literal_positive
#print axioms ChargeLimit.Contact.distinct_extensions
#print axioms ChargeLimit.Cubes.estimate
#print axioms ChargeLimit.Cubes.Scaling.uniform
#print axioms ChargeLimit.Cubes.Scaling.converges
#print axioms ChargeLimit.Cubes.repeat_isometry
#print axioms ChargeLimit.Cubes.restrict
#print axioms ChargeLimit.Cubes.probe_compact
#print axioms ChargeLimit.Cubes.probe_detects
#print axioms ChargeLimit.Contact.measured_constant
#print axioms ChargeLimit.Contact.homogeneous
#print axioms ChargeLimit.Contact.scaled
#print axioms ChargeLimit.Contact.Protected.distribution
#print axioms ChargeLimit.Contact.Protected.detect
#print axioms ChargeLimit.Contact.Protected.iff
#print axioms ChargeLimit.Contact.Protected.probe_iff
#print axioms ChargeLimit.Contact.prescribe
#print axioms ChargeLimit.Contact.Protected.small
#print axioms ChargeLimit.Contact.Protected.unscaled
#print axioms ChargeLimit.Contact.Protected.realize
#print axioms ChargeLimit.Contact.retune
#print axioms ChargeLimit.Contact.trajectories
#print axioms ChargeLimit.Contact.Channel.limit
#print axioms ChargeLimit.Contact.Channel.criterion
#print axioms ChargeLimit.Contact.obstruction
#print axioms ChargeLimit.Cubes.Scaling.strong
#print axioms ChargeLimit.Cubes.Scaling.along
#print axioms ChargeLimit.Contact.delta_ne
#print axioms ChargeLimit.Contact.Protected.strong
#print axioms ChargeLimit.Contact.Protected.classify
#print axioms ChargeLimit.Contact.Channel.strong
#print axioms ChargeLimit.Cubes.slope_integral
#print axioms ChargeLimit.Cubes.scan_integral
#print axioms ChargeLimit.Cubes.no_tail
#print axioms ChargeLimit.Cubes.high_order
#print axioms ChargeLimit.Cubes.error_le
#print axioms ChargeLimit.Cubes.Scaling.fast
#print axioms ChargeLimit.Cubes.Scaling.compact
#print axioms ChargeLimit.Contact.finite_part
#print axioms ChargeLimit.Contact.classify_subtraction
#print axioms ChargeLimit.Contact.Exact.subtracts
#print axioms ChargeLimit.Contact.Exact.local_uniform
#print axioms ChargeLimit.Contact.Exact.compact
#print axioms ChargeLimit.Contact.Protected.exact
#print axioms ChargeLimit.Contact.Channel.exact
#print axioms ChargeLimit.Contact.Blind.seed_gap
#print axioms ChargeLimit.Contact.Blind.shrink_gap
#print axioms ChargeLimit.Contact.Blind.beyond
#print axioms ChargeLimit.Contact.common_order
#print axioms ChargeLimit.Contact.Exact.necessary
#print axioms ChargeLimit.Contact.Exact.extract
#print axioms ChargeLimit.Contact.Exact.finite
#print axioms ChargeLimit.Contact.Exact.pointwise
#print axioms ChargeLimit.Contact.Exact.strong_iff
#print axioms ChargeLimit.Contact.Exact.cauchy_iff
#print axioms ChargeLimit.Contact.Exact.admits
#print axioms ChargeLimit.Contact.Exact.unbounded
#print axioms ChargeLimit.Contact.Slow.sharp
#print axioms ChargeLimit.Contact.moderate_of_length
#print axioms ChargeLimit.Contact.Protected.mesh
#print axioms ChargeLimit.Contact.Protected.engineering
#print axioms ChargeLimit.Contact.compatible
#print axioms ChargeLimit.Haar.put_law
#print axioms ChargeLimit.Haar.Chart.read_law
#print axioms ChargeLimit.Haar.Chart.joint
#print axioms ChargeLimit.Haar.six
#print axioms ChargeLimit.Haar.coarse_law
#print axioms ChargeLimit.Haar.joint_law
#print axioms ChargeLimit.Haar.retain_rebuild
#print axioms ChargeLimit.Haar.rebuild_law
#print axioms ChargeLimit.Haar.disintegrate
#print axioms ChargeLimit.Haar.action_pos_iff
#print axioms ChargeLimit.Haar.regular
#print axioms ChargeLimit.Haar.window
#print axioms ChargeLimit.Haar.vacuum_eq_weight
#print axioms ChargeLimit.Haar.vacuum_free
#print axioms ChargeLimit.Haar.numerator
#print axioms ChargeLimit.Haar.reduced_ne
#print axioms ChargeLimit.Haar.both_words
#print axioms ChargeLimit.Haar.table_eq
#print axioms ChargeLimit.Haar.transfer
#print axioms ChargeLimit.Haar.mean_one
#print axioms ChargeLimit.Haar.mean_positive
#print axioms ChargeLimit.Haar.mean_sum
#print axioms ChargeLimit.Haar.mean_mono
#print axioms ChargeLimit.Plaquette.positive
#print axioms ChargeLimit.Plaquette.nonsingular
#print axioms ChargeLimit.Plaquette.full_rank
#print axioms ChargeLimit.Plaquette.quadratic
#print axioms ChargeLimit.Plaquette.isolate
#print axioms ChargeLimit.Plaquette.contract
#print axioms ChargeLimit.Plaquette.expectation_pair
#print axioms ChargeLimit.Plaquette.strict
#print axioms ChargeLimit.Plaquette.bounded
#print axioms ChargeLimit.Plaquette.block_positive
#print axioms ChargeLimit.Plaquette.constant
#print axioms ChargeLimit.Plaquette.upper_entry
#print axioms ChargeLimit.Plaquette.lower_entry
#print axioms ChargeLimit.Plaquette.scaled
#print axioms ChargeLimit.Plaquette.Chiral.expand
#print axioms ChargeLimit.Plaquette.twoPoint_eq
#print axioms ChargeLimit.Plaquette.twoPoint_alt
#print axioms ChargeLimit.Plaquette.twoPoint_rank
#print axioms ChargeLimit.Plaquette.transported_det
#print axioms ChargeLimit.Plaquette.transported_unit
#print axioms ChargeLimit.Plaquette.mixed_formula
#print axioms ChargeLimit.Plaquette.Sector.exact
#print axioms ChargeLimit.Plaquette.Sector.admits
#print axioms ChargeLimit.Plaquette.Sector.strong_iff
#print axioms ChargeLimit.Plaquette.Sector.unsubtracted
#print axioms ChargeLimit.Plaquette.Sector.cauchy_iff
#print axioms ChargeLimit.Skew.peel
#print axioms ChargeLimit.Skew.decompose
#print axioms ChargeLimit.Skew.congruence
#print axioms ChargeLimit.Plaquette.synthesize
#print axioms ChargeLimit.Plaquette.synthesize_scaled
#print axioms ChargeLimit.Plaquette.program_iff
#print axioms ChargeLimit.Plaquette.probe_recovers
#print axioms ChargeLimit.Plaquette.prescribed
#print axioms ChargeLimit.Plaquette.Achieves.sector
#print axioms ChargeLimit.Plaquette.Achieves.samples
#print axioms ChargeLimit.Plaquette.Achieves.active
#print axioms ChargeLimit.Plaquette.Achieves.ordered_zero
#print axioms ChargeLimit.Plaquette.Achieves.completed
#print axioms ChargeLimit.Plaquette.exact_range
#print axioms ChargeLimit.Plaquette.pointwise_range
#print axioms ChargeLimit.Minor.compare
#print axioms ChargeLimit.Minor.orientation
#print axioms ChargeLimit.Minor.determinant
#print axioms ChargeLimit.Minor.norm_sq
#print axioms ChargeLimit.Minor.det_bound
#print axioms ChargeLimit.Minor.vacuum_bound
#print axioms ChargeLimit.Minor.physical
#print axioms ChargeLimit.Minor.massless_bound
#print axioms ChargeLimit.Minor.insert
#print axioms ChargeLimit.Minor.replace_bound
#print axioms ChargeLimit.Minor.fill_exact
#print axioms ChargeLimit.Minor.fill_alt
#print axioms ChargeLimit.Minor.fill_bound
#print axioms ChargeLimit.Minor.word_ratio
#print axioms ChargeLimit.Minor.word_sq
#print axioms ChargeLimit.Minor.word_bound
#print axioms ChargeLimit.Minor.gluinos
#print axioms ChargeLimit.Minor.massless_words
#print axioms ChargeLimit.Minor.unitary_words
#print axioms ChargeLimit.Minor.hadamard
#print axioms ChargeLimit.Minor.products
#print axioms ChargeLimit.Minor.Cover.bound
#print axioms ChargeLimit.Minor.bilinear_cover
#print axioms ChargeLimit.Minor.strength_cover
#print axioms ChargeLimit.Minor.words_cover
#print axioms ChargeLimit.Minor.words_bound
#print axioms ChargeLimit.Minor.pf_bound
#print axioms ChargeLimit.Minor.comparison
#print axioms ChargeLimit.Minor.one_le_loss
#print axioms ChargeLimit.Minor.numerator
#print axioms ChargeLimit.Minor.expectation_bound
#print axioms ChargeLimit.Minor.labels_bound
#print axioms ChargeLimit.Minor.correlation
#print axioms ChargeLimit.Minor.uniform
#print axioms ChargeLimit.Minor.vanishes
#print axioms ChargeLimit.Pressure.det_exp
#print axioms ChargeLimit.Pressure.norm_seven
#print axioms ChargeLimit.Pressure.deficit
#print axioms ChargeLimit.Pressure.directed_sum
#print axioms ChargeLimit.Pressure.disjoint
#print axioms ChargeLimit.Pressure.wilson_exact
#print axioms ChargeLimit.Pressure.overlap_upper
#print axioms ChargeLimit.Pressure.vacuum_decay
#print axioms ChargeLimit.Pressure.fermionic_gap
#print axioms ChargeLimit.Pressure.loss_lower
#print axioms ChargeLimit.Pressure.residual_ge
#print axioms ChargeLimit.Pressure.pure_loss
#print axioms ChargeLimit.Pressure.superpolynomial
#print axioms ChargeLimit.MassBound.det_mono
#print axioms ChargeLimit.MassBound.determinant_le
#print axioms ChargeLimit.MassBound.mass_mono
#print axioms ChargeLimit.MassBound.scale_weight
#print axioms ChargeLimit.MassBound.fill_weight
#print axioms ChargeLimit.MassBound.word_weight
#print axioms ChargeLimit.MassBound.hadamard
#print axioms ChargeLimit.MassBound.products
#print axioms ChargeLimit.MassBound.physical_gram
#print axioms ChargeLimit.MassBound.physical_weight
#print axioms ChargeLimit.MassBound.vacuum_mono
#print axioms ChargeLimit.MassBound.compare_reading
#print axioms ChargeLimit.Minor.bilinear_priced
#print axioms ChargeLimit.Minor.strength_priced
#print axioms ChargeLimit.MassBound.words
#print axioms ChargeLimit.MassBound.oriented
#print axioms ChargeLimit.MassBound.partition_continuous
#print axioms ChargeLimit.MassBound.range_ratio
#print axioms ChargeLimit.MassBound.interpolate
#print axioms ChargeLimit.MassBound.numerator
#print axioms ChargeLimit.MassBound.normalized
#print axioms ChargeLimit.MassBound.improves
#print axioms ChargeLimit.MassBound.labels
#print axioms ChargeLimit.MassBound.correlation
#print axioms ChargeLimit.MassBound.uniform
#print axioms ChargeLimit.MassBound.vanishes
#print axioms ChargeLimit.MassBound.spectrum
#print axioms ChargeLimit.MassBound.weight_gap
#print axioms ChargeLimit.MassBound.vacuum_gap
#print axioms ChargeLimit.MassBound.partition_gap
#print axioms ChargeLimit.MassBound.ratio_gap
#print axioms ChargeLimit.MassBound.ratio_lower
#print axioms ChargeLimit.MassBound.ratio_strict
#print axioms ChargeLimit.MassBound.log_gap
#print axioms ChargeLimit.MassBound.required_scale
#print axioms ChargeLimit.MassBound.unique_mass
#print axioms ChargeLimit.MassBound.slope
#print axioms ChargeLimit.MassBound.obstruction
#print axioms ChargeLimit.MassBound.unmixed
#print axioms ChargeLimit.MassBound.bill_expand
#print axioms ChargeLimit.MassBound.window_upper
#print axioms ChargeLimit.MassBound.window_necessary
#print axioms ChargeLimit.MassBound.sufficient
#print axioms ChargeLimit.MassBound.window_iff
#print axioms ChargeLimit.Ultraviolet.witness
#print axioms ChargeLimit.Ultraviolet.finite_read
#print axioms ChargeLimit.Ultraviolet.scaled_read
#print axioms ChargeLimit.Ultraviolet.signal
#print axioms ChargeLimit.Ultraviolet.locate
#print axioms ChargeLimit.Ultraviolet.separated_sites
#print axioms ChargeLimit.Ultraviolet.nested_sites
#print axioms ChargeLimit.Ultraviolet.must_grow
#print axioms ChargeLimit.Ultraviolet.separated_growth
#print axioms ChargeLimit.Ultraviolet.absolute_growth
#print axioms ChargeLimit.Ultraviolet.bare_growth
#print axioms ChargeLimit.Ultraviolet.nested_growth
#print axioms ChargeLimit.Ultraviolet.annulus
#print axioms ChargeLimit.Ultraviolet.necessary
#print axioms ChargeLimit.Ultraviolet.grid_necessary
#print axioms ChargeLimit.Ultraviolet.power
#print axioms ChargeLimit.Ultraviolet.from_ordered
#print axioms ChargeLimit.Ultraviolet.estimates
#print axioms ChargeLimit.Sector.phase_ext
#print axioms ChargeLimit.Sector.letter
#print axioms ChargeLimit.Sector.Homogeneous.support
#print axioms ChargeLimit.Sector.vacuum
#print axioms ChargeLimit.Sector.word_charge
#print axioms ChargeLimit.Sector.expansion
#print axioms ChargeLimit.Sector.weighted_sum
#print axioms ChargeLimit.Sector.support
#print axioms ChargeLimit.Sector.integrable
#print axioms ChargeLimit.Sector.formula
#print axioms ChargeLimit.Sector.pure
#print axioms ChargeLimit.Sector.theta
#print axioms ChargeLimit.Sector.vacuum_source
#print axioms ChargeLimit.Sector.theta_vacuum
#print axioms ChargeLimit.Sector.smear
#print axioms ChargeLimit.Sector.ordered_theta
#print axioms ChargeLimit.Sector.ordered_sum
#print axioms ChargeLimit.Sector.orthogonal
#print axioms ChargeLimit.Sector.recover
#print axioms ChargeLimit.Sector.ordered_recover
#print axioms ChargeLimit.Sector.outside
#print axioms ChargeLimit.Sector.Degree.contracted
#print axioms ChargeLimit.Sector.Degree.index_bound
#print axioms ChargeLimit.Sector.Degree.literal
#print axioms ChargeLimit.Sector.action_add
#print axioms ChargeLimit.Sector.action_join
#print axioms ChargeLimit.Sector.action_read
#print axioms ChargeLimit.Sector.calculus_mul
#print axioms ChargeLimit.Sector.calculus_angle
#print axioms ChargeLimit.Sector.calculus_sector
#print axioms ChargeLimit.Sector.calculus_read
#print axioms ChargeLimit.Sector.measured_integrable
#print axioms ChargeLimit.Sector.measured_eq
#print axioms ChargeLimit.Sector.measured_theta
#print axioms ChargeLimit.Sector.measured_sector
#print axioms ChargeLimit.Sector.resolution
#print axioms ChargeLimit.Sector.literal_recover
#print axioms ChargeLimit.Sector.literal_ordered
#print axioms ChargeLimit.Sector.literal_unweighted
#print axioms ChargeLimit.Sector.observed_sum
#print axioms ChargeLimit.Sector.sector_limits
#print axioms ChargeLimit.Sector.criterion
#print axioms ChargeLimit.Sector.uniform
#print axioms ChargeLimit.Sector.uniform_theta
#print axioms ChargeLimit.Sector.series_deriv
#print axioms ChargeLimit.Sector.derivatives
#print axioms ChargeLimit.Sector.at_zero
#print axioms ChargeLimit.Sector.measured_zero
#print axioms ChargeLimit.Sector.short_orthogonal
#print axioms ChargeLimit.Sector.short_recover
#print axioms ChargeLimit.Sector.short_le
#print axioms ChargeLimit.Sector.compressed
#print axioms ChargeLimit.Sector.same_recovery
#print axioms ChargeLimit.Sector.eigenvector
#print axioms ChargeLimit.Sector.lagrange_pick
#print axioms ChargeLimit.Sector.matrix_action
#print axioms ChargeLimit.Sector.matrix_recovery
#print axioms ChargeLimit.Sector.stable_of_respects
#print axioms ChargeLimit.Sector.Stable.limit
#print axioms ChargeLimit.Sector.Stable.samples
#print axioms ChargeLimit.Sector.Stable.agrees
#print axioms ChargeLimit.Sector.Stable.response_limit
#print axioms ChargeLimit.Sector.Stable.unit
#print axioms ChargeLimit.Sector.Stable.action
#print axioms ChargeLimit.Sector.Stable.eigen
#print axioms ChargeLimit.Sector.sharp_support
#print axioms ChargeLimit.Sector.low
#print axioms ChargeLimit.Sector.strength_pair
#print axioms ChargeLimit.Sector.Respects.ordered
#print axioms ChargeLimit.Sector.pure_limit
#print axioms ChargeLimit.LatticeWard.variation_sum
#print axioms ChargeLimit.LatticeWard.strength
#print axioms ChargeLimit.LatticeWard.one_site
#print axioms ChargeLimit.LatticeWard.product
#print axioms ChargeLimit.LatticeWard.away
#print axioms ChargeLimit.LatticeWard.marked_tame
#print axioms ChargeLimit.LatticeWard.contact_sum
#print axioms ChargeLimit.LatticeWard.profile_contacts
#print axioms ChargeLimit.LatticeWard.change
#print axioms ChargeLimit.LatticeWard.response_identity
#print axioms ChargeLimit.LatticeWard.balance
#print axioms ChargeLimit.LatticeWard.summation
#print axioms ChargeLimit.LatticeWard.ward
#print axioms ChargeLimit.LatticeWard.constant
#print axioms ChargeLimit.LatticeWard.disjoint
#print axioms ChargeLimit.LatticeWard.probe_zero
#print axioms ChargeLimit.LatticeWard.pair_coupled
#print axioms ChargeLimit.LatticeWard.flux_jump
#print axioms ChargeLimit.LatticeWard.joint
#print axioms ChargeLimit.LatticeWard.common_panel
#print axioms ChargeLimit.LatticeWard.small_shift
#print axioms ChargeLimit.LatticeWard.secant_limit
#print axioms ChargeLimit.LatticeWard.moving_error
#print axioms ChargeLimit.LatticeWard.moving
#print axioms ChargeLimit.LatticeWard.sample_shift
#print axioms ChargeLimit.LatticeWard.edge_limit
#print axioms ChargeLimit.LatticeWard.breaking_limit
#print axioms ChargeLimit.LatticeWard.breaking_iff
#print axioms ChargeLimit.LatticeWard.at_order
#print axioms ChargeLimit.LatticeWard.diff_box
#print axioms ChargeLimit.LatticeWard.derivative_probe
#print axioms ChargeLimit.LatticeWard.sample_diff
#print axioms ChargeLimit.LatticeWard.response_node
#print axioms ChargeLimit.LatticeWard.at_height
#print axioms ChargeLimit.LatticeWard.gradient
#print axioms ChargeLimit.LatticeWard.boundary
#print axioms ChargeLimit.LatticeWard.wick_current
#print axioms ChargeLimit.LatticeWard.recover_height
#print axioms ChargeLimit.LatticeWard.height_limit
#print axioms ChargeLimit.LatticeWard.amplitude_eq
#print axioms ChargeLimit.LatticeWard.pairing_eq
#print axioms ChargeLimit.LatticeWard.square_eq
#print axioms ChargeLimit.LatticeWard.square_norm
#print axioms ChargeLimit.LatticeWard.detect
#print axioms ChargeLimit.LatticeWard.character
#print axioms ChargeLimit.LatticeWard.square_agrees
#print axioms ChargeLimit.LatticeWard.original_iff
#print axioms ChargeLimit.LatticeWard.from_original
#print axioms ChargeLimit.LatticeWard.phase_translate
#print axioms ChargeLimit.LatticeWard.differentiated_wave
#print axioms ChargeLimit.LatticeWard.wave_derivative
#print axioms ChargeLimit.LatticeWard.shifted_derivative
#print axioms ChargeLimit.LatticeWard.centered
#print axioms ChargeLimit.LatticeWard.wave_across
#print axioms ChargeLimit.LatticeWard.mixed_limit
#print axioms ChargeLimit.LatticeWard.mixed_zero
#print axioms ChargeLimit.LatticeWard.score_limit
#print axioms ChargeLimit.LatticeWard.score_nonneg
#print axioms ChargeLimit.LatticeWard.reflection_inequality
#print axioms ChargeLimit.LatticeWard.splitProbe
#print axioms ChargeLimit.LatticeWard.score_mean
#print axioms ChargeLimit.LatticeWard.no_cancellation
#print axioms ChargeLimit.LatticeWard.mean_nonneg
#print axioms ChargeLimit.LatticeWard.reflected
#print axioms ChargeLimit.LatticeWard.reflected_mean
#print axioms ChargeLimit.LatticeWard.signal_limit
#print axioms ChargeLimit.LatticeWard.test_one
#print axioms ChargeLimit.LatticeWard.test_iff
#print axioms ChargeLimit.LatticeWard.aggregate_law
#print axioms ChargeLimit.LatticeWard.promote
#print axioms ChargeLimit.LatticeWard.word_test
#print axioms ChargeLimit.LatticeWard.lift_residual
#print axioms ChargeLimit.LatticeWard.heat_iff
#print axioms ChargeLimit.LatticeWard.empty_mean
#print axioms ChargeLimit.LatticeWard.singles
#print axioms ChargeLimit.LatticeWard.unit_all
#print axioms ChargeLimit.LatticeWard.quiet_iff
#print axioms ChargeLimit.LatticeWard.first_iff
#print axioms ChargeLimit.Heat.Assembly.microscopic_iff
#print axioms ChargeLimit.Heat.Assembly.Microscopic.any_curve
#print axioms ChargeLimit.Heat.Assembly.micro_iff
#print axioms ChargeLimit.Heat.Assembly.MicroTrials.realized_ae
#print axioms ChargeLimit.Heat.Assembly.MicroTrials.construct
#print axioms ChargeLimit.LatticeWard.joint_zero
#print axioms ChargeLimit.LatticeWard.cut_sum
#print axioms ChargeLimit.LatticeWard.hierarchy
#print axioms ChargeLimit.LatticeWard.two_point_iff
#print axioms ChargeLimit.LatticeWard.averaged_hierarchy
#print axioms ChargeLimit.LatticeWard.averaged_iff
#print axioms ChargeLimit.LatticeWard.original_mean
#print axioms ChargeLimit.LatticeWard.higher
#print axioms ChargeLimit.LatticeWard.law_iff
#print axioms ChargeLimit.LatticeWard.all_orders
#print axioms ChargeLimit.LatticeWard.recover
#print axioms ChargeLimit.LatticeWard.pass
#print axioms ChargeLimit.LatticeWard.probe_zero
#print axioms ChargeLimit.LatticeWard.breaking_at
#print axioms ChargeLimit.LatticeWard.divergence_at
#print axioms ChargeLimit.Clover.four_loops
#print axioms ChargeLimit.Clover.alternating
#print axioms ChargeLimit.Clover.curvature_gauge
#print axioms ChargeLimit.Clover.Axes.odd
#print axioms ChargeLimit.Clover.Axes.pull_chain
#print axioms ChargeLimit.Clover.Axes.strength_pull
#print axioms ChargeLimit.Clover.Axes.fermion_pull
#print axioms ChargeLimit.Clover.invariant
#print axioms ChargeLimit.Clover.smooth
#print axioms ChargeLimit.Clover.replacement
#print axioms ChargeLimit.Clover.contacts
#print axioms ChargeLimit.LatticeWard.Reads.stepped_limit
#print axioms ChargeLimit.LatticeWard.measured_eq
#print axioms ChargeLimit.LatticeWard.Calibrated.divergence
#print axioms ChargeLimit.Ordered.sampleZero_iff
#print axioms ChargeLimit.LatticeWard.compared_iff
#print axioms ChargeLimit.LatticeWard.ComparePairs.test
#print axioms ChargeLimit.LatticeWard.ComparePairs.all_orders
#print axioms ChargeLimit.Clover.orders
#print axioms ChargeLimit.Clover.check_iff
#print axioms ChargeLimit.Clover.Columns.transfer
#print axioms ChargeLimit.Heat.Assembly.CloverTrials.realized_ae
#print axioms ChargeLimit.Heat.Assembly.CloverTrials.construct
#print axioms ChargeLimit.Cube.Current.classify
#print axioms ChargeLimit.Cube.unique
#print axioms ChargeLimit.Cube.dimension
#print axioms ChargeLimit.Cube.independent
#print axioms ChargeLimit.Cube.project_S
#print axioms ChargeLimit.Cube.project_T
#print axioms ChargeLimit.Cube.project_project
#print axioms ChargeLimit.Cube.exterior_minor
#print axioms ChargeLimit.Cube.Rows.compress
#print axioms ChargeLimit.Cube.unknowns
#print axioms ChargeLimit.Cube.equations
#print axioms ChargeLimit.Cube.nullity
#print axioms ChargeLimit.Cube.rank
#print axioms ChargeLimit.Cube.Equivariant.diagonal
#print axioms ChargeLimit.Cube.actual
#print axioms ChargeLimit.Cube.Equivariant.actual
#print axioms ChargeLimit.Cube.Equivariant.current_eq
#print axioms ChargeLimit.Cube.Calibration.both
#print axioms ChargeLimit.Cube.Calibration.nonzero
#print axioms ChargeLimit.Cube.Calibration.quiet
#print axioms ChargeLimit.Cube.Calibration.first_iff
#print axioms ChargeLimit.Cube.Calibration.all_orders
#print axioms ChargeLimit.Born.slash_square
#print axioms ChargeLimit.Born.from_potential
#print axioms ChargeLimit.Born.harmonic
#print axioms ChargeLimit.Born.spin_gradient
#print axioms ChargeLimit.Born.dirac
#print axioms ChargeLimit.Born.exterior
#print axioms ChargeLimit.Born.curvature_sandwich
#print axioms ChargeLimit.Born.expand_S
#print axioms ChargeLimit.Born.expand_T
#print axioms ChargeLimit.Born.first_div
#print axioms ChargeLimit.Born.second_div
#print axioms ChargeLimit.Born.Diverges.test
#print axioms ChargeLimit.Born.size_pos
#print axioms ChargeLimit.Born.reference
#print axioms ChargeLimit.Born.explicit
#print axioms ChargeLimit.Born.first_contract
#print axioms ChargeLimit.Born.second_contract
#print axioms ChargeLimit.Born.column_first
#print axioms ChargeLimit.Born.column_second
#print axioms ChargeLimit.Born.Within.bound
#print axioms ChargeLimit.Born.Within.witness
#print axioms ChargeLimit.Born.UV.fixed
#print axioms ChargeLimit.Born.UV.constraint
#print axioms ChargeLimit.Born.Witness.cancellation
#print axioms ChargeLimit.Born.Witness.independent
#print axioms ChargeLimit.Born.Witness.rigid
#print axioms ChargeLimit.Born.signed_columns
#print axioms ChargeLimit.Born.clover_columns
#print axioms ChargeLimit.Born.Columns.bound
#print axioms ChargeLimit.Born.Columns.limit
#print axioms ChargeLimit.Born.Columns.selection
#print axioms ChargeLimit.Born.Columns.all_orders
#print axioms ChargeLimit.Born.exact_signed
#print axioms ChargeLimit.Born.exact_clover
#print axioms ChargeLimit.Born.compatible
#print axioms ChargeLimit.Born.Witness.nonzero
#print axioms ChargeLimit.Born.Witness.phase
#print axioms ChargeLimit.Born.Phase.unique
#print axioms ChargeLimit.Born.rotate_phase
#print axioms ChargeLimit.Born.energy_identity
#print axioms ChargeLimit.Born.finite_upper
#print axioms ChargeLimit.Born.response_countable
#print axioms ChargeLimit.Born.mean_response
#print axioms ChargeLimit.Born.observe
#print axioms ChargeLimit.Born.Observed.modulus
#print axioms ChargeLimit.Born.identified
#print axioms ChargeLimit.Born.unique_positive
#print axioms ChargeLimit.Born.extraction
#print axioms ChargeLimit.Born.Observed.magnitude
#print axioms ChargeLimit.Born.Observed.leading
#print axioms ChargeLimit.Born.reconstruct
#print axioms ChargeLimit.Born.calibrated
#print axioms ChargeLimit.Born.fixed_iff
#print axioms ChargeLimit.Born.FixedTest.construct
#print axioms ChargeLimit.Anomaly.massless
#print axioms ChargeLimit.Anomaly.orbital
#print axioms ChargeLimit.Anomaly.scale_equation
#print axioms ChargeLimit.Anomaly.boost_invariant
#print axioms ChargeLimit.Anomaly.powers
#print axioms ChargeLimit.Anomaly.no_running
#print axioms ChargeLimit.Anomaly.nonconservation
#print axioms ChargeLimit.Intrinsic.sector_iff
#print axioms ChargeLimit.Intrinsic.mean_iff
#print axioms ChargeLimit.Intrinsic.bounded_iff
#print axioms ChargeLimit.Intrinsic.sector_active
#print axioms ChargeLimit.Intrinsic.active
#print axioms ChargeLimit.Intrinsic.z_ne
#print axioms ChargeLimit.Intrinsic.unique_phase
#print axioms ChargeLimit.Intrinsic.normalized
#print axioms ChargeLimit.Intrinsic.Active.born
#print axioms ChargeLimit.Intrinsic.index_countable
#print axioms ChargeLimit.Intrinsic.system
#print axioms ChargeLimit.Intrinsic.good_exists
#print axioms ChargeLimit.Intrinsic.System.invertible
#print axioms ChargeLimit.Intrinsic.System.decode_z
#print axioms ChargeLimit.Intrinsic.System.decode_y
#print axioms ChargeLimit.Intrinsic.Approximates.eventually
#print axioms ChargeLimit.Intrinsic.identify_six
#print axioms ChargeLimit.Intrinsic.identify
#print axioms ChargeLimit.Intrinsic.law_z
#print axioms ChargeLimit.Intrinsic.recover
#print axioms ChargeLimit.Intrinsic.canonical_law
#print axioms ChargeLimit.Intrinsic.fixed_iff
#print axioms ChargeLimit.Intrinsic.FixedLimit.construct
#print axioms ChargeLimit.Intrinsic.criterion
#print axioms ChargeLimit.Intrinsic.measurable
#print axioms ChargeLimit.Intrinsic.measured_criterion
#print axioms ChargeLimit.Intrinsic.WordTests.axioms
#print axioms ChargeLimit.Intrinsic.word_criterion
#print axioms ChargeLimit.Intrinsic.accessible_momentum
#print axioms ChargeLimit.Intrinsic.accessible_test
#print axioms ChargeLimit.Intrinsic.accessible_words
#print axioms ChargeLimit.Intrinsic.finite_limit
#print axioms ChargeLimit.Intrinsic.finite_six
#print axioms ChargeLimit.Intrinsic.schedule
#print axioms ChargeLimit.Intrinsic.subtotal_limit
#print axioms ChargeLimit.Intrinsic.estimate_limit
#print axioms ChargeLimit.Intrinsic.pool_limit
#print axioms ChargeLimit.Intrinsic.estimate_signed
#print axioms ChargeLimit.Intrinsic.shared_schedule
#print axioms ChargeLimit.Intrinsic.estimate_canonical
#print axioms ChargeLimit.Intrinsic.numerical_iff
#print axioms ChargeLimit.Intrinsic.Numerical.construct
#print axioms ChargeLimit.Intrinsic.identify_patches
#print axioms ChargeLimit.FreeGram.axis
#print axioms ChargeLimit.FreeGram.order
#print axioms ChargeLimit.FreeGram.hermitian
#print axioms ChargeLimit.FreeGram.reference
#print axioms ChargeLimit.FreeGram.nonsingular
#print axioms ChargeLimit.FreeGram.mirror_unit
#print axioms ChargeLimit.FreeGram.gamma_trace
#print axioms ChargeLimit.FreeGram.normalize
#print axioms ChargeLimit.FreeGram.mirror_normalize
#print axioms ChargeLimit.FreeGram.compare_eq
#print axioms ChargeLimit.FreeGram.unnormalized_eq
#print axioms ChargeLimit.FreeGram.swap
#print axioms ChargeLimit.FreeGram.os_entry
#print axioms ChargeLimit.FreeGram.os_test
#print axioms ChargeLimit.FreeGram.bare_test
#print axioms ChargeLimit.FreeGram.bare_unit
#print axioms ChargeLimit.FreeGram.Within.component
#print axioms ChargeLimit.FreeGram.reads_iff
#print axioms ChargeLimit.FreeGram.Entries.matched
#print axioms ChargeLimit.FreeGram.Matched.fixed
#print axioms ChargeLimit.FreeGram.Control.columns
#print axioms ChargeLimit.FreeGram.lower_power
#print axioms ChargeLimit.FreeGram.upper_power
#print axioms ChargeLimit.FreeGram.Growth.eliminate
#print axioms ChargeLimit.FreeGram.Split.scalar
#print axioms ChargeLimit.FreeGram.step25
#print axioms ChargeLimit.FreeGram.calibrated
#print axioms ChargeLimit.FreeGram.threshold
#print axioms ChargeLimit.Channel.low_dim
#print axioms ChargeLimit.Channel.Lowest.wrong
#print axioms ChargeLimit.Channel.opposite
#print axioms ChargeLimit.Channel.ordered_products
#print axioms ChargeLimit.Channel.annihilator
#print axioms ChargeLimit.Channel.weak_iff
#print axioms ChargeLimit.Channel.Weak.unique
#print axioms ChargeLimit.Channel.cubic_zero
#print axioms ChargeLimit.Channel.Color.single_zero
#print axioms ChargeLimit.Channel.Color.invariant₂_iff
#print axioms ChargeLimit.Channel.Color.Invariant₃.swap₁
#print axioms ChargeLimit.Channel.Color.Invariant₃.swap₂
#print axioms ChargeLimit.Channel.Color.colored_zero
#print axioms ChargeLimit.Channel.closed_dim
#print axioms ChargeLimit.Channel.jet_dim
#print axioms ChargeLimit.Channel.readings
#print axioms ChargeLimit.Channel.five
#print axioms ChargeLimit.Channel.curl_primitive
#print axioms ChargeLimit.Channel.hessian_iff
#print axioms ChargeLimit.Channel.realize
#print axioms ChargeLimit.Channel.detect
#print axioms ChargeLimit.Channel.unique_stencil
#print axioms ChargeLimit.Channel.product_jet
#print axioms ChargeLimit.Channel.hasReadings_iff
#print axioms ChargeLimit.Channel.unique_bare
#print axioms ChargeLimit.Channel.fermion_matrix
#print axioms ChargeLimit.Channel.gauge_matrix
#print axioms ChargeLimit.Channel.dirac
#print axioms ChargeLimit.Channel.maxwell
#print axioms ChargeLimit.Channel.bare_injective
#print axioms ChargeLimit.Channel.physical
#print axioms ChargeLimit.Channel.centered_exact
#print axioms ChargeLimit.Channel.profile_cost
#print axioms ChargeLimit.Channel.error_bound
#print axioms ChargeLimit.Transport.schedule_ratio
#print axioms ChargeLimit.Transport.Ratio.fine
#print axioms ChargeLimit.Transport.Near.lower
#print axioms ChargeLimit.Transport.Near.inverse
#print axioms ChargeLimit.Transport.Step.near
#print axioms ChargeLimit.Transport.Estimates.sections
#print axioms ChargeLimit.Transport.Estimates.transport
#print axioms ChargeLimit.Transport.Estimates.inverse_product
#print axioms ChargeLimit.Transport.Tower.formula
#print axioms ChargeLimit.Transport.Estimates.decompose
#print axioms ChargeLimit.Transport.Estimates.cancel
#print axioms ChargeLimit.Transport.Estimates.step_bound
#print axioms ChargeLimit.Transport.Estimates.high_leak
#print axioms ChargeLimit.Transport.Estimates.charge_bound
#print axioms ChargeLimit.Transport.Estimates.remove_bound
#print axioms ChargeLimit.Transport.Estimates.absolute
#print axioms ChargeLimit.Transport.Estimates.schedule
#print axioms ChargeLimit.Transport.Close.unique_unit
#print axioms ChargeLimit.Transport.Close.cancel
#print axioms ChargeLimit.Transport.Close.coefficient
#print axioms ChargeLimit.Transport.Run.normalized_breaking
#print axioms ChargeLimit.Transport.Run.Valid.physical
#print axioms ChargeLimit.Transport.Run.Valid.current
#print axioms ChargeLimit.Transport.Schedule.q
#print axioms ChargeLimit.Transport.Schedule.first
#print axioms ChargeLimit.Transport.Schedule.second
#print axioms ChargeLimit.Transport.Schedule.weight
#print axioms ChargeLimit.Transport.Schedule.survivor
#print axioms ChargeLimit.Transport.ordered
#print axioms ChargeLimit.Transport.ordered_ratio
#print axioms ChargeLimit.Transport.Current.normal_explicit
#print axioms ChargeLimit.Transport.Budget.uniform
#print axioms ChargeLimit.Transport.Budget.paper
#print axioms ChargeLimit.Transport.Expanded.cost
#print axioms ChargeLimit.Transport.Children.step
#print axioms ChargeLimit.Mixing.determined
#print axioms ChargeLimit.Mixing.escape_iff
#print axioms ChargeLimit.Mixing.stable
#print axioms ChargeLimit.Mixing.Columns.active
#print axioms ChargeLimit.Mixing.Columns.inactive
#print axioms ChargeLimit.Mixing.minor_criterion
#print axioms ChargeLimit.Mixing.Columns.projective
#print axioms ChargeLimit.Mixing.linear
#print axioms ChargeLimit.Mixing.criterion
#print axioms ChargeLimit.Mixing.selection
#print axioms ChargeLimit.Mixing.dichotomy
#print axioms ChargeLimit.Mixing.fitted_iff
#print axioms ChargeLimit.Mixing.orders
#print axioms ChargeLimit.Mixing.Columns.local_iff
#print axioms ChargeLimit.Mixing.pair_criterion
#print axioms ChargeLimit.Mixing.determinants_iff
#print axioms ChargeLimit.Mixing.agrees
#print axioms ChargeLimit.Mixing.second_cost
#print axioms ChargeLimit.Screen.scalar_iff
#print axioms ChargeLimit.Screen.sector_test
#print axioms ChargeLimit.Screen.supported
#print axioms ChargeLimit.Screen.same_error
#print axioms ChargeLimit.Screen.panel_limit
#print axioms ChargeLimit.Screen.cost_limit
#print axioms ChargeLimit.Screen.value_local
#print axioms ChargeLimit.Screen.recovers
#print axioms ChargeLimit.Screen.evaluate
#print axioms ChargeLimit.Screen.criterion
#print axioms ChargeLimit.Screen.Pass.construct
#print axioms ChargeLimit.Screen.Pass.full
#print axioms ChargeLimit.Screen.independent
#print axioms ChargeLimit.Screen.pair_iff
#print axioms ChargeLimit.Screen.point_congr
#print axioms ChargeLimit.Screen.exact_criterion
#print axioms ChargeLimit.OneField.Single.words
#print axioms ChargeLimit.OneField.Single.separating
#print axioms ChargeLimit.OneField.prior_iff
#print axioms ChargeLimit.OneField.rigid
#print axioms ChargeLimit.OneField.criterion
#print axioms ChargeLimit.OneField.NonnegativeOn.support
#print axioms ChargeLimit.OneField.Inequalities.single
#print axioms ChargeLimit.OneField.balance_of_tests
#print axioms ChargeLimit.OneField.balance_congr
#print axioms ChargeLimit.OneField.algebra_iff
#print axioms ChargeLimit.OneField.finite_iff
#print axioms ChargeLimit.OneField.scalar_criterion
#print axioms ChargeLimit.OneField.common
#print axioms ChargeLimit.OneField.budget
#print axioms ChargeLimit.OneField.feasible
#print axioms ChargeLimit.OneField.moving
#print axioms ChargeLimit.OneField.Approx.energy
#print axioms ChargeLimit.OneField.Single.silent
#print axioms ChargeLimit.OneField.invisible
#print axioms ChargeLimit.OneField.unbounded_iff
#print axioms ChargeLimit.OneField.Approx.spectral
#print axioms ChargeLimit.OneField.nonzero
#print axioms ChargeLimit.OneField.approximate_iff
#print axioms ChargeLimit.OneField.batch_criterion
#print axioms ChargeLimit.OneField.law_nonzero
#print axioms ChargeLimit.OneField.common_approx
#print axioms ChargeLimit.OneField.search_iff
#print axioms ChargeLimit.OneField.decision
#print axioms ChargeLimit.OneField.Screened.construct
#print axioms ChargeLimit.Stability.Frame.Calibrated.estimate
#print axioms ChargeLimit.Stability.Port.stability
#print axioms ChargeLimit.Stability.Port.phase
#print axioms ChargeLimit.Stability.Port.no_escape
#print axioms ChargeLimit.Stability.Port.dilation
#print axioms ChargeLimit.Stability.Port.compact
#print axioms ChargeLimit.Stability.Port.solution
#print axioms ChargeLimit.Stability.visible_sector
#print axioms ChargeLimit.Stability.exists_signal
#print axioms ChargeLimit.Stability.law_signal
#print axioms ChargeLimit.Stability.four_iff
#print axioms ChargeLimit.Stability.criterion
#print axioms ChargeLimit.Stability.decision
#print axioms ChargeLimit.Stability.Pass.construct
#print axioms ChargeLimit.Stability.Port.probes
#print axioms ChargeLimit.Stability.Port.short_signal
#print axioms ChargeLimit.Stability.grid_estimate
#print axioms ChargeLimit.Stability.Port.mixed
#print axioms ChargeLimit.Stability.Port.perturb
#print axioms ChargeLimit.Stability.Port.recovery
#print axioms ChargeLimit.Stability.signed
#print axioms ChargeLimit.Stability.stable_measurements
#print axioms ChargeLimit.Stability.Port.numerical
#print axioms ChargeLimit.Stability.Port.numbers_short
#print axioms ChargeLimit.Stability.Port.certified
#print axioms ChargeLimit.Stability.Port.guard_iff
#print axioms ChargeLimit.Stability.Port.compare
#print axioms ChargeLimit.Stability.measured_criterion
#print axioms ChargeLimit.Stability.Measured.construct
#print axioms ChargeLimit.Equation.haar_slope
#print axioms ChargeLimit.Equation.transport
#print axioms ChargeLimit.Equation.oriented
#print axioms ChargeLimit.Equation.right_slope
#print axioms ChargeLimit.Equation.dirac_left
#print axioms ChargeLimit.Equation.kernel_skew
#print axioms ChargeLimit.Equation.undivided
#print axioms ChargeLimit.Equation.force_left
#print axioms ChargeLimit.Equation.raw_slope
#print axioms ChargeLimit.Equation.coefficient
#print axioms ChargeLimit.Equation.links
#print axioms ChargeLimit.Equation.shift_rule
#print axioms ChargeLimit.Equation.link_rule
#print axioms ChargeLimit.Equation.square_fixed
#print axioms ChargeLimit.Equation.incoming_null
#print axioms ChargeLimit.Equation.link_half
#print axioms ChargeLimit.Equation.separate
#print axioms ChargeLimit.Equation.profile
#print axioms ChargeLimit.Equation.change
#print axioms ChargeLimit.Equation.reading_eq
#print axioms ChargeLimit.Equation.limit
#print axioms ChargeLimit.Equation.signal_eq
#print axioms ChargeLimit.Equation.transfer
#print axioms ChargeLimit.Equation.fitted_orders
#print axioms ChargeLimit.Push.fill_law
#print axioms ChargeLimit.Push.commute
#print axioms ChargeLimit.Push.one_law
#print axioms ChargeLimit.Push.mean_coeff
#print axioms ChargeLimit.Push.derivative
#print axioms ChargeLimit.Push.total
#print axioms ChargeLimit.Push.pushdown
#print axioms ChargeLimit.Push.product
#print axioms ChargeLimit.Push.differentiated_action
#print axioms ChargeLimit.Push.mass_iff
#print axioms ChargeLimit.Push.flat
#print axioms ChargeLimit.Push.spin_row
#print axioms ChargeLimit.Push.gauge_row
#print axioms ChargeLimit.Push.vacuum_ne
#print axioms ChargeLimit.Push.equality
#print axioms ChargeLimit.Push.differentiate
#print axioms ChargeLimit.Push.separated
#print axioms ChargeLimit.Push.reading_eq
#print axioms ChargeLimit.Push.estimate_iff
#print axioms ChargeLimit.Push.orders
#print axioms ChargeLimit.Push.minors
#print axioms ChargeLimit.Force.six_faces
#print axioms ChargeLimit.Force.sine
#print axioms ChargeLimit.Force.glaeser
#print axioms ChargeLimit.Force.collar
#print axioms ChargeLimit.Force.derivative
#print axioms ChargeLimit.Force.weighted_score
#print axioms ChargeLimit.Force.support
#print axioms ChargeLimit.Force.square_cost
#print axioms ChargeLimit.Force.full
#print axioms ChargeLimit.Force.majorant
#print axioms ChargeLimit.Force.joint
#print axioms ChargeLimit.Force.conditional
#print axioms ChargeLimit.Force.window
#print axioms ChargeLimit.Force.weak_scale
#print axioms ChargeLimit.Force.tile_injective
#print axioms ChargeLimit.Force.action_lower
#print axioms ChargeLimit.Force.fine_flags
#print axioms ChargeLimit.Force.coarse_flags
#print axioms ChargeLimit.Force.rare
#print axioms ChargeLimit.Force.conditional_hard
#print axioms ChargeLimit.Force.threshold_zero
#print axioms ChargeLimit.Force.paid
#print axioms ChargeLimit.Force.fixed_loss
#print axioms ChargeLimit.Center.point
#print axioms ChargeLimit.Center.nonzero
#print axioms ChargeLimit.Center.ratio
#print axioms ChargeLimit.Center.triple
#print axioms ChargeLimit.Center.form_right
#print axioms ChargeLimit.Center.internal
#print axioms ChargeLimit.Center.full
#print axioms ChargeLimit.Center.restricted
#print axioms ChargeLimit.Center.ext_raw
#print axioms ChargeLimit.Center.linear_restricted
#print axioms ChargeLimit.Center.spin_identity
#print axioms ChargeLimit.Center.spin_full
#print axioms ChargeLimit.Center.hit_full
#print axioms ChargeLimit.Center.link_full
#print axioms ChargeLimit.Center.two_rows
#print axioms ChargeLimit.Center.select
#print axioms ChargeLimit.Center.read_select
#print axioms ChargeLimit.Center.charged
#print axioms ChargeLimit.Tail.power
#print axioms ChargeLimit.Tail.rem_change
#print axioms ChargeLimit.Tail.lipschitz
#print axioms ChargeLimit.Tail.through
#print axioms ChargeLimit.Tail.entry
#print axioms ChargeLimit.Tail.hop_bound
#print axioms ChargeLimit.Tail.velocity
#print axioms ChargeLimit.Tail.poly_fixed
#print axioms ChargeLimit.Tail.local_bound
#print axioms ChargeLimit.Tail.endpoint
#print axioms ChargeLimit.Tail.swap
#print axioms ChargeLimit.Tail.rooted_bound
#print axioms ChargeLimit.Tail.overlap_bound
#print axioms ChargeLimit.Tail.shell_card
#print axioms ChargeLimit.Tail.radial
#print axioms ChargeLimit.Tail.sum_ray
#print axioms ChargeLimit.Tail.ordinary_sum
#print axioms ChargeLimit.Tail.derivative_sum
#print axioms ChargeLimit.Tail.derivative_rows
#print axioms ChargeLimit.Cross.words
#print axioms ChargeLimit.Cross.undo_extra
#print axioms ChargeLimit.Cross.small
#print axioms ChargeLimit.Cross.normalized_link
#print axioms ChargeLimit.Cross.normalized_spin
#print axioms ChargeLimit.Cross.rows
#print axioms ChargeLimit.Cross.charged
#print axioms ChargeLimit.ScalarMass.Balanced.truncate
#print axioms ChargeLimit.ScalarMass.literal
#print axioms ChargeLimit.ScalarMass.product
#print axioms ChargeLimit.ScalarMass.nonnegative
#print axioms ChargeLimit.ScalarMass.measure
#print axioms ChargeLimit.ScalarMass.mean_nonneg
#print axioms ChargeLimit.ScalarMass.fixed
#print axioms ChargeLimit.ScalarMass.normalized
#print axioms ChargeLimit.ScalarMass.labels
#print axioms ChargeLimit.Separated.rows
#print axioms ChargeLimit.Separated.charged
#print axioms ChargeLimit.Separated.twist
#print axioms ChargeLimit.Separated.mixed
#print axioms ChargeLimit.Separated.bound
#print axioms ChargeLimit.Separated.smear_bound
#print axioms ChargeLimit.Separated.paid
#print axioms ChargeLimit.Separated.uniform
#print axioms ChargeLimit.Separated.vanish
#print axioms ChargeLimit.Separated.clover
#print axioms ChargeLimit.Separated.comparison
#print axioms ChargeLimit.Separated.compact
#print axioms ChargeLimit.Separated.error
#print axioms ChargeLimit.Separated.limit
#print axioms ChargeLimit.Separated.test_iff
#print axioms ChargeLimit.Separated.orders
#print axioms ChargeLimit.Susceptibility.recurrence
#print axioms ChargeLimit.Susceptibility.vanish
#print axioms ChargeLimit.Susceptibility.first_mean
#print axioms ChargeLimit.Susceptibility.third_mean
#print axioms ChargeLimit.Susceptibility.volume
#print axioms ChargeLimit.Susceptibility.two_point
#print axioms ChargeLimit.Susceptibility.triangle
#print axioms ChargeLimit.Susceptibility.even_iff
#print axioms ChargeLimit.Susceptibility.identity
#print axioms ChargeLimit.Susceptibility.test_iff
#print axioms ChargeLimit.Susceptibility.compare
#print axioms ChargeLimit.Susceptibility.orders
#print axioms ChargeLimit.Neutral.separate
#print axioms ChargeLimit.Neutral.degree_zero
#print axioms ChargeLimit.Neutral.retained
#print axioms ChargeLimit.Neutral.filtered
#print axioms ChargeLimit.Neutral.between
#print axioms ChargeLimit.Neutral.measurement
#print axioms ChargeLimit.Neutral.normalized
#print axioms ChargeLimit.Neutral.degrees
#print axioms ChargeLimit.Neutral.rows
#print axioms ChargeLimit.Neutral.selected
#print axioms ChargeLimit.Neutral.quadratic
#print axioms ChargeLimit.Neutral.extensive
#print axioms ChargeLimit.Neutral.equivalent
#print axioms ChargeLimit.Neutral.uniform
#print axioms ChargeLimit.Neutral.paid
#print axioms ChargeLimit.Neutral.relative
#print axioms ChargeLimit.Neutral.joint
#print axioms ChargeLimit.Neutral.compare
#print axioms ChargeLimit.Neutral.orders
#print axioms ChargeLimit.Jacobi.columns
#print axioms ChargeLimit.Jacobi.word_bound
#print axioms ChargeLimit.Jacobi.test
#print axioms ChargeLimit.Curvature.roots
#print axioms ChargeLimit.Curvature.physical
#print axioms ChargeLimit.Curvature.right_inverse
#print axioms ChargeLimit.Curvature.controlled
#print axioms ChargeLimit.Curvature.on_vacuum
#print axioms ChargeLimit.Curvature.zero
#print axioms ChargeLimit.Curvature.one_pair
#print axioms ChargeLimit.Curvature.two_pairs
#print axioms ChargeLimit.Curvature.measure
#print axioms ChargeLimit.Curvature.normalized
#print axioms ChargeLimit.Curvature.fourth
#print axioms ChargeLimit.Neutral.slow_price
#print axioms ChargeLimit.Whitney.node_eq
#print axioms ChargeLimit.Whitney.down_grad
#print axioms ChargeLimit.Whitney.block
#print axioms ChargeLimit.Whitney.halves
#print axioms ChargeLimit.Whitney.down_up
#print axioms ChargeLimit.Whitney.curl_up
#print axioms ChargeLimit.Whitney.lower
#print axioms ChargeLimit.Whitney.upper
#print axioms ChargeLimit.Whitney.attained
#print axioms ChargeLimit.Whitney.normal
#print axioms ChargeLimit.Whitney.pythagoras
#print axioms ChargeLimit.Whitney.equality
#print axioms ChargeLimit.Whitney.bounds
#print axioms ChargeLimit.Whitney.variance
#print axioms ChargeLimit.Whitney.trial
#print axioms ChargeLimit.Whitney.bridge
#print axioms ChargeLimit.Whitney.flux_price
#print axioms ChargeLimit.Whitney.off
#print axioms ChargeLimit.Whitney.close
#print axioms ChargeLimit.Whitney.kinetic
#print axioms ChargeLimit.Whitney.flat
#print axioms ChargeLimit.Whitney.mixed
#print axioms ChargeLimit.Whitney.force
#print axioms ChargeLimit.Whitney.shift_schur
#print axioms ChargeLimit.Whitney.transfer
#print axioms ChargeLimit.Whitney.strong
#print axioms ChargeLimit.Whitney.principal
#print axioms ChargeLimit.Whitney.eigen
#print axioms ChargeLimit.Adapter.tangent
#print axioms ChargeLimit.Adapter.outgoing
#print axioms ChargeLimit.Adapter.incoming
#print axioms ChargeLimit.Adapter.slope
#print axioms ChargeLimit.Adapter.signed
#print axioms ChargeLimit.Adapter.normalized
#print axioms ChargeLimit.Adapter.paper
#print axioms ChargeLimit.Adapter.coefficient
#print axioms ChargeLimit.Adapter.witness
#print axioms ChargeLimit.Adapter.sign
#print axioms ChargeLimit.Adapter.spin_normalized
#print axioms ChargeLimit.Adapter.fitted
#print axioms ChargeLimit.Push.invariant
#print axioms ChargeLimit.Tree.coordinates_iff
#print axioms ChargeLimit.Tree.smooth_iff
#print axioms ChargeLimit.Tree.realize
#print axioms ChargeLimit.Tree.fiber
#print axioms ChargeLimit.Tree.color
#print axioms ChargeLimit.Tree.face
#print axioms ChargeLimit.Tree.Tangent.cost
#print axioms ChargeLimit.Tree.realizing
#print axioms ChargeLimit.Tree.minimum
#print axioms ChargeLimit.Tree.Tangent.weight
#print axioms ChargeLimit.Tree.actual_minimum
#print axioms ChargeLimit.Tree.eventual
#print axioms ChargeLimit.Tree.schedule
#print axioms ChargeLimit.Tree.Tangent.clover
#print axioms ChargeLimit.Tree.Tangent.reference
#print axioms ChargeLimit.Whitney.two_strips
#print axioms ChargeLimit.Whitney.gain
#print axioms ChargeLimit.Whitney.mode
#print axioms ChargeLimit.Tree.quarter
#print axioms ChargeLimit.Tree.forward_error
#print axioms ChargeLimit.Tree.joint
#print axioms ChargeLimit.Tree.Tangent.spin_row
#print axioms ChargeLimit.Tree.Tangent.paper_current
#print axioms ChargeLimit.Tree.Tangent.clover_current
#print axioms ChargeLimit.Tree.spin_minimum
#print axioms ChargeLimit.Tree.Tangent.weighted_optimal
#print axioms ChargeLimit.Tree.mixed
#print axioms ChargeLimit.Tree.pulse_tangent
#print axioms ChargeLimit.Tree.Tangent.strike
#print axioms ChargeLimit.Tree.Tangent.logSlope
#print axioms ChargeLimit.Tree.Tangent.force
#print axioms ChargeLimit.Tree.divergence
#print axioms ChargeLimit.Tree.all_links
#print axioms ChargeLimit.Tree.table
#print axioms ChargeLimit.Tree.actual_force
#print axioms ChargeLimit.Tree.bound
#print axioms ChargeLimit.Tree.equations
#print axioms ChargeLimit.Tree.nonvanishing
#print axioms ChargeLimit.Tree.tree_sign
#print axioms ChargeLimit.Dispersion.Unitary.quartic
#print axioms ChargeLimit.Dispersion.Joint.square
#print axioms ChargeLimit.Dispersion.Joint.action
#print axioms ChargeLimit.Dispersion.Unitary.scalar_bound
#print axioms ChargeLimit.Dispersion.Unitary.norm_eq
#print axioms ChargeLimit.Dispersion.Anti.plane_action
#print axioms ChargeLimit.Dispersion.antiperiodic
#print axioms ChargeLimit.Dispersion.even_bound
#print axioms ChargeLimit.Dispersion.principal
#print axioms ChargeLimit.Dispersion.odd_centered
#print axioms ChargeLimit.Dispersion.odd_bound
#print axioms ChargeLimit.Dispersion.velocity
#print axioms ChargeLimit.Dispersion.measured
#print axioms ChargeLimit.Dispersion.discrete
#print axioms ChargeLimit.Dispersion.channel_limit
#print axioms ChargeLimit.Dispersion.Anti.spin
#print axioms ChargeLimit.Dispersion.Anti.force
#print axioms ChargeLimit.Dispersion.alternating
#print axioms ChargeLimit.Dispersion.Anti.project
#print axioms ChargeLimit.Dispersion.equations
#print axioms ChargeLimit.Forest.section_exists
#print axioms ChargeLimit.Forest.invariant
#print axioms ChargeLimit.Forest.orbit
#print axioms ChargeLimit.Forest.rectangle
#print axioms ChargeLimit.Forest.Length.residual_le
#print axioms ChargeLimit.Forest.Length.global_bound
#print axioms ChargeLimit.Forest.Length.reduced
#print axioms ChargeLimit.Forest.actual
#print axioms ChargeLimit.Forest.su_section
#print axioms ChargeLimit.Forest.fixed_wilson
#print axioms ChargeLimit.Forest.control
#print axioms ChargeLimit.Forest.exact_fiber
#print axioms ChargeLimit.Forest.bounded
#print axioms ChargeLimit.Forest.isolated
#print axioms ChargeLimit.Forest.flat_orbit
#print axioms ChargeLimit.Forest.relative
#print axioms ChargeLimit.Forest.gap
#print axioms ChargeLimit.Forest.stability
#print axioms ChargeLimit.Forest.unique_minimum
#print axioms ChargeLimit.Forest.excess
#print axioms ChargeLimit.Forest.tight
#print axioms ChargeLimit.Forest.uniform_gap
#print axioms ChargeLimit.Forest.estimate
#print axioms ChargeLimit.Optimum.Slope.recover
#print axioms ChargeLimit.Optimum.compact
#print axioms ChargeLimit.Optimum.automatic
#print axioms ChargeLimit.Optimum.minimize
#print axioms ChargeLimit.Optimum.maximize
#print axioms ChargeLimit.Optimum.reserve
#print axioms ChargeLimit.Optimum.minimizer
#print axioms ChargeLimit.Optimum.minimum_limit
#print axioms ChargeLimit.Optimum.approximate_minimum
#print axioms ChargeLimit.Optimum.maximizer
#print axioms ChargeLimit.Optimum.maximum_limit
#print axioms ChargeLimit.Optimum.approximate_maximum
#print axioms ChargeLimit.Optimum.exchange
#print axioms ChargeLimit.Optimum.weighted
#print axioms ChargeLimit.Optimum.for_cutoff
#print axioms ChargeLimit.Optimum.response_anchored
#print axioms ChargeLimit.Optimum.force_bound
#print axioms ChargeLimit.Optimum.equations
#print axioms ChargeLimit.Optimum.modes
#print axioms ChargeLimit.Optimum.signed
#print axioms ChargeLimit.Optimum.witnesses
#print axioms ChargeLimit.TreeHaar.card_child
#print axioms ChargeLimit.TreeHaar.card_free
#print axioms ChargeLimit.TreeHaar.read_law
#print axioms ChargeLimit.TreeHaar.joint
#print axioms ChargeLimit.TreeHaar.fixed
#print axioms ChargeLimit.TreeHaar.product
#print axioms ChargeLimit.TreeHaar.read_fill
#print axioms ChargeLimit.TreeHaar.fill_read
#print axioms ChargeLimit.TreeHaar.conditional
#print axioms ChargeLimit.TreeHaar.left
#print axioms ChargeLimit.TreeHaar.right
#print axioms ChargeLimit.TreeHaar.encode_law
#print axioms ChargeLimit.TreeHaar.decode_law
#print axioms ChargeLimit.TreeHaar.on_fiber
#print axioms ChargeLimit.TreeHaar.reduced_law
#print axioms ChargeLimit.TreeHaar.full_mean
#print axioms ChargeLimit.TreeHaar.fixed_mean
#print axioms ChargeLimit.TreeHaar.total
#print axioms ChargeLimit.TreeHaar.response
#print axioms ChargeLimit.TreeHaar.value
#print axioms ChargeLimit.TreeHaar.gaussian
#print axioms ChargeLimit.TreeHaar.load
#print axioms ChargeLimit.TreeHaar.numerator
#print axioms ChargeLimit.TreeHaar.continuous
#print axioms ChargeLimit.TreeHaar.upper
#print axioms ChargeLimit.TreeHaar.positive
#print axioms ChargeLimit.TreeHaar.exists_positive
#print axioms ChargeLimit.TreeHaar.regular
#print axioms ChargeLimit.TreeHaar.observable
#print axioms ChargeLimit.TreeHaar.vacuum
#print axioms ChargeLimit.TreeHaar.nonvanishing
#print axioms ChargeLimit.TreeHaar.commute
#print axioms ChargeLimit.TreeHaar.act_law
#print axioms ChargeLimit.TreeHaar.invariant
#print axioms ChargeLimit.Laplace.tube
#print axioms ChargeLimit.Laplace.compare
#print axioms ChargeLimit.Laplace.mass
#print axioms ChargeLimit.Laplace.doubling
#print axioms ChargeLimit.Laplace.small_ball
#print axioms ChargeLimit.Laplace.lower
#print axioms ChargeLimit.Laplace.upper
#print axioms ChargeLimit.Laplace.dyadic
#print axioms ChargeLimit.Laplace.exact_density
#print axioms ChargeLimit.Laplace.positive
#print axioms ChargeLimit.Laplace.reserve
#print axioms ChargeLimit.Laplace.comparison
#print axioms ChargeLimit.Laplace.isolated
#print axioms ChargeLimit.Laplace.global_bound
#print axioms ChargeLimit.Laplace.moment
#print axioms ChargeLimit.Laplace.vanish
#print axioms ChargeLimit.Laplace.concentrate
#print axioms ChargeLimit.Laplace.average_eq
#print axioms ChargeLimit.Laplace.gibbs
#print axioms ChargeLimit.Laplace.gibbs_remainder
#print axioms ChargeLimit.Laplace.available_iff
#print axioms ChargeLimit.Laplace.attained
#print axioms ChargeLimit.Laplace.threshold
#print axioms ChargeLimit.Laplace.valid
#print axioms ChargeLimit.Laplace.near_one
#print axioms ChargeLimit.Laplace.upper_exp
#print axioms ChargeLimit.Laplace.lower_exp
#print axioms ChargeLimit.Laplace.free_limit
#print axioms ChargeLimit.Laplace.rate_eq
#print axioms ChargeLimit.Laplace.rate_limit
#print axioms ChargeLimit.Laplace.cold_limit
#print axioms ChargeLimit.Laplace.inner
#print axioms ChargeLimit.Laplace.ordered
#print axioms ChargeLimit.Thermal.Joint.mean_limit
#print axioms ChargeLimit.Thermal.Joint.half_zero
#print axioms ChargeLimit.Thermal.half_scaled
#print axioms ChargeLimit.Thermal.Phase.stationary
#print axioms ChargeLimit.Thermal.Phase.absorb
#print axioms ChargeLimit.Thermal.Expansion.mass_limit
#print axioms ChargeLimit.Thermal.Expansion.error_zero
#print axioms ChargeLimit.Thermal.Expansion.lower
#print axioms ChargeLimit.Thermal.Expansion.upper
#print axioms ChargeLimit.Thermal.Expansion.log_bound
#print axioms ChargeLimit.Thermal.Expansion.negligible
#print axioms ChargeLimit.Thermal.Expansion.convert_rate
#print axioms ChargeLimit.Thermal.Expansion.joint
#print axioms ChargeLimit.Thermal.Taylor.exact_eq
#print axioms ChargeLimit.Thermal.Taylor.continuous
#print axioms ChargeLimit.Thermal.Expansion.exact_relative
#print axioms ChargeLimit.Thermal.Expansion.at_zero
#print axioms ChargeLimit.Thermal.Expansion.centered
#print axioms ChargeLimit.Thermal.Expansion.fluctuation
#print axioms ChargeLimit.Thermal.Expansion.fluctuation_zero
#print axioms ChargeLimit.Thermal.Expansion.coefficient_limit
#print axioms ChargeLimit.Thermal.Expansion.small_field
#print axioms ChargeLimit.Thermal.Expansion.reversed
#print axioms ChargeLimit.Thermal.Expansion.agree
#print axioms ChargeLimit.Thermal.Model.velocity
#print axioms ChargeLimit.Thermal.Model.path_cost
#print axioms ChargeLimit.Thermal.Model.lifted
#print axioms ChargeLimit.Thermal.Model.smooth_path
#print axioms ChargeLimit.Thermal.Model.coordinates
#print axioms ChargeLimit.Thermal.Model.energy_value
#print axioms ChargeLimit.Thermal.Model.cutoff_value
#print axioms ChargeLimit.Thermal.Model.minimum
#print axioms ChargeLimit.Thermal.Model.cold
#print axioms ChargeLimit.Thermal.Model.min_rate
#print axioms ChargeLimit.Thermal.Model.twirl
#print axioms ChargeLimit.Thermal.Model.cancel
#print axioms ChargeLimit.Thermal.Model.four
#print axioms ChargeLimit.Thermal.Model.cancel_cutoff
#print axioms ChargeLimit.Thermal.Model.cancel_action
#print axioms ChargeLimit.Thermal.Model.shift_eq
#print axioms ChargeLimit.Thermal.Model.represents
#print axioms ChargeLimit.Thermal.Model.positive
#print axioms ChargeLimit.Thermal.Model.exact_coefficient
#print axioms ChargeLimit.Thermal.Model.fixed_temperature
#print axioms ChargeLimit.Thermal.Model.agree
#print axioms ChargeLimit.Thermal.Model.integrated
#print axioms ChargeLimit.Thermal.Model.canonical
#print axioms ChargeLimit.Thermal.Model.response
#print axioms ChargeLimit.Thermal.Insertion.reserve
#print axioms ChargeLimit.Thermal.Insertion.cancel
#print axioms ChargeLimit.Thermal.Insertion.tail_limit
#print axioms ChargeLimit.Thermal.Insertion.negligible
#print axioms ChargeLimit.Thermal.Insertion.transfer
#print axioms ChargeLimit.Thermal.Model.probe_bound
#print axioms ChargeLimit.Thermal.Model.marked
#print axioms ChargeLimit.Thermal.Model.exact_derivative
#print axioms ChargeLimit.Thermal.Model.responds
#print axioms ChargeLimit.Thermal.Responds.reversed
#print axioms ChargeLimit.Thermal.Model.average_response
#print axioms ChargeLimit.Thermal.Model.strength
#print axioms ChargeLimit.Thermal.Model.physical
#print axioms ChargeLimit.Thermal.Model.clover_read
#print axioms ChargeLimit.Thermal.Model.physical_read
#print axioms ChargeLimit.Thermal.Model.spin_read
#print axioms ChargeLimit.Thermal.Model.spin_row
#print axioms ChargeLimit.Thermal.Model.undivided_slope
#print axioms ChargeLimit.Thermal.Model.split_link
#print axioms ChargeLimit.Thermal.Model.bulk_reading
#print axioms ChargeLimit.Thermal.Model.split_average
#print axioms ChargeLimit.Thermal.Model.single
#print axioms ChargeLimit.Thermal.Model.ward
#print axioms ChargeLimit.Thermal.Model.literal
#print axioms ChargeLimit.Thermal.Model.equations
#print axioms ChargeLimit.Thermal.Model.sign_test
#print axioms ChargeLimit.Thermal.Model.estimates
#print axioms ChargeLimit.Thermal.Model.fitted
#print axioms ChargeLimit.Thermal.Projection.equations
#print axioms ChargeLimit.Thermal.Signed.gaussian
#print axioms ChargeLimit.Thermal.Signed.cold
#print axioms ChargeLimit.Thermal.Signed.positive
#print axioms ChargeLimit.Thermal.Signed.partition_eq
#print axioms ChargeLimit.Thermal.Signed.partition_ne
#print axioms ChargeLimit.Thermal.Signed.reduce
#print axioms ChargeLimit.Thermal.Signed.tame
#print axioms ChargeLimit.Thermal.Signed.transfer
#print axioms ChargeLimit.Thermal.Signed.equations
#print axioms ChargeLimit.Thermal.Signed.fitted
#print axioms ChargeLimit.Thermal.Signed.amputated
#print axioms ChargeLimit.Thermal.Signed.projected
#print axioms ChargeLimit.Thermal.Signed.sign_test
#print axioms ChargeLimit.Thermal.Signed.undivided_response
#print axioms ChargeLimit.Thermal.Signed.fine_integrable
#print axioms ChargeLimit.Thermal.Signed.coarse_integrable
#print axioms ChargeLimit.Thermal.Signed.full
#print axioms ChargeLimit.Thermal.Signed.orientation
#print axioms ChargeLimit.Thermal.Signed.normalizer
#print axioms ChargeLimit.Thermal.Signed.disintegrate
#print axioms ChargeLimit.Thermal.Signed.weighted_integrable
#print axioms ChargeLimit.Thermal.Signed.expectation_eq
#print axioms ChargeLimit.Thermal.Vacuum.at_regular
#print axioms ChargeLimit.Thermal.Vacuum.dirac_smooth
#print axioms ChargeLimit.Thermal.Vacuum.factor_smooth
#print axioms ChargeLimit.Thermal.Vacuum.regularity
#print axioms ChargeLimit.Thermal.Vacuum.stationary
#print axioms ChargeLimit.Thermal.Vacuum.quadratic
#print axioms ChargeLimit.Thermal.Vacuum.variation
#print axioms ChargeLimit.Thermal.Vacuum.support
#print axioms ChargeLimit.Thermal.Vacuum.fixed_temperature
#print axioms ChargeLimit.Thermal.Vacuum.exact_coefficient
#print axioms ChargeLimit.Thermal.Vacuum.inner
#print axioms ChargeLimit.Thermal.Vacuum.joint
#print axioms ChargeLimit.Thermal.Vacuum.reversed
#print axioms ChargeLimit.Thermal.Vacuum.ordered
#print axioms ChargeLimit.Thermal.Vacuum.agree
#print axioms ChargeLimit.Thermal.Vacuum.integrated
#print axioms ChargeLimit.Chart.bounds
#print axioms ChargeLimit.Chart.incidence
#print axioms ChargeLimit.Chart.classical
#print axioms ChargeLimit.Chart.Free.gap
#print axioms ChargeLimit.Chart.Ready.second
#print axioms ChargeLimit.Chart.Bounds.stationary
#print axioms ChargeLimit.Chart.Bounds.flat
#print axioms ChargeLimit.Chart.Bounds.drift
#print axioms ChargeLimit.Chart.Bounds.coercive
#print axioms ChargeLimit.Chart.Bounds.unique
#print axioms ChargeLimit.Chart.Bounds.minimum
#print axioms ChargeLimit.Chart.Fiber.fixed
#print axioms ChargeLimit.Chart.Fiber.product
#print axioms ChargeLimit.Chart.Bounds.weight
#print axioms ChargeLimit.Chart.Bounds.maximum
#print axioms ChargeLimit.Chart.uniform
#print axioms ChargeLimit.Chart.Bounds.lipschitz
#print axioms ChargeLimit.Chart.Bounds.contraction
#print axioms ChargeLimit.Chart.growth
#print axioms ChargeLimit.Chart.local_gradient
#print axioms ChargeLimit.Chart.Bounds.iterations
#print axioms ChargeLimit.Chart.Bounds.exponential
#print axioms ChargeLimit.Chart.Bounds.Mixes.fixed
#print axioms ChargeLimit.Chart.Bounds.Mixes.residual
#print axioms ChargeLimit.Chart.Bounds.euler
#print axioms ChargeLimit.Chart.Bounds.spatial
#print axioms ChargeLimit.Chart.Bounds.greatest
#print axioms ChargeLimit.Chart.Bounds.only
#print axioms ChargeLimit.Chart.stationary_section
#print axioms ChargeLimit.Chart.Ready.derivative
#print axioms ChargeLimit.Chart.fiber_iff
#print axioms ChargeLimit.Chart.Bounds.right
#print axioms ChargeLimit.Chart.Bounds.left
#print axioms ChargeLimit.Chart.Bounds.operator
#print axioms ChargeLimit.Chart.Bounds.rows_exp
#print axioms ChargeLimit.Chart.Bounds.response_exp
#print axioms ChargeLimit.Chart.Bounds.differential
#print axioms ChargeLimit.Chart.Bounds.lift_derivative
#print axioms ChargeLimit.Chart.Bounds.variational
#print axioms ChargeLimit.Chart.Bounds.identify
#print axioms ChargeLimit.Chart.Bounds.tangent
#print axioms ChargeLimit.Chart.Bounds.tangent_energy
#print axioms ChargeLimit.Chart.Bounds.analytic_lift
#print axioms ChargeLimit.Chart.Bounds.smooth_lift
#print axioms ChargeLimit.Chart.Bounds.envelope
#print axioms ChargeLimit.Chart.Bounds.envelope_second
#print axioms ChargeLimit.Chart.Bounds.schur
#print axioms ChargeLimit.Chart.Bounds.value_row
#print axioms ChargeLimit.Chart.Bounds.value_exp
#print axioms ChargeLimit.Chart.Bounds.reduced_schur
#print axioms ChargeLimit.Chart.Bounds.coarse_tail
#print axioms ChargeLimit.Chart.Bounds.classical_hessian
#print axioms ChargeLimit.Chart.Bounds.classical_bounds
#print axioms ChargeLimit.Chart.Bounds.integrated
#print axioms ChargeLimit.Chart.Bounds.locality
#print axioms ChargeLimit.Chart.Coordinates.genuine
#print axioms ChargeLimit.Chart.Coordinates.patch
#print axioms ChargeLimit.Chart.Coordinates.seed_mass
#print axioms ChargeLimit.Chart.Coordinates.mass_le
#print axioms ChargeLimit.Chart.Coordinates.group_fiber
#print axioms ChargeLimit.Chart.Coordinates.control
#print axioms ChargeLimit.Chart.Coordinates.Control.gap
#print axioms ChargeLimit.Chart.Coordinates.Control.best
#print axioms ChargeLimit.Chart.Coordinates.Control.minimizes_iff
#print axioms ChargeLimit.Chart.Coordinates.Control.maximizes_iff
#print axioms ChargeLimit.Chart.Coordinates.Control.gaussian
#print axioms ChargeLimit.Chart.Coordinates.Control.profile
#print axioms ChargeLimit.Chart.Coordinates.Control.classical_gap
#print axioms ChargeLimit.Chart.Coordinates.global_extrema
#print axioms ChargeLimit.Gibbs.upper
#print axioms ChargeLimit.Gibbs.product
#print axioms ChargeLimit.Gibbs.exact_distance
#print axioms ChargeLimit.Gibbs.pinned
#print axioms ChargeLimit.Gibbs.Pinned.lower
#print axioms ChargeLimit.Gibbs.uniform
#print axioms ChargeLimit.Gibbs.log_estimate
#print axioms ChargeLimit.Gibbs.exponential_moment
#print axioms ChargeLimit.Gibbs.per_link
#print axioms ChargeLimit.Gibbs.average_distance
#print axioms ChargeLimit.Gibbs.tail
#print axioms ChargeLimit.Gibbs.large_deviation
#print axioms ChargeLimit.Gibbs.concentration
#print axioms ChargeLimit.Chart.Bounds.small_slope
#print axioms ChargeLimit.Chart.Coordinates.Control.Zone.lift_mass
#print axioms ChargeLimit.Chart.Coordinates.Control.Zone.profile_change
#print axioms ChargeLimit.Gibbs.classical_bound
#print axioms ChargeLimit.Gibbs.classical_limit
#print axioms ChargeLimit.Chart.Bounds.modulus
#print axioms ChargeLimit.Chart.Bounds.Modulus.diagonal
#print axioms ChargeLimit.Chart.Bounds.Modulus.expand
#print axioms ChargeLimit.Chart.Bounds.Modulus.opt_bound
#print axioms ChargeLimit.Chart.Bounds.Modulus.size
#print axioms ChargeLimit.Chart.Bounds.Modulus.pinch
#print axioms ChargeLimit.Chart.Bounds.Modulus.response_size
#print axioms ChargeLimit.Chart.Bounds.Modulus.hessian_bound
#print axioms ChargeLimit.Chart.Bounds.Modulus.stable
#print axioms ChargeLimit.Chart.Bounds.Modulus.displacement
#print axioms ChargeLimit.Chart.Bounds.Modulus.differential
#print axioms ChargeLimit.Chart.Bounds.cubic
#print axioms ChargeLimit.Chart.Coordinates.parametrize
#print axioms ChargeLimit.Chart.Coordinates.total_small
#print axioms ChargeLimit.Gibbs.schur_estimate
#print axioms ChargeLimit.Gibbs.relative
#print axioms ChargeLimit.Gibbs.ray_error
#print axioms ChargeLimit.Gibbs.varying
#print axioms ChargeLimit.Gibbs.Volume.swap
#print axioms ChargeLimit.Gibbs.Volume.cubic_mass
#print axioms ChargeLimit.Gibbs.Volume.thermal_scale
#print axioms ChargeLimit.Gibbs.entropy
#print axioms ChargeLimit.Gibbs.entropy_limit
#print axioms ChargeLimit.LocalHaar.good
#print axioms ChargeLimit.LocalHaar.jac_one
#print axioms ChargeLimit.LocalHaar.regular
#print axioms ChargeLimit.LocalHaar.Regular.core
#print axioms ChargeLimit.LocalHaar.Regular.Core.change
#print axioms ChargeLimit.LocalHaar.Regular.Core.formula
#print axioms ChargeLimit.LocalHaar.Regular.Core.density_cont
#print axioms ChargeLimit.LocalHaar.Regular.Core.density_pos
#print axioms ChargeLimit.LocalHaar.coordinate_law
#print axioms ChargeLimit.Asymptotic.dimension
#print axioms ChargeLimit.Asymptotic.gaussian
#print axioms ChargeLimit.Asymptotic.Phase.quadratic
#print axioms ChargeLimit.Asymptotic.Window.quadratic_le
#print axioms ChargeLimit.Asymptotic.Phase.gaussian_int
#print axioms ChargeLimit.Asymptotic.Phase.integral_pos
#print axioms ChargeLimit.Asymptotic.Window.interior
#print axioms ChargeLimit.Asymptotic.Window.exterior
#print axioms ChargeLimit.Asymptotic.Window.full
#print axioms ChargeLimit.Asymptotic.Window.laplace
#print axioms ChargeLimit.Asymptotic.prefactor
#print axioms ChargeLimit.Fluctuation.identify
#print axioms ChargeLimit.Fluctuation.intrinsic
#print axioms ChargeLimit.Fluctuation.smooth
#print axioms ChargeLimit.Fluctuation.phase
#print axioms ChargeLimit.Fluctuation.coefficient_pos
#print axioms ChargeLimit.Fluctuation.asymptotic
#print axioms ChargeLimit.Fluctuation.unscaled
#print axioms ChargeLimit.Fluctuation.difference
#print axioms ChargeLimit.Fluctuation.first_order
#print axioms ChargeLimit.Fluctuation.integrated
#print axioms ChargeLimit.Fluctuation.near
#print axioms ChargeLimit.Fluctuation.separation
#print axioms ChargeLimit.Fluctuation.signed
#print axioms ChargeLimit.Fluctuation.massless
#print axioms ChargeLimit.Asymptotic.Gaussian.entries
#print axioms ChargeLimit.Asymptotic.Gaussian.positive
#print axioms ChargeLimit.Asymptotic.Gaussian.symmetric
#print axioms ChargeLimit.Asymptotic.Gaussian.normalize
#print axioms ChargeLimit.Asymptotic.Gaussian.Frame.congruence
#print axioms ChargeLimit.Asymptotic.Gaussian.Frame.jacobian
#print axioms ChargeLimit.Asymptotic.Gaussian.evaluate
#print axioms ChargeLimit.Asymptotic.Gaussian.log_mass
#print axioms ChargeLimit.Fluctuation.positive_det
#print axioms ChargeLimit.Fluctuation.explicit
#print axioms ChargeLimit.Fluctuation.relative
#print axioms ChargeLimit.Fluctuation.signed_relative
#print axioms ChargeLimit.Fluctuation.loops
#print axioms ChargeLimit.ThermalJet.Regular.global
#print axioms ChargeLimit.ThermalJet.scaled_upper
#print axioms ChargeLimit.ThermalJet.Moving.remainder
#print axioms ChargeLimit.ThermalJet.Moving.expansion
#print axioms ChargeLimit.ThermalJet.Expansion.logs
#print axioms ChargeLimit.Fluctuation.scaled_expansion
#print axioms ChargeLimit.Fluctuation.gauge_exchange
#print axioms ChargeLimit.Fluctuation.second_order
#print axioms ChargeLimit.Fluctuation.rays
#print axioms ChargeLimit.LogDet.Has.det
#print axioms ChargeLimit.LogDet.jacobi
#print axioms ChargeLimit.Fluctuation.loop_explicit
#print axioms ChargeLimit.Fluctuation.formula
#print axioms ChargeLimit.Fluctuation.explicit_rays
#print axioms ChargeLimit.Fluctuation.cutoff_limit
#print axioms ChargeLimit.Fluctuation.intrinsic_shift
#print axioms ChargeLimit.Fluctuation.split_response
#print axioms ChargeLimit.Fluctuation.shell_response
#print axioms ChargeLimit.Fluctuation.shell_rays
#print axioms ChargeLimit.Fluctuation.compare_cutoffs
#print axioms ChargeLimit.Fluctuation.diagonal
#print axioms ChargeLimit.Fluctuation.symmetric
#print axioms ChargeLimit.Fluctuation.tangent_secants
#print axioms ChargeLimit.Fluctuation.insensitive
#print axioms ChargeLimit.Fluctuation.gauge_invariance
#print axioms ChargeLimit.Fluctuation.signed_invariance
#print axioms ChargeLimit.Fluctuation.gauge_identity
#print axioms ChargeLimit.Fluctuation.gradients
#print axioms ChargeLimit.Fluctuation.transverse
#print axioms ChargeLimit.FreeHessian.action_eq
#print axioms ChargeLimit.FreeHessian.joint
#print axioms ChargeLimit.FreeHessian.entry
#print axioms ChargeLimit.FreeHessian.entries
#print axioms ChargeLimit.FreeHessian.row
#print axioms ChargeLimit.FreeHessian.decay
#print axioms ChargeLimit.FreeHessian.panel_sum
#print axioms ChargeLimit.FreeHessian.potential_flip
#print axioms ChargeLimit.FreeHessian.stationary
#print axioms ChargeLimit.FreeHessian.reduction
#print axioms ChargeLimit.FreeHessian.trace_bound
#print axioms ChargeLimit.FreeHessian.shell_bound
#print axioms ChargeLimit.FreeHessian.diagonal_bound
#print axioms ChargeLimit.FreeHessian.gauge_bound
#print axioms ChargeLimit.FreeHessian.uniform_ball
#print axioms ChargeLimit.FreeHessian.inverse_ball
#print axioms ChargeLimit.FreeHessian.segment_bound
#print axioms ChargeLimit.FreeHessian.fine_bound
#print axioms ChargeLimit.FreeHessian.third_bound
#print axioms ChargeLimit.FreeHessian.log_cubic
#print axioms ChargeLimit.FreeHessian.quad_bound
#print axioms ChargeLimit.FreeHessian.fine_cubic
#print axioms ChargeLimit.FreeHessian.loop_value
#print axioms ChargeLimit.FreeHessian.branch_cubic
#print axioms ChargeLimit.FreeHessian.coarse_estimate
#print axioms ChargeLimit.FreeHessian.identify_leading
#print axioms ChargeLimit.FreeHessian.branch_expansion
#print axioms ChargeLimit.FreeHessian.gauge_cubic
#print axioms ChargeLimit.FreeHessian.gauge_ray
#print axioms ChargeLimit.FreeHessian.varying
#print axioms ChargeLimit.FreeHessian.relative
#print axioms ChargeLimit.LocalHaar.Regular.Core.density_jac
#print axioms ChargeLimit.LocalHaar.Regular.Core.exact_density
#print axioms ChargeLimit.LocalHaar.cosine
#print axioms ChargeLimit.LocalHaar.factor
#print axioms ChargeLimit.LocalHaar.positive
#print axioms ChargeLimit.LocalHaar.log_bound
#print axioms ChargeLimit.LocalHaar.sandwich
#print axioms ChargeLimit.LocalHaar.uniform
#print axioms ChargeLimit.LocalHaar.Window.law_on
#print axioms ChargeLimit.FreeHessian.tile_bound
#print axioms ChargeLimit.FreeHessian.tile_error
#print axioms ChargeLimit.FreeHessian.extend_mass
#print axioms ChargeLimit.FreeHessian.grab_mass
#print axioms ChargeLimit.FreeHessian.form_sum
#print axioms ChargeLimit.FreeHessian.shifted_error
#print axioms ChargeLimit.FreeHessian.phase_error
#print axioms ChargeLimit.FreeHessian.active_box
#print axioms ChargeLimit.FreeHessian.amplitude_product
#print axioms ChargeLimit.FreeHessian.amplitude_bound
#print axioms ChargeLimit.Saddle.Model
#print axioms ChargeLimit.Saddle.models
#print axioms ChargeLimit.Saddle.geometry
#print axioms ChargeLimit.Saddle.windows
#print axioms ChargeLimit.Saddle.size_lower
#print axioms ChargeLimit.Saddle.size_upper
#print axioms ChargeLimit.Saddle.coercive
#print axioms ChargeLimit.Saddle.zoom_error
#print axioms ChargeLimit.Saddle.weighted
#print axioms ChargeLimit.Saddle.mass
#print axioms ChargeLimit.Saddle.integral_hi
#print axioms ChargeLimit.Saddle.integral_lo
#print axioms ChargeLimit.Saddle.global_hi
#print axioms ChargeLimit.Saddle.comparison
#print axioms ChargeLimit.Saddle.vacuum_bound
#print axioms ChargeLimit.Saddle.scaled_bound
#print axioms ChargeLimit.Saddle.to_scaled
#print axioms ChargeLimit.Saddle.doubling
#print axioms ChargeLimit.Saddle.cancel
#print axioms ChargeLimit.Saddle.subtract
#print axioms ChargeLimit.Saddle.common_error
#print axioms ChargeLimit.Saddle.estimate
#print axioms ChargeLimit.Saddle.width_pos
#print axioms ChargeLimit.Saddle.scaled_tail
#print axioms ChargeLimit.Saddle.quantitative
#print axioms ChargeLimit.Saddle.width_limit
#print axioms ChargeLimit.Saddle.scale_limit
#print axioms ChargeLimit.Saddle.limits
#print axioms ChargeLimit.Saddle.growing
#print axioms ChargeLimit.Saddle.ray_law
#print axioms ChargeLimit.Saddle.joint
#print axioms ChargeLimit.Propagator.frequency_injective
#print axioms ChargeLimit.Propagator.anti
#print axioms ChargeLimit.Propagator.gap
#print axioms ChargeLimit.Propagator.eigen_pos
#print axioms ChargeLimit.Propagator.inverse_bound
#print axioms ChargeLimit.Propagator.trace_bound
#print axioms ChargeLimit.Propagator.moment_bound
#print axioms ChargeLimit.Propagator.real_part
#print axioms ChargeLimit.Propagator.star_flat
#print axioms ChargeLimit.Propagator.gram_action
#print axioms ChargeLimit.Propagator.orthogonal
#print axioms ChargeLimit.Propagator.complete
#print axioms ChargeLimit.Propagator.cancels
#print axioms ChargeLimit.Propagator.green_action
#print axioms ChargeLimit.Propagator.diagonal
#print axioms ChargeLimit.Propagator.row
#print axioms ChargeLimit.Propagator.col
#print axioms ChargeLimit.Propagator.uniform
#print axioms ChargeLimit.Schatten.square
#print axioms ChargeLimit.Schatten.adjoint
#print axioms ChargeLimit.Schatten.trace
#print axioms ChargeLimit.Schatten.operator
#print axioms ChargeLimit.Schatten.left
#print axioms ChargeLimit.Schatten.right
#print axioms ChargeLimit.Schatten.same
#print axioms ChargeLimit.Schatten.insert
#print axioms ChargeLimit.Schatten.sandwich
#print axioms ChargeLimit.Schatten.weighted
#print axioms ChargeLimit.Schatten.entry
#print axioms ChargeLimit.Propagator.spin_basis
#print axioms ChargeLimit.Propagator.wilson_free
#print axioms ChargeLimit.Propagator.flat_free
#print axioms ChargeLimit.Propagator.green_clean
#print axioms ChargeLimit.Propagator.weighted_square
#print axioms ChargeLimit.Propagator.probe
#print axioms ChargeLimit.Propagator.color_trace
#print axioms ChargeLimit.Propagator.trace_pair
#print axioms ChargeLimit.Relative.Bound.mul
#print axioms ChargeLimit.Relative.Bound.change
#print axioms ChargeLimit.Relative.Cost.actual
#print axioms ChargeLimit.Relative.Cost.mul
#print axioms ChargeLimit.Relative.Cost.pow
#print axioms ChargeLimit.Relative.limit_bound
#print axioms ChargeLimit.Relative.Cost.series
#print axioms ChargeLimit.Relative.contract
#print axioms ChargeLimit.Relative.inverse_root
#print axioms ChargeLimit.Relative.sign
#print axioms ChargeLimit.Relative.physical
#print axioms ChargeLimit.Relative.variation
#print axioms ChargeLimit.Relative.linear
#print axioms ChargeLimit.Relative.Bound.det
#print axioms ChargeLimit.Relative.Bound.unit
#print axioms ChargeLimit.Relative.ratio_eq
#print axioms ChargeLimit.Relative.bounded
#print axioms ChargeLimit.Relative.nonzero
#print axioms ChargeLimit.Relative.invertible
#print axioms ChargeLimit.Relative.relative_pf
#print axioms ChargeLimit.Relative.positive
#print axioms ChargeLimit.Relative.complex_dirac
#print axioms ChargeLimit.Relative.analytic
#print axioms ChargeLimit.ComplexLink.real_color
#print axioms ChargeLimit.ComplexLink.local_bound
#print axioms ChargeLimit.ComplexLink.orthogonal
#print axioms ChargeLimit.ComplexLink.column_identity
#print axioms ChargeLimit.ComplexLink.color_quadratic
#print axioms ChargeLimit.ComplexLink.Small.price
#print axioms ChargeLimit.ComplexLink.backward_real
#print axioms ChargeLimit.ComplexLink.orientations
#print axioms ChargeLimit.ComplexLink.wilson_real
#print axioms ChargeLimit.ComplexLink.assemble
#print axioms ChargeLimit.ComplexLink.wilson_diff
#print axioms ChargeLimit.ComplexLink.regular
#print axioms ChargeLimit.ComplexLink.exists_domain
#print axioms ChargeLimit.ComplexLink.Domain.disk
#print axioms ChargeLimit.ComplexLink.Domain.physical
#print axioms ChargeLimit.ComplexLink.from_field
#print axioms ChargeLimit.ComplexLink.positive
#print axioms ChargeLimit.ComplexLink.pf_positive
#print axioms ChargeLimit.DiskJet.Region.slope
#print axioms ChargeLimit.DiskJet.log_region
#print axioms ChargeLimit.DiskJet.match_terms
#print axioms ChargeLimit.DiskJet.expansion
#print axioms ChargeLimit.DiskJet.Region.taylor
#print axioms ChargeLimit.DiskJet.Region.series
#print axioms ChargeLimit.DiskJet.Region.cubic
#print axioms ChargeLimit.Massless.real_value
#print axioms ChargeLimit.Massless.uniform
#print axioms ChargeLimit.Massless.axis
#print axioms ChargeLimit.Massless.second
#print axioms ChargeLimit.Massless.leading
#print axioms ChargeLimit.Massless.Chart.series
#print axioms ChargeLimit.Massless.Chart.coefficients
#print axioms ChargeLimit.Massless.Chart.curvature_bound
#print axioms ChargeLimit.Massless.Chart.cubic
#print axioms ChargeLimit.Massless.Chart.secant
#print axioms ChargeLimit.Massless.rate
#print axioms ChargeLimit.Massless.varying
#print axioms ChargeLimit.Saddle.full_estimate
#print axioms ChargeLimit.Saddle.full_growth
#print axioms ChargeLimit.Saddle.full_joint
#print axioms ChargeLimit.Saddle.fermion_eq
#print axioms ChargeLimit.Saddle.fermion_bound
#print axioms ChargeLimit.Saddle.signed_bound
#print axioms ChargeLimit.Saddle.signed_ray
#print axioms ChargeLimit.Saddle.signed_cubic
#print axioms ChargeLimit.Saddle.full_rate
#print axioms ChargeLimit.Laplace.Probe.restore_group
#print axioms ChargeLimit.Laplace.Probe.restore_tangent
#print axioms ChargeLimit.Laplace.Probe.zero_sum
#print axioms ChargeLimit.Laplace.Probe.phase_eq
#print axioms ChargeLimit.Laplace.Probe.stamp_total
#print axioms ChargeLimit.Laplace.Probe.phase_control
#print axioms ChargeLimit.Laplace.Probe.major_small
#print axioms ChargeLimit.Laplace.Probe.Constants.tame
#print axioms ChargeLimit.Laplace.Probe.turn_field
#print axioms ChargeLimit.Laplace.Probe.turn_raw
#print axioms ChargeLimit.Laplace.Probe.average_eq
#print axioms ChargeLimit.Laplace.Probe.Regime.logs
#print axioms ChargeLimit.Laplace.Probe.uniform
#print axioms ChargeLimit.Laplace.Probe.coefficient
#print axioms ChargeLimit.Saddle.Matching.Pair.zero
#print axioms ChargeLimit.Saddle.Matching.Pair.all
#print axioms ChargeLimit.Saddle.Matching.cancellation
#print axioms ChargeLimit.Saddle.Matching.quantitative
#print axioms ChargeLimit.Saddle.Matching.shrinking
#print axioms ChargeLimit.Saddle.Matching.joint
#print axioms ChargeLimit.Saddle.Matching.coefficients
#print axioms ChargeLimit.Saddle.Matching.both
#print axioms ChargeLimit.Screening.curvature
#print axioms ChargeLimit.Screening.equations
#print axioms ChargeLimit.Screening.polar
#print axioms ChargeLimit.Screening.pf_trace
#print axioms ChargeLimit.Screening.formula
#print axioms ChargeLimit.Screening.along
#print axioms ChargeLimit.Screening.g_diag
#print axioms ChargeLimit.Screening.r_diag
#print axioms ChargeLimit.Screening.Equations.vertex_eq
#print axioms ChargeLimit.Screening.Equations.contact_eq
#print axioms ChargeLimit.Screening.L_trace
#print axioms ChargeLimit.Screening.longitudinal
#print axioms ChargeLimit.Screening.difference
#print axioms ChargeLimit.Screening.seam
#print axioms ChargeLimit.Screening.discrete
#print axioms ChargeLimit.Screening.wilson_limit
#print axioms ChargeLimit.Screening.screening_eq
#print axioms ChargeLimit.Screening.modes
#print axioms ChargeLimit.Annulus.angular
#print axioms ChargeLimit.Annulus.logarithm
#print axioms ChargeLimit.Annulus.third
#print axioms ChargeLimit.Annulus.fifth
#print axioms ChargeLimit.Annulus.boundary
#print axioms ChargeLimit.Annulus.midpoint
#print axioms ChargeLimit.Infrared.smooth
#print axioms ChargeLimit.Infrared.at_zero
#print axioms ChargeLimit.Infrared.uniform
#print axioms ChargeLimit.Infrared.term_bound
#print axioms ChargeLimit.Infrared.logarithm
#print axioms ChargeLimit.Infrared.replacement
#print axioms ChargeLimit.Infrared.conventional
#print axioms ChargeLimit.Infrared.fourfold
#print axioms ChargeLimit.Infrared.limit
#print axioms ChargeLimit.HardStep.measured
#print axioms ChargeLimit.HardStep.form
#print axioms ChargeLimit.HardStep.identity
#print axioms ChargeLimit.HardStep.integrated
#print axioms ChargeLimit.HardStep.logarithm
#print axioms ChargeLimit.HardStep.limit
#print axioms ChargeLimit.HardStep.quartic
#print axioms ChargeLimit.HardStep.secant
#print axioms ChargeLimit.HardStep.error
#print axioms ChargeLimit.HardStep.measured_log
#print axioms ChargeLimit.HardStep.measured_limit
#print axioms ChargeLimit.LocalResponse.moments
#print axioms ChargeLimit.LocalResponse.exists_core
#print axioms ChargeLimit.LocalResponse.diagonal
#print axioms ChargeLimit.LocalResponse.pair_bound
#print axioms ChargeLimit.LocalResponse.schur
#print axioms ChargeLimit.LocalResponse.identity
#print axioms ChargeLimit.LocalResponse.exponential
#print axioms ChargeLimit.LocalResponse.decay
#print axioms ChargeLimit.LocalResponse.weighted
#print axioms ChargeLimit.LocalResponse.row_sum
#print axioms ChargeLimit.GaugeWave.travel
#print axioms ChargeLimit.GaugeWave.ward
#print axioms ChargeLimit.GaugeWave.area
#print axioms ChargeLimit.GaugeWave.wilson
#print axioms ChargeLimit.HardStep.split
#print axioms ChargeLimit.HardStep.bounded
#print axioms ChargeLimit.HardStep.signed_log
#print axioms ChargeLimit.HardStep.signed_limit
#print axioms ChargeLimit.HardStep.difference
#print axioms ChargeLimit.HardStep.quantitative
#print axioms ChargeLimit.HardStep.sixth
#print axioms ChargeLimit.HardStep.simultaneous
#print axioms ChargeLimit.HardStep.estimates
#print axioms ChargeLimit.HardStep.joint
#print axioms ChargeLimit.HardStep.original
#print axioms ChargeLimit.HardStep.actual
#print axioms ChargeLimit.HardStep.coefficient_limit
#print axioms ChargeLimit.AxialSchur.source
#print axioms ChargeLimit.AxialSchur.fine
#print axioms ChargeLimit.AxialSchur.multiplier
#print axioms ChargeLimit.AxialSchur.optimum
#print axioms ChargeLimit.AxialSchur.cost
#print axioms ChargeLimit.AxialSchur.physical
#print axioms ChargeLimit.AxialSchur.strict
#print axioms ChargeLimit.AxialSchur.correction
#print axioms ChargeLimit.AxialSchur.defect
#print axioms ChargeLimit.AxialSchur.logarithm
#print axioms ChargeLimit.AxialSchur.joint
#print axioms ChargeLimit.AxialSchur.coefficient_limit
#print axioms ChargeLimit.Brascamp.Grid.Rates.poisson
#print axioms ChargeLimit.Brascamp.Grid.commute_D
#print axioms ChargeLimit.Brascamp.Grid.Rates.bochner
#print axioms ChargeLimit.Brascamp.Grid.Rates.resolvent
#print axioms ChargeLimit.Brascamp.Grid.Rates.covariance
#print axioms ChargeLimit.Brascamp.Mesh.connected
#print axioms ChargeLimit.Brascamp.Mesh.Jet.riemann
#print axioms ChargeLimit.Brascamp.Mesh.bend_to
#print axioms ChargeLimit.Brascamp.Mesh.Strong.lower
#print axioms ChargeLimit.Brascamp.Mesh.Lower.covariance_bound
#print axioms ChargeLimit.Brascamp.Mesh.Lower.product
#print axioms ChargeLimit.Brascamp.Mesh.Lower.poincare
#print axioms ChargeLimit.Brascamp.Mesh.hess_tilt
#print axioms ChargeLimit.Brascamp.Mesh.tilted_variance
#print axioms ChargeLimit.Brascamp.Mesh.Lower.laplace
#print axioms ChargeLimit.Brascamp.Mesh.Lower.square
#print axioms ChargeLimit.Brascamp.Mesh.Lower.tail
#print axioms ChargeLimit.Brascamp.Mesh.Lower.excursion
#print axioms ChargeLimit.BoxLaw.weighted_gap
#print axioms ChargeLimit.BoxLaw.energy_second
#print axioms ChargeLimit.BoxLaw.lower
#print axioms ChargeLimit.BoxLaw.centered
#print axioms ChargeLimit.BoxLaw.Region.mixed
#print axioms ChargeLimit.BoxLaw.Region.square
#print axioms ChargeLimit.BoxLaw.Region.excursion
#print axioms ChargeLimit.BoxLaw.Region.tail
#print axioms ChargeLimit.BoxLaw.Region.face
#print axioms ChargeLimit.BoxLaw.Region.change
#print axioms ChargeLimit.BoxLaw.rate_exists
#print axioms ChargeLimit.BoxLaw.Rate.slow
#print axioms ChargeLimit.BoxLaw.Rate.damp
#print axioms ChargeLimit.BoxLaw.Region.stiff_bound
#print axioms ChargeLimit.BoxLaw.optimal
#print axioms ChargeLimit.BoxLaw.Region.score_covariance
#print axioms ChargeLimit.BoxLaw.Valid.smooth
#print axioms ChargeLimit.BoxLaw.Valid.second
#print axioms ChargeLimit.BoxLaw.Region.identity
#print axioms ChargeLimit.BoxLaw.exponential
#print axioms ChargeLimit.BoxLaw.summable_rows
#print axioms ChargeLimit.BoxLaw.profile
#print axioms ChargeLimit.BoxLaw.SmallLoops.links
#print axioms ChargeLimit.BoxLaw.volume_pack
#print axioms ChargeLimit.BoxLaw.Fit.integrate
#print axioms ChargeLimit.BoxLaw.Fit.coefficient
#print axioms ChargeLimit.BoxLaw.Fit.uniform
#print axioms ChargeLimit.BoxLaw.Fit.regular
#print axioms ChargeLimit.BoxLaw.Fit.stationary
#print axioms ChargeLimit.BoxLaw.Fit.frechet
#print axioms ChargeLimit.BoxLaw.setup
#print axioms ChargeLimit.BoxLaw.Setup.diagonal
#print axioms ChargeLimit.BoxLaw.Setup.symmetric
#print axioms ChargeLimit.BoxLaw.Invariant.stationary
#print axioms ChargeLimit.BoxLaw.Tiles.weights
#print axioms ChargeLimit.BoxLaw.Region.mass_error
#print axioms ChargeLimit.BoxLaw.Setup.tail_second
#print axioms ChargeLimit.BoxLaw.Setup.comparison
#print axioms ChargeLimit.BoxLaw.Setup.entry_bound
#print axioms ChargeLimit.BoxLaw.Setup.entries
#print axioms ChargeLimit.BoxLaw.Setup.rows
#print axioms ChargeLimit.BoxLaw.Setup.variation
#print axioms ChargeLimit.BoxLaw.Setup.gradients
#print axioms ChargeLimit.BoxLaw.Setup.divergence
#print axioms ChargeLimit.BoxLaw.Setup.area
#print axioms ChargeLimit.BoxLaw.Setup.measured
#print axioms ChargeLimit.BoxLaw.Setup.estimates
#print axioms ChargeLimit.BoxLaw.Setup.readings
#print axioms ChargeLimit.BoxLaw.logarithm
#print axioms ChargeLimit.BoxLaw.Readings.joint
#print axioms ChargeLimit.BoxLaw.Readings.at_log
#print axioms ChargeLimit.BoxLaw.Region.half
#print axioms ChargeLimit.BoxLaw.Region.radial
#print axioms ChargeLimit.BoxLaw.Controlled.poincare
#print axioms ChargeLimit.BoxLaw.Controlled.twice
#print axioms ChargeLimit.BoxLaw.Controlled.moment
#print axioms ChargeLimit.BoxLaw.Controlled.cover_bound
#print axioms ChargeLimit.BoxLaw.fourth_cover
#print axioms ChargeLimit.BoxLaw.fourth_moment
#print axioms ChargeLimit.BoxLaw.excess_bound
#print axioms ChargeLimit.BoxLaw.haar_bound
#print axioms ChargeLimit.BoxLaw.phase_bound
#print axioms ChargeLimit.BoxLaw.phase_zero
#print axioms ChargeLimit.BoxLaw.phase_physical
#print axioms ChargeLimit.BoxLaw.centeredScore_eq
#print axioms ChargeLimit.BoxLaw.Region.partial_centered
#print axioms ChargeLimit.BoxLaw.Region.column
#print axioms ChargeLimit.BoxLaw.scores
#print axioms ChargeLimit.BoxLaw.Scores.exponential
#print axioms ChargeLimit.BoxLaw.Scores.uniform
#print axioms ChargeLimit.BoxLaw.fourth_symmetric
#print axioms ChargeLimit.BoxLaw.Profile.four
#print axioms ChargeLimit.BoxLaw.PhaseBound.jet
#print axioms ChargeLimit.BoxLaw.PhaseBound.layer_second
#print axioms ChargeLimit.BoxLaw.PhaseBound.layer_fourth
#print axioms ChargeLimit.BoxLaw.PhaseBound.taylor
#print axioms ChargeLimit.BoxLaw.Scores.curvature
#print axioms ChargeLimit.BoxLaw.Scores.taylor
#print axioms ChargeLimit.BoxLaw.log_quadratic
#print axioms ChargeLimit.BoxLaw.Scores.expansion
#print axioms ChargeLimit.BoxLaw.Setup.expansion
#print axioms ChargeLimit.BoxLaw.polarized_probe
#print axioms ChargeLimit.BoxLaw.cubic_section
#print axioms ChargeLimit.BoxLaw.quartic_section
#print axioms ChargeLimit.BoxLaw.Expansion.compare
#print axioms ChargeLimit.BoxLaw.minimum_quartic
#print axioms ChargeLimit.BoxLaw.Setup.along
#print axioms ChargeLimit.BoxLaw.Setup.normalized_ball
#print axioms ChargeLimit.BoxLaw.Setup.rate_control
#print axioms ChargeLimit.BoxLaw.Setup.slope
#print axioms ChargeLimit.BoxLaw.Setup.increments
#print axioms ChargeLimit.BoxLaw.Setup.finite_readings
#print axioms ChargeLimit.BoxLaw.finite_logarithm
#print axioms ChargeLimit.BoxLaw.amplitude_bounded
#print axioms ChargeLimit.BoxLaw.FiniteReadings.joint
#print axioms ChargeLimit.BoxLaw.classical_pair
#print axioms ChargeLimit.BoxLaw.Channel.formula
#print axioms ChargeLimit.BoxLaw.Setup.direct
#print axioms ChargeLimit.BoxLaw.direct_logarithm
#print axioms ChargeLimit.BoxLaw.DirectWindow.physical
#print axioms ChargeLimit.BoxLaw.DirectWindow.error
#print axioms ChargeLimit.BoxLaw.DirectWindow.tracking
#print axioms ChargeLimit.BoxLaw.DirectWindow.joint
#print axioms ChargeLimit.BoxLaw.DirectWindow.at_log
#print axioms ChargeLimit.BoxLaw.DirectWindow.density_limit
#print axioms ChargeLimit.BoxLaw.Channel.continuous
#print axioms ChargeLimit.BoxLaw.AffineBound.spec
#print axioms ChargeLimit.BoxLaw.AffineBound.strict
#print axioms ChargeLimit.BoxLaw.fixed_multiplier
#print axioms ChargeLimit.BoxLaw.Setup.calibration
#print axioms ChargeLimit.BoxLaw.calibration
#print axioms ChargeLimit.BoxLaw.Calibration.exact_fit
#print axioms ChargeLimit.BoxLaw.Calibration.inverse_limit
#print axioms ChargeLimit.BoxLaw.Calibration.fit_limit
#print axioms ChargeLimit.BoxLaw.Calibration.shift
#print axioms ChargeLimit.BoxLaw.Calibration.fit_error
#print axioms ChargeLimit.VectorLoop.diff_eq
#print axioms ChargeLimit.VectorLoop.bare_eq
#print axioms ChargeLimit.VectorLoop.ghost_rules
#print axioms ChargeLimit.VectorLoop.completed_flat
#print axioms ChargeLimit.VectorLoop.free_inverses
#print axioms ChargeLimit.VectorLoop.good_vector
#print axioms ChargeLimit.VectorLoop.works_completion
#print axioms ChargeLimit.VectorLoop.torus_real
#print axioms ChargeLimit.VectorLoop.color_dual
#print axioms ChargeLimit.VectorLoop.acted_right
#print axioms ChargeLimit.VectorLoop.exponential_hessian
#print axioms ChargeLimit.VectorLoop.transported_trace
#print axioms ChargeLimit.VectorLoop.wilson_identity
#print axioms ChargeLimit.VectorLoop.wilson_entries
#print axioms ChargeLimit.VectorLoop.gradient_entries
#print axioms ChargeLimit.VectorLoop.vector_rules
#print axioms ChargeLimit.VectorLoop.works_vector
#print axioms ChargeLimit.VectorLoop.scalar_hop
#print axioms ChargeLimit.VectorLoop.vector_hop
#print axioms ChargeLimit.VectorLoop.vector_both
#print axioms ChargeLimit.VectorLoop.ghost_both
#print axioms ChargeLimit.VectorLoop.vector_transverse
#print axioms ChargeLimit.VectorLoop.plane_square
#print axioms ChargeLimit.VectorLoop.total_limit
#print axioms ChargeLimit.VectorLoop.model_smooth
#print axioms ChargeLimit.VectorLoop.coefficient_s
#print axioms ChargeLimit.VectorLoop.coefficient_limit
#print axioms ChargeLimit.VectorLoop.angular
#print axioms ChargeLimit.VectorLoop.chart_safe
#print axioms ChargeLimit.VectorLoop.Change.gradient
#print axioms ChargeLimit.VectorLoop.Change.wilson
#print axioms ChargeLimit.VectorLoop.Change.reg
#print axioms ChargeLimit.VectorLoop.Change.free
#print axioms ChargeLimit.VectorLoop.Change.vector_law
#print axioms ChargeLimit.VectorLoop.Change.total_eq
#print axioms ChargeLimit.VectorLoop.Change.coefficient
#print axioms ChargeLimit.VectorLoop.raw_entry
#print axioms ChargeLimit.VectorLoop.mass_even
#print axioms ChargeLimit.VectorLoop.estimates
#print axioms ChargeLimit.VectorLoop.raw_eq
#print axioms ChargeLimit.VectorLoop.hard_integral
#print axioms ChargeLimit.VectorLoop.soft_integral
#print axioms ChargeLimit.VectorLoop.band_integral
#print axioms ChargeLimit.VectorLoop.assemble
#print axioms ChargeLimit.VectorLoop.expansion
#print axioms ChargeLimit.VectorLoop.subtracted_limit
#print axioms ChargeLimit.VectorLoop.fixed_ratio
#print axioms ChargeLimit.FiniteScreen.lattice_eq
#print axioms ChargeLimit.FiniteScreen.summable_bound
#print axioms ChargeLimit.FiniteScreen.radial_bound
#print axioms ChargeLimit.FiniteScreen.fixed_discrete
#print axioms ChargeLimit.FiniteScreen.low_eq
#print axioms ChargeLimit.FiniteScreen.low_convergence
#print axioms ChargeLimit.FiniteScreen.soft_int
#print axioms ChargeLimit.FiniteScreen.cube_ae
#print axioms ChargeLimit.FiniteScreen.high_limit
#print axioms ChargeLimit.FiniteScreen.boundPart_int
#print axioms ChargeLimit.FiniteScreen.reassemble
#print axioms ChargeLimit.FiniteScreen.vacuum_limit
#print axioms ChargeLimit.FiniteScreen.cost_limit
#print axioms ChargeLimit.FiniteScreen.log_vanish
#print axioms ChargeLimit.FiniteScreen.constant
#print axioms ChargeLimit.FiniteScreen.partner
#print axioms ChargeLimit.FiniteScreen.partner_step
#print axioms ChargeLimit.FiniteScreen.combined
#print axioms ChargeLimit.FiniteScreen.ap_step
#print axioms ChargeLimit.FiniteScreen.step
#print axioms ChargeLimit.FiniteScreen.amplitude
#print axioms ChargeLimit.FiniteScreen.tiny_loss
#print axioms ChargeLimit.FiniteScreen.exact_cost
#print axioms ChargeLimit.FiniteScreen.difference
#print axioms ChargeLimit.FiniteScreen.readout
#print axioms ChargeLimit.FiniteScreen.translation
#print axioms ChargeLimit.FiniteScreen.density_gap
#print axioms ChargeLimit.FiniteScreen.translation_step
#print axioms ChargeLimit.FiniteScreen.joint
#print axioms ChargeLimit.FiniteScreen.prediction
#print axioms ChargeLimit.VectorLoop.FiniteDet.normalized
#print axioms ChargeLimit.VectorLoop.FiniteDet.jacobi
#print axioms ChargeLimit.VectorLoop.FiniteDet.loop
#print axioms ChargeLimit.VectorLoop.FiniteDet.routed
#print axioms ChargeLimit.VectorLoop.FiniteDet.wrap
#print axioms ChargeLimit.VectorLoop.FiniteDet.propagators
#print axioms ChargeLimit.VectorLoop.FiniteDet.weight
#print axioms ChargeLimit.VectorLoop.FiniteDet.finite
#print axioms ChargeLimit.VectorLoop.FiniteDet.trace_eq
#print axioms ChargeLimit.VectorLoop.FiniteDet.nonlinear
#print axioms ChargeLimit.VectorLoop.FiniteDet.Data2.inverse
#print axioms ChargeLimit.VectorLoop.FiniteDet.project
#print axioms ChargeLimit.VectorLoop.FiniteDet.Sampled.realize
#print axioms ChargeLimit.VectorLoop.FiniteDet.gradient_dual
#print axioms ChargeLimit.VectorLoop.FiniteDet.Realizes.inv
#print axioms ChargeLimit.VectorLoop.FiniteDet.replacement
#print axioms ChargeLimit.VectorLoop.FiniteDet.ghost_op
#print axioms ChargeLimit.VectorLoop.FiniteDet.completion_op
#print axioms ChargeLimit.VectorLoop.FiniteDet.faces_ok
#print axioms ChargeLimit.VectorLoop.FiniteDet.ghost_ok
#print axioms ChargeLimit.VectorLoop.FiniteDet.vector_ok
#print axioms ChargeLimit.VectorLoop.FiniteDet.full_loop
#print axioms ChargeLimit.VectorLoop.FiniteDet.same
#print axioms ChargeLimit.VectorLoop.FiniteDet.nonzero
#print axioms ChargeLimit.VectorLoop.FiniteDet.regular
#print axioms ChargeLimit.VectorLoop.MeshLimit.control
#print axioms ChargeLimit.VectorLoop.MeshLimit.Control.taylor
#print axioms ChargeLimit.VectorLoop.MeshLimit.origin
#print axioms ChargeLimit.VectorLoop.MeshLimit.pointwise
#print axioms ChargeLimit.VectorLoop.MeshLimit.far
#print axioms ChargeLimit.VectorLoop.MeshLimit.remainder_int
#print axioms ChargeLimit.VectorLoop.MeshLimit.low_converges
#print axioms ChargeLimit.VectorLoop.MeshLimit.excess_limit
#print axioms ChargeLimit.VectorLoop.MeshLimit.discrepancy
#print axioms ChargeLimit.VectorLoop.MeshLimit.reading_eq
#print axioms ChargeLimit.VectorLoop.MeshLimit.comparison
#print axioms ChargeLimit.VectorLoop.MeshLimit.asymptotic
#print axioms ChargeLimit.VectorLoop.MeshLimit.gauge_eq
#print axioms ChargeLimit.VectorLoop.MeshLimit.gauge_limit
#print axioms ChargeLimit.VectorLoop.MeshLimit.schur_limit
#print axioms ChargeLimit.VectorLoop.MeshLimit.coupled_limit
#print axioms ChargeLimit.VectorLoop.MeshLimit.measured_limit
#print axioms ChargeLimit.VectorLoop.MeshLimit.unit_scale
#print axioms ChargeLimit.VectorLoop.MeshLimit.gauge_step
#print axioms ChargeLimit.VectorLoop.MeshLimit.coupled_step
#print axioms ChargeLimit.VectorLoop.MeshLimit.measured_step
#print axioms ChargeLimit.VectorLoop.RealWave.polarize
#print axioms ChargeLimit.VectorLoop.RealWave.backward_s
#print axioms ChargeLimit.VectorLoop.RealWave.wilson_s
#print axioms ChargeLimit.VectorLoop.RealWave.smooth
#print axioms ChargeLimit.VectorLoop.RealWave.real_plane
#print axioms ChargeLimit.VectorLoop.RealWave.signal_at
#print axioms ChargeLimit.VectorLoop.RealWave.link_eq
#print axioms ChargeLimit.VectorLoop.RealWave.first
#print axioms ChargeLimit.VectorLoop.RealWave.invariant
#print axioms ChargeLimit.VectorLoop.RealWave.corners_eq
#print axioms ChargeLimit.VectorLoop.RealWave.forward_eq
#print axioms ChargeLimit.VectorLoop.RealWave.backward_eq
#print axioms ChargeLimit.VectorLoop.RealWave.wilson_eq
#print axioms ChargeLimit.VectorLoop.RealWave.energy_eq
#print axioms ChargeLimit.VectorLoop.RealWave.pair_eq
#print axioms ChargeLimit.VectorLoop.RealWave.regular
#print axioms ChargeLimit.VectorLoop.RealWave.twice_energy
#print axioms ChargeLimit.VectorLoop.RealWave.mixed_neg
#print axioms ChargeLimit.VectorLoop.RealWave.response_eq
#print axioms ChargeLimit.VectorLoop.RealWave.joint_eq
#print axioms ChargeLimit.VectorLoop.RealWave.joint_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.phase_shift
#print axioms ChargeLimit.VectorLoop.Holonomy.wilson_shift
#print axioms ChargeLimit.VectorLoop.Holonomy.gradient_diag
#print axioms ChargeLimit.VectorLoop.Holonomy.wilson_diag
#print axioms ChargeLimit.VectorLoop.Holonomy.ghost_diag
#print axioms ChargeLimit.VectorLoop.Holonomy.vector_diag
#print axioms ChargeLimit.VectorLoop.Holonomy.energy_sum
#print axioms ChargeLimit.VectorLoop.Holonomy.lattice_period
#print axioms ChargeLimit.VectorLoop.Holonomy.vanishes
#print axioms ChargeLimit.VectorLoop.Holonomy.profile_scale
#print axioms ChargeLimit.VectorLoop.Holonomy.bound
#print axioms ChargeLimit.VectorLoop.Holonomy.stencil_bound
#print axioms ChargeLimit.VectorLoop.Holonomy.subtracted
#print axioms ChargeLimit.VectorLoop.Holonomy.tail
#print axioms ChargeLimit.VectorLoop.Holonomy.absolute
#print axioms ChargeLimit.VectorLoop.Holonomy.constant_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.finite_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.gauge_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.combined_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.measured_limit
#print axioms ChargeLimit.VectorLoop.Holonomy.unit_mass
#print axioms ChargeLimit.VectorLoop.Holonomy.gauge_step
#print axioms ChargeLimit.VectorLoop.Holonomy.combined_step
#print axioms ChargeLimit.VectorLoop.Holonomy.measured_step
#print axioms ChargeLimit.VectorLoop.FlatGauge.step
#print axioms ChargeLimit.VectorLoop.FlatGauge.longitudinal
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.prefix
#print axioms ChargeLimit.VectorLoop.FlatGauge.action
#print axioms ChargeLimit.VectorLoop.FlatGauge.unit
#print axioms ChargeLimit.VectorLoop.FlatGauge.test_edge
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.R_eq
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.W_eq
#print axioms ChargeLimit.VectorLoop.FlatGauge.Same.inv
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.gradient
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.wilson
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.ghost
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.vector
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.det
#print axioms ChargeLimit.VectorLoop.FlatGauge.Pure.nonzero
#print axioms ChargeLimit.VectorLoop.FlatGauge.ward
#print axioms ChargeLimit.VectorLoop.FlatGauge.cancel
#print axioms ChargeLimit.VectorLoop.FlatGauge.longitudinal_loop
#print axioms ChargeLimit.VectorLoop.FlatGauge.combined_zero
#print axioms ChargeLimit.VectorLoop.Secant.W_flip
#print axioms ChargeLimit.VectorLoop.Secant.even
#print axioms ChargeLimit.VectorLoop.Secant.stationary
#print axioms ChargeLimit.VectorLoop.Secant.logarithm
#print axioms ChargeLimit.VectorLoop.Secant.variation
#print axioms ChargeLimit.VectorLoop.Secant.gauge_fixed
#print axioms ChargeLimit.VectorLoop.Secant.joint_fixed
#print axioms ChargeLimit.VectorLoop.Secant.near_all
#print axioms ChargeLimit.VectorLoop.Secant.width
#print axioms ChargeLimit.VectorLoop.Secant.Window.eventual
#print axioms ChargeLimit.VectorLoop.Secant.Window.gauge_limit
#print axioms ChargeLimit.VectorLoop.Secant.Window.joint_limit
#print axioms ChargeLimit.VectorLoop.Secant.Window.step
#print axioms ChargeLimit.VectorLoop.Secant.experiment
#print axioms ChargeLimit.VectorLoop.WindowBound.zero_free
#print axioms ChargeLimit.VectorLoop.WindowBound.Probe.linear_bound
#print axioms ChargeLimit.VectorLoop.WindowBound.taylor
#print axioms ChargeLimit.VectorLoop.WindowBound.wilson_cost
#print axioms ChargeLimit.VectorLoop.WindowBound.joint_remainder
#print axioms ChargeLimit.VectorLoop.WindowBound.polynomial
#print axioms ChargeLimit.VectorLoop.WindowBound.simultaneous
#print axioms ChargeLimit.VectorLoop.WindowBound.step
#print axioms ChargeLimit.VectorLoop.WindowBound.explicit
#print axioms ChargeLimit.Bulk.nodes
#print axioms ChargeLimit.Bulk.analytic
#print axioms ChargeLimit.Bulk.massless
#print axioms ChargeLimit.Bulk.local_average
#print axioms ChargeLimit.Bulk.fiber_bound
#print axioms ChargeLimit.Bulk.cube_bound
#print axioms ChargeLimit.Bulk.tree_law
#print axioms ChargeLimit.Bulk.square_law
#print axioms ChargeLimit.Bulk.lower
#print axioms ChargeLimit.Bulk.upper
#print axioms ChargeLimit.Bulk.pressure
#print axioms ChargeLimit.Bulk.two_sided
#print axioms ChargeLimit.Bulk.moment
#print axioms ChargeLimit.Bulk.tail
#print axioms ChargeLimit.Bulk.vacuum_tail
#print axioms ChargeLimit.Bulk.energy
#print axioms ChargeLimit.Bulk.words
#print axioms ChargeLimit.Bulk.joint
#print axioms ChargeLimit.Bulk.strong
#print axioms ChargeLimit.Bulk.denominator
#print axioms ChargeLimit.Bulk.equivalence
#print axioms ChargeLimit.Bulk.normalizers
#print axioms ChargeLimit.Bulk.recover
#print axioms ChargeLimit.Bulk.localize
#print axioms ChargeLimit.Bulk.criterion
#print axioms ChargeLimit.Bulk.cold_limit
#print axioms ChargeLimit.Bulk.small_support
#print axioms ChargeLimit.Bulk.standard_limit
#print axioms ChargeLimit.Bulk.pressures
#print axioms ChargeLimit.Plaquettes.density
#print axioms ChargeLimit.Plaquettes.upper
#print axioms ChargeLimit.Plaquettes.integral_mixed
#print axioms ChargeLimit.Plaquettes.entropy
#print axioms ChargeLimit.Plaquettes.resolution
#print axioms ChargeLimit.Plaquettes.anti
#print axioms ChargeLimit.Plaquettes.lower
#print axioms ChargeLimit.Plaquettes.all_upper
#print axioms ChargeLimit.Plaquettes.fluctuations
#print axioms ChargeLimit.Plaquettes.collapse
#print axioms ChargeLimit.Plaquettes.variational
#print axioms ChargeLimit.Plaquettes.measured_sandwich
#print axioms ChargeLimit.Plaquettes.Thermal.contact
#print axioms ChargeLimit.Plaquettes.Thermal.signed
#print axioms ChargeLimit.Plaquettes.Thermal.amplitude
#print axioms ChargeLimit.Plaquettes.Path.vanish
#print axioms ChargeLimit.Plaquettes.Path.moderate
#print axioms ChargeLimit.Plaquettes.admits
#print axioms ChargeLimit.Plaquettes.Path.subtract
#print axioms ChargeLimit.Plaquettes.Path.diverge
#print axioms ChargeLimit.Plaquettes.simultaneous
#print axioms ChargeLimit.Plaquettes.ordered_zero
#print axioms ChargeLimit.Plaquettes.supply
#print axioms ChargeLimit.Plaquettes.physical
#print axioms ChargeLimit.JointLaw.Aligned.law
#print axioms ChargeLimit.JointLaw.conditional
#print axioms ChargeLimit.JointLaw.closest
#print axioms ChargeLimit.JointLaw.expense
#print axioms ChargeLimit.JointLaw.prediction
#print axioms ChargeLimit.JointLaw.coercive
#print axioms ChargeLimit.JointLaw.quadratic
#print axioms ChargeLimit.JointLaw.spectral
#print axioms ChargeLimit.JointLaw.constant
#print axioms ChargeLimit.JointLaw.Spectral.full
#print axioms ChargeLimit.JointLaw.Spectral.eigenvalues
#print axioms ChargeLimit.JointLaw.Spectral.determinant
#print axioms ChargeLimit.JointLaw.chiral_scale
#print axioms ChargeLimit.JointLaw.Spectral.chiral_det
#print axioms ChargeLimit.JointLaw.compact
#print axioms ChargeLimit.JointLaw.limit_bounds
#print axioms ChargeLimit.JointLaw.positive
#print axioms ChargeLimit.JointLaw.nonsingular
#print axioms ChargeLimit.JointLaw.opposite
#print axioms ChargeLimit.JointLaw.strong
#print axioms ChargeLimit.JointLaw.simultaneous
#print axioms ChargeLimit.JointLaw.physical
#print axioms ChargeLimit.JointLaw.Budget.chain
#print axioms ChargeLimit.JointLaw.zero
#print axioms ChargeLimit.JointLaw.variational
#print axioms ChargeLimit.FlatGauge.curvature
#print axioms ChargeLimit.FlatGauge.advance
#print axioms ChargeLimit.FlatGauge.transverse
#print axioms ChargeLimit.FlatGauge.axial_cost
#print axioms ChargeLimit.FlatGauge.partial_control
#print axioms ChargeLimit.FlatGauge.control
#print axioms ChargeLimit.FlatCost.Budget.change
#print axioms ChargeLimit.FlatCost.Cost.mul
#print axioms ChargeLimit.FlatCost.inverse_root
#print axioms ChargeLimit.FlatCost.difference
#print axioms ChargeLimit.FlatCost.physical
#print axioms ChargeLimit.FlatDet.spectrum
#print axioms ChargeLimit.FlatDet.displacement
#print axioms ChargeLimit.FlatDet.lower
#print axioms ChargeLimit.FlatDet.mass_inverse
#print axioms ChargeLimit.FlatDet.relative_square
#print axioms ChargeLimit.FlatDet.vacuum_upper
#print axioms ChargeLimit.FlatDet.vacuum_lower
#print axioms ChargeLimit.FlatDet.above
#print axioms ChargeLimit.FlatDet.below
#print axioms ChargeLimit.FlatPressure.partition_upper
#print axioms ChargeLimit.FlatPressure.partition_lower
#print axioms ChargeLimit.FlatPressure.rate
#print axioms ChargeLimit.FlatPressure.optimize
#print axioms ChargeLimit.FlatPressure.comparison
#print axioms ChargeLimit.FlatPressure.Comparison.bound
#print axioms ChargeLimit.FlatPressure.one_sided
#print axioms ChargeLimit.FlatPressure.fixed
#print axioms ChargeLimit.FlatPressure.moving
#print axioms ChargeLimit.Brillouin.diagonalize
#print axioms ChargeLimit.Brillouin.determinant
#print axioms ChargeLimit.Brillouin.product
#print axioms ChargeLimit.Brillouin.exact_log
#print axioms ChargeLimit.Brillouin.smooth
#print axioms ChargeLimit.Brillouin.lipschitz
#print axioms ChargeLimit.Brillouin.tile_eq
#print axioms ChargeLimit.Brillouin.choice
#print axioms ChargeLimit.Brillouin.sum
#print axioms ChargeLimit.Brillouin.mode_int
#print axioms ChargeLimit.Brillouin.expression
#print axioms ChargeLimit.Brillouin.sample_bound
#print axioms ChargeLimit.Brillouin.continuity_bound
#print axioms ChargeLimit.Brillouin.uniform
#print axioms ChargeLimit.Brillouin.finite_limit
#print axioms ChargeLimit.Brillouin.gap
#print axioms ChargeLimit.Brillouin.negative
#print axioms ChargeLimit.Brillouin.comparison
#print axioms ChargeLimit.Brillouin.massless
#print axioms ChargeLimit.Brillouin.continuous
#print axioms ChargeLimit.Brillouin.moving
#print axioms ChargeLimit.Brillouin.fixed
#print axioms ChargeLimit.Brillouin.lower_loss
#print axioms ChargeLimit.Brillouin.iterated
#print axioms ChargeLimit.NearRay.kernel
#print axioms ChargeLimit.NearRay.sharp
#print axioms ChargeLimit.NearRay.disk
#print axioms ChargeLimit.NearRay.backward
#print axioms ChargeLimit.NearRay.across
#print axioms ChargeLimit.NearRay.extrapolate
#print axioms ChargeLimit.NearRay.witness
#print axioms ChargeLimit.NearRay.good
#print axioms ChargeLimit.NearRay.exact_sq
#print axioms ChargeLimit.NearRay.transfer
#print axioms ChargeLimit.NearRay.point
#print axioms ChargeLimit.NearRay.grid
#print axioms ChargeLimit.NearRay.jacobian
#print axioms ChargeLimit.NearRay.volume_price
#print axioms ChargeLimit.NearRay.Test.integrate
#print axioms ChargeLimit.NearRay.Test.haar
#print axioms ChargeLimit.NearRay.log_toll
#print axioms ChargeLimit.OrbitPatch.gauge_dist
#print axioms ChargeLimit.OrbitPatch.law_mean
#print axioms ChargeLimit.OrbitPatch.unit
#print axioms ChargeLimit.OrbitPatch.change
#print axioms ChargeLimit.OrbitPatch.orbit
#print axioms ChargeLimit.OrbitPatch.normalized
#print axioms ChargeLimit.OrbitPatch.bound
#print axioms ChargeLimit.OrbitPatch.room
#print axioms ChargeLimit.OrbitPatch.guard_fixed
#print axioms ChargeLimit.OrbitPatch.Room.product
#print axioms ChargeLimit.OrbitPatch.marginal_integral
#print axioms ChargeLimit.OrbitPatch.Room.marginal
#print axioms ChargeLimit.OrbitPatch.compact
#print axioms ChargeLimit.OrbitPatch.retained_le
#print axioms ChargeLimit.OrbitPatch.source_ge
#print axioms ChargeLimit.OrbitPatch.window
#print axioms ChargeLimit.OrbitPatch.shift
#print axioms ChargeLimit.OrbitPatch.Inputs.test
#print axioms ChargeLimit.OrbitPatch.comparison
#print axioms ChargeLimit.OrbitPatch.feasible
#print axioms ChargeLimit.OrbitPatch.expense_le
#print axioms ChargeLimit.OrbitPatch.law_exists
#print axioms ChargeLimit.OrbitPatch.Law.lower
#print axioms ChargeLimit.OrbitPatch.limit

example : Paper.SuperYangMills ↔ CompactConstruction := construction_iff
example (B : TestFamily) : Paper.SuperYangMills ↔ B.CountedConstruction :=
  B.counted_construction_iff

example (B : TestFamily) : Paper.SuperYangMills ↔ B.MeanConstruction :=
  B.mean_construction_iff

namespace ChargeLimitAudit

def owner (e : Environment) (n : Name) : Name :=
  ((e.getModuleIdxFor? n).map fun i => e.header.modules[i.toNat]!.module).getD .anonymous

def localOwner (m : Name) : Bool := m.getRoot == `ChargeLimit || m.getRoot == `D4Bridge || m.getRoot == `SchwartzKernel ||
  m.getRoot == `FiniteTranslations

def statementUses (i : ConstantInfo) : Array Name :=
  match i with
  | .inductInfo d => d.type.getUsedConstants ++ d.ctors.toArray
  | .thmInfo d => d.type.getUsedConstants
  | _ => i.type.getUsedConstants ++ (i.value?.map Expr.getUsedConstants).getD #[]

/-- Follow the local and article definitions and the constructor types
of records. Check the mathematical input, without traversing the proof
of the equivalence. -/
def checkInput (e : Environment) (root : Name) (scalar : Bool := false) : CommandElabM Unit := do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let forbidden := [`Paper.Supersymmetry, `Paper.SuperYangMills,
    `ChargeLimit.Physical.Charge, `ChargeLimit.Physical.LimitPair,
    `ChargeLimit.Physical.Channel, `ChargeLimit.Physical.Strong,
    `ChargeLimit.Reads, `ChargeLimit.Represents] ++
    (if scalar then [`Paper.IsWightman, `Paper.Interacting, `ChargeLimit.Ordered.WightmanData,
      `ChargeLimit.Physical.SectorBase, `ChargeLimit.Physical.WardData] else [])
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    let m := (owner e name).getRoot
    unless localOwner m || m == `Paper || m == `YM || m == `GaugeFieldConstruction do
      continue
    if forbidden.any (·.isPrefixOf name) then
      throwError "forbidden input dependency {name} in {root}"
    seen := seen.insert name
    let some i := e.find? name | throwError "unknown dependency {name}"
    todo := todo ++ statementUses i
  unless seen.contains root do throwError "no dependency walk for {root}"
  IO.println s!"INPUT {root} {seen.toList.length} declarations"

run_cmd do
  let env ← getEnv
  IO.println s!"TRUST {env.header.trustLevel}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut visited : NameSet := {}
  let mut counts : NameMap Nat := {}
  let mut total := 0
  let mut thms := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless localOwner m || m.getRoot == `Paper || m.getRoot == `YM do continue
    unless data.constNames.size == data.constants.size do throwError "incomplete data {m}"
    for name in data.constNames, i in data.constants do
      unless i.name == name do throwError "mismatched name {m} {name}"
      if i.isUnsafe then throwError "unsafe declaration {name}"
      if i matches .axiomInfo _ then throwError "new axiom {name}"
      -- A generated theorem can appear in more than one module with the
      -- same name but a different proof. Inspect each occurrence too.
      let mut kind := "item"
      if let .thmInfo d := i then
        kind := "theorem"
        for ref in d.type.getUsedConstants ++ d.value.getUsedConstants do
          if visited.contains ref then continue
          visited := visited.insert ref
          for a in ← liftCoreM (collectAxioms ref) do
            unless allowed.contains a do throwError "{m} {name} references {ref} using {a}"
      if i.isPartial then
        unless kind == "item" && name == name.getPrefix.str "_unsafe_rec" &&
            data.constants.any (fun v => v.name == name.getPrefix && !v.isPartial && !v.isUnsafe) do
          throwError "unexpected partial declaration {m} {name}"
        kind := "skipped"
      IO.println s!"BUNDLE {kind} {m} {name}"
      let ax ← liftCoreM (collectAxioms name)
      for a in ax do
        unless allowed.contains a do throwError "{name} uses {a}"
      counts := counts.insert m ((counts.find? m).getD 0 + 1)
      total := total + 1
      if i matches .thmInfo _ then thms := thms + 1
  unless total > 0 do throwError "empty package"
  for (m,c) in counts.toList do IO.println s!"MODULE {m} {c}"
  IO.println s!"AUDIT {counts.toList.length} modules {total} declarations {thms} theorem declarations"

-- Keep the elaboration depth bounded independently of the number of inputs.

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Physical.WardData
  checkInput env `ChargeLimit.Physical.CompactConstruction
  checkInput env `ChargeLimit.Physical.TestFamily.CountedConstruction
  checkInput env `ChargeLimit.Physical.TestFamily.BatchConstruction
  checkInput env `ChargeLimit.Physical.TestFamily.MeanConstruction
  checkInput env `ChargeLimit.Physical.PriorConstruction
  checkInput env `ChargeLimit.Ordered.ScalarConstruction
  checkInput env `ChargeLimit.Ordered.RunningConstruction
  checkInput env `ChargeLimit.Ordered.PairEstimates
  checkInput env `ChargeLimit.GNS.RankAtMost
  checkInput env `ChargeLimit.Ordered.BasicData
  checkInput env `ChargeLimit.GNS.SpectralMoments true
  checkInput env `ChargeLimit.GNS.MomentAxioms true
  checkInput env `ChargeLimit.Ordered.MomentConstruction true
  checkInput env `ChargeLimit.Ordered.AggregateLimit true
  checkInput env `ChargeLimit.Ordered.EuclideanEstimates true
  checkInput env `ChargeLimit.Ordered.SeparatedSD true
  checkInput env `ChargeLimit.Ordered.SeparatedConstruction true
  checkInput env `ChargeLimit.Free.Comparison true
  checkInput env `ChargeLimit.Free.LatticeComparison true
  checkInput env `ChargeLimit.Free.LatticeShort true
  checkInput env `ChargeLimit.Ordered.Regulators.CountedLimit true
  checkInput env `ChargeLimit.Ordered.CountedSigned true
  checkInput env `ChargeLimit.Ordered.SampledConstruction true
  checkInput env `ChargeLimit.Free.ClusterTests true
  checkInput env `ChargeLimit.Finite.IndexWindow true
  checkInput env `ChargeLimit.Finite.Protected true
  checkInput env `ChargeLimit.GNS.AxialFrame true
  checkInput env `ChargeLimit.GNS.AxialRank true
  checkInput env `ChargeLimit.Ordered.AxialLimit true
  checkInput env `ChargeLimit.Ordered.PairWindow true
  checkInput env `ChargeLimit.Free.PairComparison true
  checkInput env `ChargeLimit.Ordered.LongPair true
  checkInput env `ChargeLimit.Ordered.TwoScaleConstruction true
  checkInput env `ChargeLimit.GNS.AxialSpan true
  checkInput env `ChargeLimit.Ordered.OnePairConstruction true
  checkInput env `ChargeLimit.GNS.VacuumBounds true
  checkInput env `ChargeLimit.GNS.ShearTest true
  checkInput env `ChargeLimit.GNS.CompactLaw true
  checkInput env `ChargeLimit.GNS.WordBounds true
  checkInput env `ChargeLimit.GNS.BoundedLaw true
  checkInput env `ChargeLimit.GNS.LawTests true
  checkInput env `ChargeLimit.Ordered.WordIntegrable true
  checkInput env `ChargeLimit.Ordered.BoundedLimit true
  checkInput env `ChargeLimit.Ordered.BoundedConstruction true
  checkInput env `ChargeLimit.Free.BoundedTests true
  checkInput env `ChargeLimit.Physical.Unseparated
  checkInput env `ChargeLimit.Physical.SmoothDomain
  checkInput env `ChargeLimit.Vacua.RegularShear
  checkInput env `ChargeLimit.GNS.Ward.Tests true
  checkInput env `ChargeLimit.GNS.Ward.Counted true
  checkInput env `ChargeLimit.Ordered.WardLimit true
  checkInput env `ChargeLimit.Physical.LocalEquations
  checkInput env `ChargeLimit.Physical.Moment.Aggregate
  checkInput env `ChargeLimit.Reconstruction.Envelope true
  checkInput env `ChargeLimit.Reconstruction.Asymptotic true
  checkInput env `ChargeLimit.Reconstruction.CountedBounds true
  checkInput env `ChargeLimit.Reconstruction.Sampled true
  checkInput env `ChargeLimit.Reconstruction.decoded true
  checkInput env `ChargeLimit.Reconstruction.Charges true
  checkInput env `ChargeLimit.Coordinates.Independent true
  checkInput env `ChargeLimit.Coordinates.IndependentConstruction true
  checkInput env `ChargeLimit.Coordinates.Grid.FixedPeriods true
  checkInput env `ChargeLimit.Coordinates.Grid.Bounded true
  checkInput env `ChargeLimit.Coordinates.Grid.Comparisons true
  checkInput env `ChargeLimit.Coordinates.Grid.Absolute true
  checkInput env `ChargeLimit.Reflection.ReflectionPositive true
  checkInput env `ChargeLimit.GNS.MomentumCuts true
  checkInput env `ChargeLimit.Reflection.AsymptoticReflection true
  checkInput env `ChargeLimit.Reconstruction.RowChecks true
  checkInput env `ChargeLimit.Reconstruction.SchemeChecks true
  checkInput env `ChargeLimit.Rotation.Angular true
  checkInput env `ChargeLimit.Rotation.Isotropic true
  checkInput env `ChargeLimit.Rotation.ChartTests true
  checkInput env `ChargeLimit.Rotation.SymmetricCharts true
  checkInput env `ChargeLimit.Reconstruction.EuclideanChecks true
  checkInput env `ChargeLimit.Reflection.CountedReflection true
  checkInput env `ChargeLimit.GNS.CountedVacuum true
  checkInput env `ChargeLimit.Reconstruction.SmallChecks true
  checkInput env `ChargeLimit.Reconstruction.FiniteRows true
  checkInput env `ChargeLimit.Reconstruction.RawWard true
  checkInput env `ChargeLimit.Reconstruction.RawCharts true
  checkInput env `ChargeLimit.Reconstruction.RawTests true
  checkInput env `ChargeLimit.Ordered.Panel.FiniteBounds true
  checkInput env `ChargeLimit.Feasibility.holds true
  checkInput env `ChargeLimit.Feasibility.Complete true
  checkInput env `ChargeLimit.Feasibility.Feasible true
  checkInput env `ChargeLimit.Heat.Bound true
  checkInput env `ChargeLimit.Heat.Table true
  checkInput env `ChargeLimit.Heat.Flow true
  checkInput env `ChargeLimit.Heat.LocalBound true
  checkInput env `ChargeLimit.Heat.Smeared true
  checkInput env `ChargeLimit.Heat.Ends true
  checkInput env `ChargeLimit.Heat.Ends.Fixed true
  checkInput env `ChargeLimit.Heat.Reads true
  checkInput env `ChargeLimit.Heat.Reflected true
  checkInput env `ChargeLimit.Heat.UnitEnd true
  checkInput env `ChargeLimit.Heat.ProductsBounded true
  checkInput env `ChargeLimit.Heat.ProductsCauchy true
  checkInput env `ChargeLimit.Heat.WardLimits true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Heat.PieceBound true
  checkInput env `ChargeLimit.Heat.PieceCauchy true
  checkInput env `ChargeLimit.Heat.AllProducts true
  checkInput env `ChargeLimit.Heat.ChosenProducts true
  checkInput env `ChargeLimit.Heat.Charts true
  checkInput env `ChargeLimit.Heat.CarrierChecks true
  checkInput env `ChargeLimit.Heat.Forward true
  checkInput env `ChargeLimit.Heat.Realizes true
  checkInput env `ChargeLimit.Heat.Words true
  checkInput env `ChargeLimit.Heat.ScalarBound true
  checkInput env `ChargeLimit.Heat.Sharp true
  checkInput env `ChargeLimit.Heat.Reversal true
  checkInput env `ChargeLimit.Heat.Model true
  checkInput env `ChargeLimit.Heat.Nondegenerate true
  checkInput env `ChargeLimit.Heat.Difference true
  checkInput env `ChargeLimit.Heat.Equations true
  checkInput env `ChargeLimit.Heat.Matches true
  checkInput env `ChargeLimit.Heat.Represents true
  checkInput env `ChargeLimit.Heat.Recovers true
  checkInput env `ChargeLimit.Heat.Gram true
  checkInput env `ChargeLimit.Heat.SlowGrowth true
  checkInput env `ChargeLimit.Heat.StepTest true
  checkInput env `ChargeLimit.Heat.ShiftLaw true
  checkInput env `ChargeLimit.Heat.EuclideanWords true
  checkInput env `ChargeLimit.Heat.VacuumPair true
  checkInput env `ChargeLimit.Heat.WordInput true
  checkInput env `ChargeLimit.Heat.GramChecks true
  checkInput env `ChargeLimit.Heat.Generation true
  checkInput env `ChargeLimit.Heat.Compatible true
  checkInput env `ChargeLimit.Heat.Generation.Agrees true
  checkInput env `ChargeLimit.Heat.WordMap true
  checkInput env `ChargeLimit.Heat.DiagonalTest true
  checkInput env `ChargeLimit.Heat.Tangent true
  checkInput env `ChargeLimit.Heat.FirstOrder true
  checkInput env `ChargeLimit.Heat.Axes true
  checkInput env `ChargeLimit.Heat.PauliTest true
  checkInput env `ChargeLimit.Heat.Flux.Squares true
  checkInput env `ChargeLimit.Heat.Flux.Reading true
  checkInput env `ChargeLimit.Heat.Flux.Test true
  checkInput env `ChargeLimit.Heat.Flux.Action.Single true
  checkInput env `ChargeLimit.Heat.Flux.Action.Built true
  checkInput env `ChargeLimit.Heat.Flux.Coordinates true
  checkInput env `ChargeLimit.Heat.Flux.Patches true
  checkInput env `ChargeLimit.Selection.LogRate true
  checkInput env `ChargeLimit.Selection.Box true
  checkInput env `ChargeLimit.Selection.Matching true
  checkInput env `ChargeLimit.Selection.Deficit true
  checkInput env `ChargeLimit.Selection.Sign true
  checkInput env `ChargeLimit.Selection.Disk.Cap true
  checkInput env `ChargeLimit.Selection.Disk.Window true
  checkInput env `ChargeLimit.Selection.Scalar true
  checkInput env `ChargeLimit.Selection.Trial true
  checkInput env `ChargeLimit.VacuumSign.Jet true
  checkInput env `ChargeLimit.VacuumSign.Hankel true
  checkInput env `ChargeLimit.VacuumSign.Tail true
  checkInput env `ChargeLimit.VacuumSign.Balance true
  checkInput env `ChargeLimit.VacuumSign.Window true
  checkInput env `ChargeLimit.VacuumSign.Local true
  checkInput env `ChargeLimit.VacuumSign.Growth true
  checkInput env `ChargeLimit.VacuumSign.Outer true
  checkInput env `ChargeLimit.VacuumSign.Reading true
  checkInput env `ChargeLimit.VacuumSign.Shells true
  checkInput env `ChargeLimit.VacuumSign.Tested true
  checkInput env `ChargeLimit.VacuumSign.Shape true
  checkInput env `ChargeLimit.VacuumSign.Inversion true
  checkInput env `ChargeLimit.VacuumSign.TimeTest true
  checkInput env `ChargeLimit.VacuumSign.Smeared true
  checkInput env `ChargeLimit.VacuumSign.Reflection true
  checkInput env `ChargeLimit.VacuumSign.Regular true
  checkInput env `ChargeLimit.VacuumSign.Separated true
  checkInput env `ChargeLimit.VacuumSign.Calibration true
  checkInput env `ChargeLimit.VacuumSign.Measurements true
  checkInput env `ChargeLimit.VacuumSign.Measured true
  checkInput env `ChargeLimit.VacuumSign.Sources true
  checkInput env `ChargeLimit.VacuumSign.Upper true
  checkInput env `ChargeLimit.VacuumSign.Resolved true
  checkInput env `ChargeLimit.Flat.CurrentBound true
  checkInput env `ChargeLimit.Flat.WordBound true
  checkInput env `ChargeLimit.Flat.WordKernel true
  checkInput env `ChargeLimit.Flat.MatrixTest true
  checkInput env `ChargeLimit.Flat.SideBound true
  checkInput env `ChargeLimit.Flat.Polarized true
  checkInput env `ChargeLimit.Flat.Annular true
  checkInput env `ChargeLimit.Flat.Remote true
  checkInput env `ChargeLimit.Flat.Band true
  checkInput env `ChargeLimit.Flat.Average true
  checkInput env `ChargeLimit.Flat.TwoSided true
  checkInput env `ChargeLimit.Flat.Oriented true
  checkInput env `ChargeLimit.Flat.WeakSlab true
  checkInput env `ChargeLimit.Flat.CurrentSides true
  checkInput env `ChargeLimit.Flat.Thin true
  checkInput env `ChargeLimit.Flat.TestedWord true
  checkInput env `ChargeLimit.Flat.Components true
  checkInput env `ChargeLimit.Heat.Jets.Motion true
  checkInput env `ChargeLimit.Heat.Jets.Stable true
  checkInput env `ChargeLimit.Heat.Jets.Positive true
  checkInput env `ChargeLimit.Heat.Jets.Dominates true
  checkInput env `ChargeLimit.Heat.Jets.Bound true
  checkInput env `ChargeLimit.Heat.Gaps.Derivatives true
  checkInput env `ChargeLimit.Heat.Gaps.Plane true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Heat.Gaps.Calculus true
  checkInput env `ChargeLimit.Heat.Gaps.Preserves true
  checkInput env `ChargeLimit.Heat.Gaps.Legs.Grading true
  checkInput env `ChargeLimit.Heat.Gaps.Join true
  checkInput env `ChargeLimit.Heat.Gaps.Cut true
  checkInput env `ChargeLimit.Heat.Gaps.System true
  checkInput env `ChargeLimit.Heat.Gaps.Insert true
  checkInput env `ChargeLimit.Heat.Gaps.Commute true
  checkInput env `ChargeLimit.Heat.Gaps.Separate true
  checkInput env `ChargeLimit.Heat.Gaps.Permutes true
  checkInput env `ChargeLimit.Heat.Gaps.Turns true
  checkInput env `ChargeLimit.Heat.Gaps.Slabs true
  checkInput env `ChargeLimit.Heat.Gaps.Data true
  checkInput env `ChargeLimit.Heat.Paired true
  checkInput env `ChargeLimit.Heat.Regularized true
  checkInput env `ChargeLimit.Heat.Gaps.Expression true
  checkInput env `ChargeLimit.Heat.Gaps.NoChiralFlux true
  checkInput env `ChargeLimit.Heat.Gaps.ThreeRays true
  checkInput env `ChargeLimit.Heat.Gaps.SpinTurn true
  checkInput env `ChargeLimit.Heat.Gaps.Ray true
  checkInput env `ChargeLimit.Heat.Gaps.FiniteCost true
  checkInput env `ChargeLimit.Heat.Bridge.Compare true
  checkInput env `ChargeLimit.Heat.Bridge.SingleFlux true
  checkInput env `ChargeLimit.Heat.Bridge.First true
  checkInput env `ChargeLimit.Heat.Bridge.Checks true
  checkInput env `ChargeLimit.Heat.Bridge.Total true
  checkInput env `ChargeLimit.Heat.Bridge.ListTest true
  checkInput env `ChargeLimit.Heat.Bridge.SpinList true
  checkInput env `ChargeLimit.Heat.Bridge.Counted true
  checkInput env `ChargeLimit.Heat.Period.CompactTest true
  checkInput env `ChargeLimit.Heat.Period.GramTest true
  checkInput env `ChargeLimit.Heat.Period.Symmetry true
  checkInput env `ChargeLimit.Heat.Period.ShiftTest true
  checkInput env `ChargeLimit.Heat.Period.SlopeTest true
  checkInput env `ChargeLimit.Heat.Period.CalculusTest true
  checkInput env `ChargeLimit.Heat.Period.JoinTest true
  checkInput env `ChargeLimit.Heat.Period.CutTest true
  checkInput env `ChargeLimit.Heat.Period.Mixed true
  checkInput env `ChargeLimit.Heat.Period.BandTest true
  checkInput env `ChargeLimit.Heat.Period.SampleTest true
  checkInput env `ChargeLimit.Heat.Period.Bounds true
  checkInput env `ChargeLimit.Heat.Period.Tests true
  checkInput env `ChargeLimit.Heat.Period.MeasuredTests true
  checkInput env `ChargeLimit.Heat.Period.Supply true
  checkInput env `ChargeLimit.Heat.Mesh.Tight true
  checkInput env `ChargeLimit.Heat.Mesh.Probes true
  checkInput env `ChargeLimit.Heat.Mesh.Compared true
  checkInput env `ChargeLimit.Heat.Mesh.Wick true
  checkInput env `ChargeLimit.Heat.Mesh.Short true
  checkInput env `ChargeLimit.Heat.Mesh.Signed true
  checkInput env `ChargeLimit.Heat.Assembly.Spin true
  checkInput env `ChargeLimit.Heat.Assembly.Matrices true
  checkInput env `ChargeLimit.Heat.Assembly.Checks true
  checkInput env `ChargeLimit.Heat.Assembly.Fit true
  checkInput env `ChargeLimit.Heat.Assembly.Inputs true
  checkInput env `ChargeLimit.Heat.Assembly.TrialChecks true
  checkInput env `ChargeLimit.Contact.Rule true
  checkInput env `ChargeLimit.Contact.Protected true
  checkInput env `ChargeLimit.Cubes.Scaling true
  checkInput env `ChargeLimit.Contact.Channel true
  checkInput env `ChargeLimit.Cubes.Controls true
  checkInput env `ChargeLimit.Cubes.Tail true
  checkInput env `ChargeLimit.Contact.Exact true
  checkInput env `ChargeLimit.Contact.Moderate true
  checkInput env `ChargeLimit.Haar.Chart true
  checkInput env `ChargeLimit.Haar.Exposed true
  checkInput env `ChargeLimit.Plaquette.Same true
  checkInput env `ChargeLimit.Plaquette.Chiral true
  checkInput env `ChargeLimit.Plaquette.Sector true
  checkInput env `ChargeLimit.Plaquette.polynomial true
  checkInput env `ChargeLimit.Plaquette.Achieves true
  checkInput env `ChargeLimit.Minor.Tested true
  checkInput env `ChargeLimit.Minor.Cover true
  checkInput env `ChargeLimit.MassBound.weight true
  checkInput env `ChargeLimit.MassBound.offer true
  checkInput env `ChargeLimit.MassBound.estimate true
  checkInput env `ChargeLimit.MassBound.HasWindow true
  checkInput env `ChargeLimit.MassBound.Controlled true
  checkInput env `ChargeLimit.Ultraviolet.Detected true
  checkInput env `ChargeLimit.Ultraviolet.Large true
  checkInput env `ChargeLimit.Sector.Homogeneous true
  checkInput env `ChargeLimit.Sector.source true
  checkInput env `ChargeLimit.Sector.measured true
  checkInput env `ChargeLimit.Sector.Samples true
  checkInput env `ChargeLimit.Sector.observed true
  checkInput env `ChargeLimit.Sector.ShortSamples true
  checkInput env `ChargeLimit.Sector.Implements true
  checkInput env `ChargeLimit.Sector.Stable true
  checkInput env `ChargeLimit.Sector.Respects true
  checkInput env `ChargeLimit.LatticeWard.Admissible true
  checkInput env `ChargeLimit.LatticeWard.remainder true
  checkInput env `ChargeLimit.LatticeWard.contact true
  checkInput env `ChargeLimit.LatticeWard.failure true
  checkInput env `ChargeLimit.LatticeWard.Approaches true
  checkInput env `ChargeLimit.LatticeWard.divergenceTest true
  checkInput env `ChargeLimit.LatticeWard.ConvergesAt true
  checkInput env `ChargeLimit.LatticeWard.BoundedAt true
  checkInput env `ChargeLimit.LatticeWard.Conserves true
  checkInput env `ChargeLimit.LatticeWard.square true
  checkInput env `ChargeLimit.LatticeWard.wickRows true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.LatticeWard.Vanishes true
  checkInput env `ChargeLimit.LatticeWard.TwoPoint true
  checkInput env `ChargeLimit.LatticeWard.mixed true
  checkInput env `ChargeLimit.LatticeWard.score true
  checkInput env `ChargeLimit.LatticeWard.readAt true
  checkInput env `ChargeLimit.LatticeWard.Silent true
  checkInput env `ChargeLimit.LatticeWard.Small true
  checkInput env `ChargeLimit.LatticeWard.signal true
  checkInput env `ChargeLimit.LatticeWard.Recurrent true
  checkInput env `ChargeLimit.LatticeWard.OnVacuum true
  checkInput env `ChargeLimit.LatticeWard.OnWords true
  checkInput env `ChargeLimit.LatticeWard.EmptyTests true
  checkInput env `ChargeLimit.LatticeWard.BilinearTest true
  checkInput env `ChargeLimit.LatticeWard.Quiet true
  checkInput env `ChargeLimit.Heat.Assembly.Microscopic true
  checkInput env `ChargeLimit.Heat.Assembly.MicroFit true
  checkInput env `ChargeLimit.Heat.Assembly.MicroTrials true
  checkInput env `ChargeLimit.LatticeWard.atSlot true
  checkInput env `ChargeLimit.LatticeWard.Restored true
  checkInput env `ChargeLimit.LatticeWard.signedRow true
  checkInput env `ChargeLimit.LatticeWard.failureAt true
  checkInput env `ChargeLimit.LatticeWard.sequenceAt true
  checkInput env `ChargeLimit.LatticeWard.divergenceAt true
  checkInput env `ChargeLimit.LatticeWard.Compared true
  checkInput env `ChargeLimit.LatticeWard.AuxSmall true
  checkInput env `ChargeLimit.LatticeWard.ComparePairs true
  checkInput env `ChargeLimit.Clover.Aligned true
  checkInput env `ChargeLimit.Clover.Check true
  checkInput env `ChargeLimit.Clover.Columns true
  checkInput env `ChargeLimit.Heat.Assembly.CloverCurve true
  checkInput env `ChargeLimit.Heat.Assembly.CloverFit true
  checkInput env `ChargeLimit.Heat.Assembly.CloverTrials true
  checkInput env `ChargeLimit.Cube.Calibration true
  checkInput env `ChargeLimit.Born.Witness true
  checkInput env `ChargeLimit.Born.Within true
  checkInput env `ChargeLimit.Born.Matched true
  checkInput env `ChargeLimit.Born.UV true
  checkInput env `ChargeLimit.Born.Columns true
  checkInput env `ChargeLimit.Born.fitted true
  checkInput env `ChargeLimit.Born.tune true
  checkInput env `ChargeLimit.Born.weight2 true
  checkInput env `ChargeLimit.Born.energy2 true
  checkInput env `ChargeLimit.Born.current3 true
  checkInput env `ChargeLimit.Born.magnitude true
  checkInput env `ChargeLimit.Born.leading true
  checkInput env `ChargeLimit.Born.FixedTest true
  checkInput env `ChargeLimit.Intrinsic.Slot.read true
  checkInput env `ChargeLimit.Intrinsic.SilentPairs true
  checkInput env `ChargeLimit.Intrinsic.Active true
  checkInput env `ChargeLimit.Intrinsic.slope true
  checkInput env `ChargeLimit.Intrinsic.sample true
  checkInput env `ChargeLimit.Intrinsic.Six.good true
  checkInput env `ChargeLimit.Intrinsic.Six.det true
  checkInput env `ChargeLimit.Intrinsic.Six.w true
  checkInput env `ChargeLimit.Intrinsic.Six.z true
  checkInput env `ChargeLimit.Intrinsic.Six.y true
  checkInput env `ChargeLimit.Intrinsic.selected true
  checkInput env `ChargeLimit.Intrinsic.canonical true
  checkInput env `ChargeLimit.Intrinsic.FixedLimit true
  checkInput env `ChargeLimit.Intrinsic.WordTests true
  checkInput env `ChargeLimit.Intrinsic.WordConstruction true
  checkInput env `ChargeLimit.Intrinsic.Normalized
  checkInput env `ChargeLimit.Intrinsic.Construction
  checkInput env `ChargeLimit.Intrinsic.combine true
  checkInput env `ChargeLimit.Intrinsic.weights true
  checkInput env `ChargeLimit.Intrinsic.finiteSix true
  checkInput env `ChargeLimit.Intrinsic.pool true
  checkInput env `ChargeLimit.Intrinsic.estimator true
  checkInput env `ChargeLimit.Intrinsic.Numerical true
  checkInput env `ChargeLimit.Intrinsic.SamePatch true
  checkInput env `ChargeLimit.FreeGram.Near true
  checkInput env `ChargeLimit.FreeGram.smear true
  checkInput env `ChargeLimit.FreeGram.bare true
  checkInput env `ChargeLimit.FreeGram.observed true
  checkInput env `ChargeLimit.FreeGram.table true
  checkInput env `ChargeLimit.FreeGram.unnormalized true
  checkInput env `ChargeLimit.FreeGram.Flow.measured true
  checkInput env `ChargeLimit.FreeGram.Flow true
  checkInput env `ChargeLimit.FreeGram.Control true
  checkInput env `ChargeLimit.FreeGram.Columns true
  checkInput env `ChargeLimit.FreeGram.Split true
  checkInput env `ChargeLimit.FreeGram.Sources true
  checkInput env `ChargeLimit.FreeGram.Separated true
  checkInput env `ChargeLimit.FreeGram.Entries true
  checkInput env `ChargeLimit.FreeGram.Matched true
  checkInput env `ChargeLimit.FreeGram.Growth true
  checkInput env `ChargeLimit.FreeGram.Decay true
  checkInput env `ChargeLimit.Channel.Lowest true
  checkInput env `ChargeLimit.Channel.Weak true
  checkInput env `ChargeLimit.Channel.Equivalent true
  checkInput env `ChargeLimit.Channel.Cubic true
  checkInput env `ChargeLimit.Channel.Color.Admissible true
  checkInput env `ChargeLimit.Channel.Color.Invariant₁ true
  checkInput env `ChargeLimit.Channel.Color.Invariant₂ true
  checkInput env `ChargeLimit.Channel.Color.Invariant₃ true
  checkInput env `ChargeLimit.Channel.Agrees true
  checkInput env `ChargeLimit.Channel.HasReadings true
  checkInput env `ChargeLimit.Channel.Compatible true
  checkInput env `ChargeLimit.Transport.Near true
  checkInput env `ChargeLimit.Transport.Frame true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Transport.Step true
  checkInput env `ChargeLimit.Transport.Estimates true
  checkInput env `ChargeLimit.Transport.Priced true
  checkInput env `ChargeLimit.Transport.Raw true
  checkInput env `ChargeLimit.Transport.Run.Valid true
  checkInput env `ChargeLimit.Transport.Schedule true
  checkInput env `ChargeLimit.Transport.Current true
  checkInput env `ChargeLimit.Transport.Budget.Covers true
  checkInput env `ChargeLimit.Transport.Expanded true
  checkInput env `ChargeLimit.Transport.Children true
  checkInput env `ChargeLimit.Mixing.Passes true
  checkInput env `ChargeLimit.Mixing.Minors true
  checkInput env `ChargeLimit.Mixing.PairTest true
  checkInput env `ChargeLimit.Mixing.RelativeSmall true
  checkInput env `ChargeLimit.Mixing.Checks true
  checkInput env `ChargeLimit.Mixing.Together true
  checkInput env `ChargeLimit.Mixing.Valid true
  checkInput env `ChargeLimit.Mixing.Pairs true
  checkInput env `ChargeLimit.Mixing.Determinants true
  checkInput env `ChargeLimit.Screen.Surface true
  checkInput env `ChargeLimit.Screen.TwoStage true
  checkInput env `ChargeLimit.Screen.panel true
  checkInput env `ChargeLimit.Screen.reading true
  checkInput env `ChargeLimit.Screen.value true
  checkInput env `ChargeLimit.Screen.Pass true
  checkInput env `ChargeLimit.Screen.cost true
  checkInput env `ChargeLimit.Screen.Point true
  checkInput env `ChargeLimit.Screen.Construction
  checkInput env `ChargeLimit.OneField.Samples true
  checkInput env `ChargeLimit.OneField.Prior true
  checkInput env `ChargeLimit.OneField.Checks true
  checkInput env `ChargeLimit.OneField.Construction true
  checkInput env `ChargeLimit.OneField.Inequalities true
  checkInput env `ChargeLimit.OneField.Balance true
  checkInput env `ChargeLimit.OneField.Algebra true
  checkInput env `ChargeLimit.OneField.Flat true
  checkInput env `ChargeLimit.OneField.ScalarConstruction true
  checkInput env `ChargeLimit.OneField.read true
  checkInput env `ChargeLimit.OneField.Satisfiable true
  checkInput env `ChargeLimit.OneField.Approx true
  checkInput env `ChargeLimit.OneField.Batch true
  checkInput env `ChargeLimit.OneField.Batches true
  checkInput env `ChargeLimit.OneField.BatchConstruction true
  checkInput env `ChargeLimit.OneField.Search true
  checkInput env `ChargeLimit.OneField.Screened true
  checkInput env `ChargeLimit.Stability.Port.probe true
  checkInput env `ChargeLimit.Stability.Port.Signal true
  checkInput env `ChargeLimit.Stability.Port.Solves true
  checkInput env `ChargeLimit.Stability.Port.Bound true
  checkInput env `ChargeLimit.Stability.Port.Trials true
  checkInput env `ChargeLimit.Stability.Four true
  checkInput env `ChargeLimit.Stability.Sector true
  checkInput env `ChargeLimit.Stability.Construction true
  checkInput env `ChargeLimit.Stability.Pass true
  checkInput env `ChargeLimit.Stability.Port.Accuracy true
  checkInput env `ChargeLimit.Stability.Port.condition true
  checkInput env `ChargeLimit.Stability.Port.budget true
  checkInput env `ChargeLimit.Stability.Port.Guard true
  checkInput env `ChargeLimit.Stability.Measured true
  checkInput env `ChargeLimit.Equation.linkRow true
  checkInput env `ChargeLimit.Equation.spinRow true
  checkInput env `ChargeLimit.Equation.Test true
  checkInput env `ChargeLimit.Equation.Small true
  checkInput env `ChargeLimit.Push.W true
  checkInput env `ChargeLimit.Push.D true
  checkInput env `ChargeLimit.Push.P true
  checkInput env `ChargeLimit.Push.breaking true
  checkInput env `ChargeLimit.Push.Estimate true
  checkInput env `ChargeLimit.Force.Collar true
  checkInput env `ChargeLimit.Force.Window true
  checkInput env `ChargeLimit.Force.envelope true
  checkInput env `ChargeLimit.Force.force true
  checkInput env `ChargeLimit.Force.mild true
  checkInput env `ChargeLimit.Force.hard true
  checkInput env `ChargeLimit.Force.threshold true
  checkInput env `ChargeLimit.Force.upper true
  checkInput env `ChargeLimit.Force.budget true
  checkInput env `ChargeLimit.Force.shift true
  checkInput env `ChargeLimit.Force.second true
  checkInput env `ChargeLimit.Center.convertRaw true
  checkInput env `ChargeLimit.Center.ext true
  checkInput env `ChargeLimit.Center.delta true
  checkInput env `ChargeLimit.Center.cubic true
  checkInput env `ChargeLimit.Center.external true
  checkInput env `ChargeLimit.Center.link true
  checkInput env `ChargeLimit.Center.linkCross true
  checkInput env `ChargeLimit.Center.spin true
  checkInput env `ChargeLimit.Center.spinCross true
  checkInput env `ChargeLimit.Center.part true
  checkInput env `ChargeLimit.Center.read true
  checkInput env `ChargeLimit.Center.Admitted true
  checkInput env `ChargeLimit.Center.Balance true
  checkInput env `ChargeLimit.Tail.rate true
  checkInput env `ChargeLimit.Tail.near true
  checkInput env `ChargeLimit.Tail.cost true
  checkInput env `ChargeLimit.Tail.leg true
  checkInput env `ChargeLimit.Tail.ray true
  checkInput env `ChargeLimit.Tail.total true
  checkInput env `ChargeLimit.Tail.ordinaryCost true
  checkInput env `ChargeLimit.Tail.derivativeCost true
  checkInput env `ChargeLimit.Tail.depth true
  checkInput env `ChargeLimit.Cross.Jet true
  checkInput env `ChargeLimit.Cross.reduction true
  checkInput env `ChargeLimit.Cross.Far true
  checkInput env `ChargeLimit.Cross.Small true
  checkInput env `ChargeLimit.Cross.linkCost true
  checkInput env `ChargeLimit.Cross.spinCost true
  checkInput env `ChargeLimit.Cross.loss true
  checkInput env `ChargeLimit.ScalarMass.Positive true
  checkInput env `ChargeLimit.ScalarMass.Balanced true
  checkInput env `ChargeLimit.ScalarMass.source true
  checkInput env `ChargeLimit.ScalarMass.moment true
  checkInput env `ChargeLimit.ScalarMass.Priced true
  checkInput env `ChargeLimit.ScalarMass.mean true
  checkInput env `ChargeLimit.ScalarMass.cost true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Separated.Permitted true
  checkInput env `ChargeLimit.Separated.response true
  checkInput env `ChargeLimit.Separated.SpaceGap true
  checkInput env `ChargeLimit.Separated.Slow true
  checkInput env `ChargeLimit.Separated.Moments true
  checkInput env `ChargeLimit.Separated.Letters true
  checkInput env `ChargeLimit.Separated.Allowed true
  checkInput env `ChargeLimit.Separated.price true
  checkInput env `ChargeLimit.Separated.series true
  checkInput env `ChargeLimit.Separated.Local true
  checkInput env `ChargeLimit.Separated.breaking true
  checkInput env `ChargeLimit.Separated.centered true
  checkInput env `ChargeLimit.Separated.Scales true
  checkInput env `ChargeLimit.Separated.Probes true
  checkInput env `ChargeLimit.Separated.Permit true
  checkInput env `ChargeLimit.Separated.Test true
  checkInput env `ChargeLimit.Susceptibility.wickPower true
  checkInput env `ChargeLimit.Susceptibility.state true
  checkInput env `ChargeLimit.Susceptibility.Window true
  checkInput env `ChargeLimit.Susceptibility.Bound true
  checkInput env `ChargeLimit.Susceptibility.Volume true
  checkInput env `ChargeLimit.Susceptibility.EvenBounds true
  checkInput env `ChargeLimit.Susceptibility.susceptibility true
  checkInput env `ChargeLimit.Susceptibility.Test true
  checkInput env `ChargeLimit.Neutral.half true
  checkInput env `ChargeLimit.Neutral.literal true
  checkInput env `ChargeLimit.Neutral.kept true
  checkInput env `ChargeLimit.Neutral.weight true
  checkInput env `ChargeLimit.Neutral.coefficient true
  checkInput env `ChargeLimit.Neutral.reading true
  checkInput env `ChargeLimit.Neutral.cost true
  checkInput env `ChargeLimit.Neutral.Opposite true
  checkInput env `ChargeLimit.Neutral.Retained true
  checkInput env `ChargeLimit.Neutral.expense true
  checkInput env `ChargeLimit.Neutral.share true
  checkInput env `ChargeLimit.Neutral.Joint true
  checkInput env `ChargeLimit.Neutral.Relative true
  checkInput env `ChargeLimit.Curvature.rate true
  checkInput env `ChargeLimit.Curvature.modes true
  checkInput env `ChargeLimit.Curvature.profile true
  checkInput env `ChargeLimit.Curvature.response true
  checkInput env `ChargeLimit.Curvature.full true
  checkInput env `ChargeLimit.Curvature.cost true
  checkInput env `ChargeLimit.Whitney.down true
  checkInput env `ChargeLimit.Whitney.up true
  checkInput env `ChargeLimit.Whitney.curl true
  checkInput env `ChargeLimit.Whitney.spread true
  checkInput env `ChargeLimit.Whitney.action true
  checkInput env `ChargeLimit.Whitney.vertical true
  checkInput env `ChargeLimit.Whitney.minimizing true
  checkInput env `ChargeLimit.Whitney.schur true
  checkInput env `ChargeLimit.Whitney.defect true
  checkInput env `ChargeLimit.Whitney.slope true
  checkInput env `ChargeLimit.Whitney.lap true
  checkInput env `ChargeLimit.Whitney.lapEdges true
  checkInput env `ChargeLimit.Whitney.kernel true
  checkInput env `ChargeLimit.Whitney.induced true
  checkInput env `ChargeLimit.Whitney.remainder true
  checkInput env `ChargeLimit.Adapter.physical true
  checkInput env `ChargeLimit.Adapter.schedule true
  checkInput env `ChargeLimit.Adapter.correction true
  checkInput env `ChargeLimit.Adapter.ward true
  checkInput env `ChargeLimit.Adapter.literal true
  checkInput env `ChargeLimit.Tree.Tangent true
  checkInput env `ChargeLimit.Tree.Feasible true
  checkInput env `ChargeLimit.Tree.HasCost true
  checkInput env `ChargeLimit.Tree.HasRate true
  checkInput env `ChargeLimit.Tree.factor true
  checkInput env `ChargeLimit.Tree.Aligned true
  checkInput env `ChargeLimit.Tree.effective true
  checkInput env `ChargeLimit.Tree.measured true
  checkInput env `ChargeLimit.Tree.forward true
  checkInput env `ChargeLimit.Tree.currentTerm true
  checkInput env `ChargeLimit.Tree.discrepancy true
  checkInput env `ChargeLimit.Tree.forwardError true
  checkInput env `ChargeLimit.Whitney.centered true
  checkInput env `ChargeLimit.Whitney.readClover true
  checkInput env `ChargeLimit.Tree.pairing true
  checkInput env `ChargeLimit.Tree.inducedForce true
  checkInput env `ChargeLimit.Tree.stencil true
  checkInput env `ChargeLimit.Tree.forceReading true
  checkInput env `ChargeLimit.Tree.response true
  checkInput env `ChargeLimit.Tree.symbol true
  checkInput env `ChargeLimit.Tree.stripeField true
  checkInput env `ChargeLimit.Dispersion.Anti true
  checkInput env `ChargeLimit.Dispersion.Joint true
  checkInput env `ChargeLimit.Dispersion.radius true
  checkInput env `ChargeLimit.Dispersion.symbol true
  checkInput env `ChargeLimit.Dispersion.wave true
  checkInput env `ChargeLimit.Dispersion.phase true
  checkInput env `ChargeLimit.Dispersion.angle true
  checkInput env `ChargeLimit.Dispersion.observed true
  checkInput env `ChargeLimit.Dispersion.probe true
  checkInput env `ChargeLimit.Dispersion.test true
  checkInput env `ChargeLimit.Dispersion.record true
  checkInput env `ChargeLimit.Dispersion.reading true
  checkInput env `ChargeLimit.Dispersion.output true
  checkInput env `ChargeLimit.Dispersion.projected true
  checkInput env `ChargeLimit.Forest.Branch true
  checkInput env `ChargeLimit.Forest.Anchored true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Forest.Fixed true
  checkInput env `ChargeLimit.Forest.lift true
  checkInput env `ChargeLimit.Forest.reduce true
  checkInput env `ChargeLimit.Forest.reference true
  checkInput env `ChargeLimit.Forest.distanceSq true
  checkInput env `ChargeLimit.Forest.curvatureSq true
  checkInput env `ChargeLimit.Forest.linkSq true
  checkInput env `ChargeLimit.Forest.TreeFixed true
  checkInput env `ChargeLimit.Forest.Based true
  checkInput env `ChargeLimit.Forest.sectionMap true
  checkInput env `ChargeLimit.Forest.Slice true
  checkInput env `ChargeLimit.Forest.optimum true
  checkInput env `ChargeLimit.Optimum.Slope true
  checkInput env `ChargeLimit.Optimum.Velocity true
  checkInput env `ChargeLimit.Optimum.Rooted true
  checkInput env `ChargeLimit.Optimum.Trial true
  checkInput env `ChargeLimit.Optimum.Minimizes true
  checkInput env `ChargeLimit.Optimum.Maximizes true
  checkInput env `ChargeLimit.Optimum.minimum true
  checkInput env `ChargeLimit.Optimum.maximum true
  checkInput env `ChargeLimit.Optimum.Large true
  checkInput env `ChargeLimit.Optimum.profile true
  checkInput env `ChargeLimit.Optimum.rooted true
  checkInput env `ChargeLimit.Optimum.stripe true
  checkInput env `ChargeLimit.TreeHaar.branch true
  checkInput env `ChargeLimit.TreeHaar.reserved true
  checkInput env `ChargeLimit.TreeHaar.slot true
  checkInput env `ChargeLimit.TreeHaar.read true
  checkInput env `ChargeLimit.TreeHaar.fill true
  checkInput env `ChargeLimit.TreeHaar.extend true
  checkInput env `ChargeLimit.TreeHaar.frame true
  checkInput env `ChargeLimit.TreeHaar.undo true
  checkInput env `ChargeLimit.TreeHaar.encode true
  checkInput env `ChargeLimit.TreeHaar.decode true
  checkInput env `ChargeLimit.TreeHaar.coordinates true
  checkInput env `ChargeLimit.TreeHaar.rebuild true
  checkInput env `ChargeLimit.TreeHaar.Invariant true
  checkInput env `ChargeLimit.TreeHaar.density true
  checkInput env `ChargeLimit.TreeHaar.functional true
  checkInput env `ChargeLimit.TreeHaar.cell true
  checkInput env `ChargeLimit.TreeHaar.act true
  checkInput env `ChargeLimit.Laplace.point true
  checkInput env `ChargeLimit.Laplace.cap true
  checkInput env `ChargeLimit.Laplace.dim true
  checkInput env `ChargeLimit.Laplace.volumeAt true
  checkInput env `ChargeLimit.Laplace.action true
  checkInput env `ChargeLimit.Laplace.heat true
  checkInput env `ChargeLimit.Laplace.bulk true
  checkInput env `ChargeLimit.Laplace.prefactor true
  checkInput env `ChargeLimit.Laplace.integrand true
  checkInput env `ChargeLimit.Laplace.partition true
  checkInput env `ChargeLimit.Laplace.mean true
  checkInput env `ChargeLimit.Laplace.power true
  checkInput env `ChargeLimit.Laplace.Vanishes true
  checkInput env `ChargeLimit.Laplace.average true
  checkInput env `ChargeLimit.Laplace.Available true
  checkInput env `ChargeLimit.Laplace.levels true
  checkInput env `ChargeLimit.Laplace.bottom true
  checkInput env `ChargeLimit.Laplace.free true
  checkInput env `ChargeLimit.Laplace.rate true
  checkInput env `ChargeLimit.Thermal.both true
  checkInput env `ChargeLimit.Thermal.punctured true
  checkInput env `ChargeLimit.Thermal.Joint true
  checkInput env `ChargeLimit.Thermal.half true
  checkInput env `ChargeLimit.Thermal.Phase true
  checkInput env `ChargeLimit.Thermal.Phase.change true
  checkInput env `ChargeLimit.Thermal.Expansion true
  checkInput env `ChargeLimit.Thermal.Expansion.relative true
  checkInput env `ChargeLimit.Thermal.Expansion.Represents true
  checkInput env `ChargeLimit.Thermal.Taylor.first true
  checkInput env `ChargeLimit.Thermal.Taylor.second true
  checkInput env `ChargeLimit.Thermal.Taylor.rem true
  checkInput env `ChargeLimit.Thermal.ratioLog true
  checkInput env `ChargeLimit.Thermal.ratioExp true
  checkInput env `ChargeLimit.Thermal.Expansion.slope true
  checkInput env `ChargeLimit.Thermal.Expansion.correction true
  checkInput env `ChargeLimit.Thermal.Expansion.coefficient true
  checkInput env `ChargeLimit.Thermal.Model.shift true
  checkInput env `ChargeLimit.Thermal.Model.path true
  checkInput env `ChargeLimit.Thermal.Model.Smooth true
  checkInput env `ChargeLimit.Thermal.Model.matrices true
  checkInput env `ChargeLimit.Thermal.Model.field true
  checkInput env `ChargeLimit.Thermal.Model.deform true
  checkInput env `ChargeLimit.Thermal.Model.energy true
  checkInput env `ChargeLimit.Thermal.Model.cutoff true
  checkInput env `ChargeLimit.Thermal.Model.phase true
  checkInput env `ChargeLimit.Thermal.Model.expansion true
  checkInput env `ChargeLimit.Thermal.Model.coefficient true
  checkInput env `ChargeLimit.Thermal.Model.responds true
  checkInput env `ChargeLimit.Thermal.Model.spin_row true
  checkInput env `ChargeLimit.Thermal.Model.bulkMark true
  checkInput env `ChargeLimit.Thermal.Model.edgeMark true
  checkInput env `ChargeLimit.Thermal.Model.average true
  checkInput env `ChargeLimit.Thermal.Model.averageC true
  checkInput env `ChargeLimit.Thermal.Model.Reads true
  checkInput env `ChargeLimit.Thermal.Model.equations true
  checkInput env `ChargeLimit.Thermal.Model.sign_test true
  checkInput env `ChargeLimit.Thermal.Model.estimates true
  checkInput env `ChargeLimit.Thermal.Model.fitted true
  checkInput env `ChargeLimit.Thermal.Projection.output true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Thermal.Projection.equations true
  checkInput env `ChargeLimit.Thermal.Signed.vacuum true
  checkInput env `ChargeLimit.Thermal.Signed.test true
  checkInput env `ChargeLimit.Thermal.Signed.partitionC true
  checkInput env `ChargeLimit.Thermal.Signed.ratio true
  checkInput env `ChargeLimit.Thermal.Signed.equations true
  checkInput env `ChargeLimit.Thermal.Signed.fitted true
  checkInput env `ChargeLimit.Thermal.Signed.projected true
  checkInput env `ChargeLimit.Thermal.Signed.sign_test true
  checkInput env `ChargeLimit.Thermal.Signed.density true
  checkInput env `ChargeLimit.Thermal.Signed.observable true
  checkInput env `ChargeLimit.Thermal.Signed.expectation_eq true
  checkInput env `ChargeLimit.Thermal.Vacuum.potential true
  checkInput env `ChargeLimit.Thermal.Vacuum.logPf true
  checkInput env `ChargeLimit.Thermal.Vacuum.secant true
  checkInput env `ChargeLimit.Thermal.Vacuum.curvature true
  checkInput env `ChargeLimit.Thermal.Vacuum.cost true
  checkInput env `ChargeLimit.Thermal.Vacuum.coefficient true
  checkInput env `ChargeLimit.Thermal.Vacuum.agree true
  checkInput env `ChargeLimit.Chart.action true
  checkInput env `ChargeLimit.Chart.field true
  checkInput env `ChargeLimit.Chart.Free true
  checkInput env `ChargeLimit.Chart.grad true
  checkInput env `ChargeLimit.Chart.Fiber true
  checkInput env `ChargeLimit.Chart.diag true
  checkInput env `ChargeLimit.Chart.uniform true
  checkInput env `ChargeLimit.Chart.Near true
  checkInput env `ChargeLimit.Chart.seed true
  checkInput env `ChargeLimit.Chart.Bounds.ratio true
  checkInput env `ChargeLimit.Chart.Bounds.margin true
  checkInput env `ChargeLimit.Chart.Bounds.solve true
  checkInput env `ChargeLimit.Chart.Bounds.lift true
  checkInput env `ChargeLimit.Chart.stationary_section true
  checkInput env `ChargeLimit.Chart.block true
  checkInput env `ChargeLimit.Chart.Bounds.green true
  checkInput env `ChargeLimit.Chart.Bounds.response true
  checkInput env `ChargeLimit.Chart.farRow true
  checkInput env `ChargeLimit.Chart.Bounds.tangent true
  checkInput env `ChargeLimit.Chart.Bounds.equations true
  checkInput env `ChargeLimit.Chart.Bounds.value true
  checkInput env `ChargeLimit.Chart.Bounds.reduced true
  checkInput env `ChargeLimit.Chart.Bounds.coarseRow true
  checkInput env `ChargeLimit.Chart.Bounds.locality true
  checkInput env `ChargeLimit.Chart.Coordinates.ambient true
  checkInput env `ChargeLimit.Chart.Coordinates.log true
  checkInput env `ChargeLimit.Chart.Coordinates.data true
  checkInput env `ChargeLimit.Chart.Coordinates.distance true
  checkInput env `ChargeLimit.Chart.Coordinates.Control.point true
  checkInput env `ChargeLimit.Chart.Coordinates.Control.radius true
  checkInput env `ChargeLimit.Chart.Coordinates.Control.constant true
  checkInput env `ChargeLimit.Chart.Coordinates.global_extrema true
  checkInput env `ChargeLimit.Gibbs.weight true
  checkInput env `ChargeLimit.Gibbs.peak true
  checkInput env `ChargeLimit.Gibbs.distSq true
  checkInput env `ChargeLimit.Gibbs.mass true
  checkInput env `ChargeLimit.Gibbs.tilt true
  checkInput env `ChargeLimit.Gibbs.event true
  checkInput env `ChargeLimit.Gibbs.probability true
  checkInput env `ChargeLimit.Gibbs.Estimate true
  checkInput env `ChargeLimit.Gibbs.Common true
  checkInput env `ChargeLimit.Gibbs.concentration true
  checkInput env `ChargeLimit.Chart.Bounds.slope true
  checkInput env `ChargeLimit.Chart.Coordinates.Control.Zone.charge true
  checkInput env `ChargeLimit.Gibbs.classical_bound true
  checkInput env `ChargeLimit.Gibbs.classical_limit true
  checkInput env `ChargeLimit.Chart.Bounds.Modulus true
  checkInput env `ChargeLimit.Chart.Bounds.amplitude true
  checkInput env `ChargeLimit.Chart.Bounds.cubic true
  checkInput env `ChargeLimit.Chart.Coordinates.vector true
  checkInput env `ChargeLimit.Gibbs.schur_estimate true
  checkInput env `ChargeLimit.Gibbs.relative true
  checkInput env `ChargeLimit.Gibbs.varying true
  checkInput env `ChargeLimit.Gibbs.Volume.sectionAt true
  checkInput env `ChargeLimit.Gibbs.Volume.cubic_mass true
  checkInput env `ChargeLimit.Gibbs.entropy true
  checkInput env `ChargeLimit.Gibbs.entropy_limit true
  checkInput env `ChargeLimit.LocalHaar.put true
  checkInput env `ChargeLimit.LocalHaar.get true
  checkInput env `ChargeLimit.LocalHaar.shift true
  checkInput env `ChargeLimit.LocalHaar.jac true
  checkInput env `ChargeLimit.LocalHaar.Regular true
  checkInput env `ChargeLimit.LocalHaar.Regular.Core true
  checkInput env `ChargeLimit.LocalHaar.Regular.Core.density true
  checkInput env `ChargeLimit.LocalHaar.coordinate_law true
  checkInput env `ChargeLimit.Asymptotic.size true
  checkInput env `ChargeLimit.Asymptotic.cost true
  checkInput env `ChargeLimit.Asymptotic.form true
  checkInput env `ChargeLimit.Asymptotic.Phase true
  checkInput env `ChargeLimit.Asymptotic.Window true
  checkInput env `ChargeLimit.Asymptotic.normal true
  checkInput env `ChargeLimit.Asymptotic.gaussianMass true
  checkInput env `ChargeLimit.Asymptotic.damped true
  checkInput env `ChargeLimit.Asymptotic.prefactor true
  checkInput env `ChargeLimit.Fluctuation.center true
  checkInput env `ChargeLimit.Fluctuation.energy true
  checkInput env `ChargeLimit.Fluctuation.amplitude true
  checkInput env `ChargeLimit.Fluctuation.coefficient true
  checkInput env `ChargeLimit.Fluctuation.scaled true
  checkInput env `ChargeLimit.Fluctuation.correction true
  checkInput env `ChargeLimit.Fluctuation.pf true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Fluctuation.marked true
  checkInput env `ChargeLimit.Fluctuation.signedCorrection true
  checkInput env `ChargeLimit.Fluctuation.integrated true
  checkInput env `ChargeLimit.Fluctuation.massless true
  checkInput env `ChargeLimit.Asymptotic.Gaussian.basis true
  checkInput env `ChargeLimit.Asymptotic.Gaussian.bilinear true
  checkInput env `ChargeLimit.Asymptotic.Gaussian.matrix true
  checkInput env `ChargeLimit.Asymptotic.Gaussian.determinant true
  checkInput env `ChargeLimit.Asymptotic.Gaussian.evaluate true
  checkInput env `ChargeLimit.Fluctuation.gaugeLoop true
  checkInput env `ChargeLimit.Fluctuation.signedLoop true
  checkInput env `ChargeLimit.Fluctuation.loops true
  checkInput env `ChargeLimit.ThermalJet.Regular true
  checkInput env `ChargeLimit.ThermalJet.Moving true
  checkInput env `ChargeLimit.ThermalJet.partition true
  checkInput env `ChargeLimit.ThermalJet.Expansion true
  checkInput env `ChargeLimit.ThermalJet.Moving.expansion true
  checkInput env `ChargeLimit.ThermalJet.changeLog true
  checkInput env `ChargeLimit.ThermalJet.Expansion.logs true
  checkInput env `ChargeLimit.Fluctuation.SmoothPath true
  checkInput env `ChargeLimit.Fluctuation.shift true
  checkInput env `ChargeLimit.Fluctuation.rateShift true
  checkInput env `ChargeLimit.Fluctuation.loopSecant true
  checkInput env `ChargeLimit.Fluctuation.signedShift true
  checkInput env `ChargeLimit.Fluctuation.signedRateShift true
  checkInput env `ChargeLimit.Fluctuation.signedSecant true
  checkInput env `ChargeLimit.Fluctuation.SecondOrder true
  checkInput env `ChargeLimit.Fluctuation.second_order true
  checkInput env `ChargeLimit.Fluctuation.rays true
  checkInput env `ChargeLimit.LogDet.speed true
  checkInput env `ChargeLimit.LogDet.secondTrace true
  checkInput env `ChargeLimit.LogDet.jacobi true
  checkInput env `ChargeLimit.Fluctuation.traceTerm true
  checkInput env `ChargeLimit.Fluctuation.response true
  checkInput env `ChargeLimit.Fluctuation.formula true
  checkInput env `ChargeLimit.Fluctuation.explicit_rays true
  checkInput env `ChargeLimit.Fluctuation.shell true
  checkInput env `ChargeLimit.Fluctuation.localShift true
  checkInput env `ChargeLimit.Fluctuation.intrinsic_shift true
  checkInput env `ChargeLimit.Fluctuation.split_response true
  checkInput env `ChargeLimit.Fluctuation.shell_response true
  checkInput env `ChargeLimit.Fluctuation.compare_cutoffs true
  checkInput env `ChargeLimit.Fluctuation.gaugePotential true
  checkInput env `ChargeLimit.Fluctuation.signedPotential true
  checkInput env `ChargeLimit.Fluctuation.gaugeForm true
  checkInput env `ChargeLimit.Fluctuation.signedForm true
  checkInput env `ChargeLimit.Fluctuation.tangent_secants true
  checkInput env `ChargeLimit.Fluctuation.insensitive true
  checkInput env `ChargeLimit.Fluctuation.gradient true
  checkInput env `ChargeLimit.Fluctuation.divergence true
  checkInput env `ChargeLimit.Fluctuation.gauge_identity true
  checkInput env `ChargeLimit.Fluctuation.gradients true
  checkInput env `ChargeLimit.Fluctuation.transverse true
  checkInput env `ChargeLimit.FreeHessian.idx true
  checkInput env `ChargeLimit.FreeHessian.H true
  checkInput env `ChargeLimit.FreeHessian.inverse true
  checkInput env `ChargeLimit.FreeHessian.entries true
  checkInput env `ChargeLimit.FreeHessian.decay true
  checkInput env `ChargeLimit.FreeHessian.shifted true
  checkInput env `ChargeLimit.FreeHessian.panel true
  checkInput env `ChargeLimit.FreeHessian.potential true
  checkInput env `ChargeLimit.FreeHessian.ray true
  checkInput env `ChargeLimit.FreeHessian.stationary true
  checkInput env `ChargeLimit.FreeHessian.reduction true
  checkInput env `ChargeLimit.FreeHessian.gauge_bound true
  checkInput env `ChargeLimit.FreeHessian.inverse_ball true
  checkInput env `ChargeLimit.FreeHessian.fine_bound true
  checkInput env `ChargeLimit.FreeHessian.log_cubic true
  checkInput env `ChargeLimit.FreeHessian.quad true
  checkInput env `ChargeLimit.FreeHessian.jointCost true
  checkInput env `ChargeLimit.FreeHessian.branch true
  checkInput env `ChargeLimit.FreeHessian.leading true
  checkInput env `ChargeLimit.FreeHessian.branch_expansion true
  checkInput env `ChargeLimit.FreeHessian.gauge_cubic true
  checkInput env `ChargeLimit.FreeHessian.varying true
  checkInput env `ChargeLimit.LocalHaar.cosines true
  checkInput env `ChargeLimit.FreeHessian.activity true
  checkInput env `ChargeLimit.Saddle.Model true
  checkInput env `ChargeLimit.Saddle.models true
  checkInput env `ChargeLimit.Saddle.Fits true
  checkInput env `ChargeLimit.Saddle.Doubling true
  checkInput env `ChargeLimit.Saddle.total true
  checkInput env `ChargeLimit.Saddle.centerMass true
  checkInput env `ChargeLimit.Saddle.expense true
  checkInput env `ChargeLimit.Saddle.damping true
  checkInput env `ChargeLimit.Saddle.tail true
  checkInput env `ChargeLimit.Saddle.comparison true
  checkInput env `ChargeLimit.Saddle.reference true
  checkInput env `ChargeLimit.Saddle.residual true
  checkInput env `ChargeLimit.Saddle.deviation true
  checkInput env `ChargeLimit.Saddle.signedDeviation true
  checkInput env `ChargeLimit.Saddle.width true
  checkInput env `ChargeLimit.Saddle.errorScale true
  checkInput env `ChargeLimit.Saddle.estimate true
  checkInput env `ChargeLimit.Saddle.quantitative true
  checkInput env `ChargeLimit.Saddle.Converges true
  checkInput env `ChargeLimit.Saddle.limits true
  checkInput env `ChargeLimit.Saddle.growing true
  checkInput env `ChargeLimit.Saddle.joint true
  checkInput env `ChargeLimit.Propagator.label true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.Propagator.frequency true
  checkInput env `ChargeLimit.Propagator.eigen true
  checkInput env `ChargeLimit.Propagator.moment true
  checkInput env `ChargeLimit.Propagator.flat true
  checkInput env `ChargeLimit.Propagator.green true
  checkInput env `ChargeLimit.Propagator.fourier true
  checkInput env `ChargeLimit.Schatten.hs true
  checkInput env `ChargeLimit.Schatten.load true
  checkInput env `ChargeLimit.Schatten.line true
  checkInput env `ChargeLimit.Propagator.Clean true
  checkInput env `ChargeLimit.Propagator.Free true
  checkInput env `ChargeLimit.Propagator.colorLoad true
  checkInput env `ChargeLimit.Relative.Bound true
  checkInput env `ChargeLimit.Relative.Cost true
  checkInput env `ChargeLimit.Relative.core true
  checkInput env `ChargeLimit.Relative.dirac true
  checkInput env `ChargeLimit.Relative.ratio true
  checkInput env `ChargeLimit.Relative.width true
  checkInput env `ChargeLimit.ComplexLink.color true
  checkInput env `ChargeLimit.ComplexLink.ray true
  checkInput env `ChargeLimit.ComplexLink.Patch true
  checkInput env `ChargeLimit.ComplexLink.place true
  checkInput env `ChargeLimit.ComplexLink.forward true
  checkInput env `ChargeLimit.ComplexLink.backward true
  checkInput env `ChargeLimit.ComplexLink.length true
  checkInput env `ChargeLimit.ComplexLink.wilson true
  checkInput env `ChargeLimit.ComplexLink.Domain true
  checkInput env `ChargeLimit.ComplexLink.family true
  checkInput env `ChargeLimit.DiskJet.Region true
  checkInput env `ChargeLimit.DiskJet.step true
  checkInput env `ChargeLimit.DiskJet.logarithm true
  checkInput env `ChargeLimit.DiskJet.coefficient true
  checkInput env `ChargeLimit.DiskJet.Second true
  checkInput env `ChargeLimit.Massless.value true
  checkInput env `ChargeLimit.Massless.increment true
  checkInput env `ChargeLimit.Massless.Chart true
  checkInput env `ChargeLimit.Saddle.Both true
  checkInput env `ChargeLimit.Saddle.fermion true
  checkInput env `ChargeLimit.Laplace.Probe.extent true
  checkInput env `ChargeLimit.Laplace.Probe.Curves true
  checkInput env `ChargeLimit.Laplace.Probe.Constants.tame true
  checkInput env `ChargeLimit.Laplace.Probe.uniform true
  checkInput env `ChargeLimit.Laplace.Probe.coefficient true
  checkInput env `ChargeLimit.Saddle.Matching.balance true
  checkInput env `ChargeLimit.Saddle.Matching.wilsonAt true
  checkInput env `ChargeLimit.Saddle.Matching.signedAt true
  checkInput env `ChargeLimit.Saddle.Matching.quantitative true
  checkInput env `ChargeLimit.Saddle.Matching.shrinking true
  checkInput env `ChargeLimit.Saddle.Matching.joint true
  checkInput env `ChargeLimit.Saddle.Matching.coefficients true
  checkInput env `ChargeLimit.Saddle.Matching.both true
  checkInput env `ChargeLimit.Screening.screening_eq true
  checkInput env `ChargeLimit.Screening.wilson_limit true
  checkInput env `ChargeLimit.Screening.discrete true
  checkInput env `ChargeLimit.Annulus.logarithm true
  checkInput env `ChargeLimit.Annulus.angular true
  checkInput env `ChargeLimit.Infrared.term_bound true
  checkInput env `ChargeLimit.Infrared.logarithm true
  checkInput env `ChargeLimit.Infrared.conventional true
  checkInput env `ChargeLimit.Infrared.fourfold true
  checkInput env `ChargeLimit.Infrared.limit true
  checkInput env `ChargeLimit.HardStep.measured true
  checkInput env `ChargeLimit.HardStep.identity true
  checkInput env `ChargeLimit.HardStep.limit true
  checkInput env `ChargeLimit.HardStep.measured_limit true
  checkInput env `ChargeLimit.LocalResponse.identity true
  checkInput env `ChargeLimit.LocalResponse.exponential true
  checkInput env `ChargeLimit.LocalResponse.weighted true
  checkInput env `ChargeLimit.GaugeWave.area true
  checkInput env `ChargeLimit.GaugeWave.wilson true
  checkInput env `ChargeLimit.HardStep.signed_log true
  checkInput env `ChargeLimit.HardStep.signed_limit true
  checkInput env `ChargeLimit.HardStep.quantitative true
  checkInput env `ChargeLimit.HardStep.estimates true
  checkInput env `ChargeLimit.HardStep.joint true
  checkInput env `ChargeLimit.HardStep.coefficient_limit true
  checkInput env `ChargeLimit.AxialSchur.multiplier true
  checkInput env `ChargeLimit.AxialSchur.optimum true
  checkInput env `ChargeLimit.AxialSchur.physical true
  checkInput env `ChargeLimit.AxialSchur.logarithm true
  checkInput env `ChargeLimit.AxialSchur.joint true
  checkInput env `ChargeLimit.AxialSchur.coefficient_limit true
  checkInput env `ChargeLimit.Brascamp.Grid.Rates.bochner true
  checkInput env `ChargeLimit.Brascamp.Grid.Rates.covariance true
  checkInput env `ChargeLimit.Brascamp.Mesh.Jet.riemann true
  checkInput env `ChargeLimit.Brascamp.Mesh.bend_to true
  checkInput env `ChargeLimit.Brascamp.Mesh.Strong.lower true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.covariance_bound true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.product true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.poincare true
  checkInput env `ChargeLimit.Brascamp.Mesh.hess_tilt true
  checkInput env `ChargeLimit.Brascamp.Mesh.tilted_variance true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.laplace true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.square true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.tail true
  checkInput env `ChargeLimit.Brascamp.Mesh.Lower.excursion true
  checkInput env `ChargeLimit.BoxLaw.weighted_gap true
  checkInput env `ChargeLimit.BoxLaw.energy_second true
  checkInput env `ChargeLimit.BoxLaw.lower true
  checkInput env `ChargeLimit.BoxLaw.centered true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.BoxLaw.Region.mixed true
  checkInput env `ChargeLimit.BoxLaw.Region.square true
  checkInput env `ChargeLimit.BoxLaw.Region.excursion true
  checkInput env `ChargeLimit.BoxLaw.Region.tail true
  checkInput env `ChargeLimit.BoxLaw.Region.face true
  checkInput env `ChargeLimit.BoxLaw.Region.change true
  checkInput env `ChargeLimit.BoxLaw.rate_exists true
  checkInput env `ChargeLimit.BoxLaw.Rate.slow true
  checkInput env `ChargeLimit.BoxLaw.Rate.damp true
  checkInput env `ChargeLimit.BoxLaw.Region.stiff_bound true
  checkInput env `ChargeLimit.BoxLaw.optimal true
  checkInput env `ChargeLimit.BoxLaw.Region.score_covariance true
  checkInput env `ChargeLimit.BoxLaw.Valid.smooth true
  checkInput env `ChargeLimit.BoxLaw.Valid.second true
  checkInput env `ChargeLimit.BoxLaw.Region.identity true
  checkInput env `ChargeLimit.BoxLaw.exponential true
  checkInput env `ChargeLimit.BoxLaw.summable_rows true
  checkInput env `ChargeLimit.BoxLaw.Profile true
  checkInput env `ChargeLimit.BoxLaw.SmallLoops.links true
  checkInput env `ChargeLimit.BoxLaw.volume_pack true
  checkInput env `ChargeLimit.BoxLaw.Fit.integrate true
  checkInput env `ChargeLimit.BoxLaw.Fit.coefficient true
  checkInput env `ChargeLimit.BoxLaw.Fit.uniform true
  checkInput env `ChargeLimit.BoxLaw.actual true
  checkInput env `ChargeLimit.BoxLaw.Fit.frechet true
  checkInput env `ChargeLimit.BoxLaw.setup true
  checkInput env `ChargeLimit.BoxLaw.Setup.diagonal true
  checkInput env `ChargeLimit.BoxLaw.Tiles.weights true
  checkInput env `ChargeLimit.BoxLaw.Region.mass_error true
  checkInput env `ChargeLimit.BoxLaw.Setup.comparison true
  checkInput env `ChargeLimit.BoxLaw.entry true
  checkInput env `ChargeLimit.BoxLaw.Setup.entry_bound true
  checkInput env `ChargeLimit.BoxLaw.Setup.entries true
  checkInput env `ChargeLimit.BoxLaw.Setup.rows true
  checkInput env `ChargeLimit.BoxLaw.Setup.variation true
  checkInput env `ChargeLimit.BoxLaw.Setup.gradients true
  checkInput env `ChargeLimit.BoxLaw.Setup.area true
  checkInput env `ChargeLimit.BoxLaw.Setup.measured true
  checkInput env `ChargeLimit.BoxLaw.Setup.readings true
  checkInput env `ChargeLimit.BoxLaw.logarithm true
  checkInput env `ChargeLimit.BoxLaw.Readings.joint true
  checkInput env `ChargeLimit.BoxLaw.Readings.at_log true
  checkInput env `ChargeLimit.BoxLaw.Region.half true
  checkInput env `ChargeLimit.BoxLaw.Region.radial true
  checkInput env `ChargeLimit.BoxLaw.Controlled.poincare true
  checkInput env `ChargeLimit.BoxLaw.Controlled.twice true
  checkInput env `ChargeLimit.BoxLaw.Controlled.moment true
  checkInput env `ChargeLimit.BoxLaw.Controlled.cover_bound true
  checkInput env `ChargeLimit.BoxLaw.fourth_cover true
  checkInput env `ChargeLimit.BoxLaw.fourth_moment true
  checkInput env `ChargeLimit.BoxLaw.excess_bound true
  checkInput env `ChargeLimit.BoxLaw.haar_bound true
  checkInput env `ChargeLimit.BoxLaw.phase_bound true
  checkInput env `ChargeLimit.BoxLaw.phase_zero true
  checkInput env `ChargeLimit.BoxLaw.phase_physical true
  checkInput env `ChargeLimit.BoxLaw.centeredScore_eq true
  checkInput env `ChargeLimit.BoxLaw.Region.partial_centered true
  checkInput env `ChargeLimit.BoxLaw.Region.column true
  checkInput env `ChargeLimit.BoxLaw.scores true
  checkInput env `ChargeLimit.BoxLaw.Scores.exponential true
  checkInput env `ChargeLimit.BoxLaw.Scores.uniform true
  checkInput env `ChargeLimit.BoxLaw.fourth_symmetric true
  checkInput env `ChargeLimit.BoxLaw.Profile.four true
  checkInput env `ChargeLimit.BoxLaw.PhaseBound.jet true
  checkInput env `ChargeLimit.BoxLaw.PhaseBound.layer_second true
  checkInput env `ChargeLimit.BoxLaw.PhaseBound.layer_fourth true
  checkInput env `ChargeLimit.BoxLaw.PhaseBound.taylor true
  checkInput env `ChargeLimit.BoxLaw.Scores.curvature true
  checkInput env `ChargeLimit.BoxLaw.Scores.taylor true
  checkInput env `ChargeLimit.BoxLaw.log_quadratic true
  checkInput env `ChargeLimit.BoxLaw.Scores.expansion true
  checkInput env `ChargeLimit.BoxLaw.Setup.expansion true
  checkInput env `ChargeLimit.BoxLaw.polarized_probe true
  checkInput env `ChargeLimit.BoxLaw.cubic_section true
  checkInput env `ChargeLimit.BoxLaw.quartic_section true
  checkInput env `ChargeLimit.BoxLaw.Expansion.compare true
  checkInput env `ChargeLimit.BoxLaw.minimum_quartic true
  checkInput env `ChargeLimit.BoxLaw.Setup.along true
  checkInput env `ChargeLimit.BoxLaw.Setup.normalized_ball true
  checkInput env `ChargeLimit.BoxLaw.Setup.rate_control true
  checkInput env `ChargeLimit.BoxLaw.Setup.slope true
  checkInput env `ChargeLimit.BoxLaw.Setup.increments true
  checkInput env `ChargeLimit.BoxLaw.Setup.finite_readings true
  checkInput env `ChargeLimit.BoxLaw.finite_logarithm true
  checkInput env `ChargeLimit.BoxLaw.amplitude_bounded true
  checkInput env `ChargeLimit.BoxLaw.FiniteReadings.joint true
  checkInput env `ChargeLimit.BoxLaw.classical_pair true
  checkInput env `ChargeLimit.BoxLaw.Channel.formula true
  checkInput env `ChargeLimit.BoxLaw.Setup.direct true
  checkInput env `ChargeLimit.BoxLaw.direct_logarithm true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.physical true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.error true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.tracking true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.joint true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.at_log true
  checkInput env `ChargeLimit.BoxLaw.DirectWindow.density_limit true
  checkInput env `ChargeLimit.BoxLaw.Channel.continuous true
  checkInput env `ChargeLimit.BoxLaw.AffineBound.spec true
  checkInput env `ChargeLimit.BoxLaw.AffineBound.strict true
  checkInput env `ChargeLimit.BoxLaw.fixed_multiplier true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.BoxLaw.Setup.calibration true
  checkInput env `ChargeLimit.BoxLaw.calibration true
  checkInput env `ChargeLimit.BoxLaw.Calibration.exact_fit true
  checkInput env `ChargeLimit.BoxLaw.Calibration.inverse_limit true
  checkInput env `ChargeLimit.BoxLaw.Calibration.fit_limit true
  checkInput env `ChargeLimit.BoxLaw.Calibration.shift true
  checkInput env `ChargeLimit.BoxLaw.Calibration.fit_error true
  checkInput env `ChargeLimit.VectorLoop.diff_eq true
  checkInput env `ChargeLimit.VectorLoop.bare_eq true
  checkInput env `ChargeLimit.VectorLoop.ghost_rules true
  checkInput env `ChargeLimit.VectorLoop.completed_flat true
  checkInput env `ChargeLimit.VectorLoop.free_inverses true
  checkInput env `ChargeLimit.VectorLoop.good_vector true
  checkInput env `ChargeLimit.VectorLoop.works_completion true
  checkInput env `ChargeLimit.VectorLoop.torus_real true
  checkInput env `ChargeLimit.VectorLoop.color_dual true
  checkInput env `ChargeLimit.VectorLoop.acted_right true
  checkInput env `ChargeLimit.VectorLoop.exponential_hessian true
  checkInput env `ChargeLimit.VectorLoop.transported_trace true
  checkInput env `ChargeLimit.VectorLoop.wilson_identity true
  checkInput env `ChargeLimit.VectorLoop.wilson_entries true
  checkInput env `ChargeLimit.VectorLoop.gradient_entries true
  checkInput env `ChargeLimit.VectorLoop.vector_rules true
  checkInput env `ChargeLimit.VectorLoop.works_vector true
  checkInput env `ChargeLimit.VectorLoop.scalar_hop true
  checkInput env `ChargeLimit.VectorLoop.vector_hop true
  checkInput env `ChargeLimit.VectorLoop.vector_both true
  checkInput env `ChargeLimit.VectorLoop.ghost_both true
  checkInput env `ChargeLimit.VectorLoop.vector_transverse true
  checkInput env `ChargeLimit.VectorLoop.plane_square true
  checkInput env `ChargeLimit.VectorLoop.total_limit true
  checkInput env `ChargeLimit.VectorLoop.model_smooth true
  checkInput env `ChargeLimit.VectorLoop.coefficient_s true
  checkInput env `ChargeLimit.VectorLoop.coefficient_limit true
  checkInput env `ChargeLimit.VectorLoop.angular true
  checkInput env `ChargeLimit.VectorLoop.chart_safe true
  checkInput env `ChargeLimit.VectorLoop.Change.gradient true
  checkInput env `ChargeLimit.VectorLoop.Change.wilson true
  checkInput env `ChargeLimit.VectorLoop.Change.reg true
  checkInput env `ChargeLimit.VectorLoop.Change.free true
  checkInput env `ChargeLimit.VectorLoop.Change.vector_law true
  checkInput env `ChargeLimit.VectorLoop.Change.total_eq true
  checkInput env `ChargeLimit.VectorLoop.Change.coefficient true
  checkInput env `ChargeLimit.VectorLoop.raw_entry true
  checkInput env `ChargeLimit.VectorLoop.mass_even true
  checkInput env `ChargeLimit.VectorLoop.estimates true
  checkInput env `ChargeLimit.VectorLoop.raw_eq true
  checkInput env `ChargeLimit.VectorLoop.hard_integral true
  checkInput env `ChargeLimit.VectorLoop.soft_integral true
  checkInput env `ChargeLimit.VectorLoop.band_integral true
  checkInput env `ChargeLimit.VectorLoop.assemble true
  checkInput env `ChargeLimit.VectorLoop.expansion true
  checkInput env `ChargeLimit.VectorLoop.subtracted_limit true
  checkInput env `ChargeLimit.VectorLoop.fixed_ratio true
  checkInput env `ChargeLimit.FiniteScreen.lattice_eq true
  checkInput env `ChargeLimit.FiniteScreen.summable_bound true
  checkInput env `ChargeLimit.FiniteScreen.radial_bound true
  checkInput env `ChargeLimit.FiniteScreen.fixed_discrete true
  checkInput env `ChargeLimit.FiniteScreen.low_eq true
  checkInput env `ChargeLimit.FiniteScreen.low_convergence true
  checkInput env `ChargeLimit.FiniteScreen.soft_int true
  checkInput env `ChargeLimit.FiniteScreen.cube_ae true
  checkInput env `ChargeLimit.FiniteScreen.high_limit true
  checkInput env `ChargeLimit.FiniteScreen.boundPart_int true
  checkInput env `ChargeLimit.FiniteScreen.reassemble true
  checkInput env `ChargeLimit.FiniteScreen.vacuum_limit true
  checkInput env `ChargeLimit.FiniteScreen.cost_limit true
  checkInput env `ChargeLimit.FiniteScreen.log_vanish true
  checkInput env `ChargeLimit.FiniteScreen.constant true
  checkInput env `ChargeLimit.FiniteScreen.partner true
  checkInput env `ChargeLimit.FiniteScreen.partner_step true
  checkInput env `ChargeLimit.FiniteScreen.combined true
  checkInput env `ChargeLimit.FiniteScreen.ap_step true
  checkInput env `ChargeLimit.FiniteScreen.step true
  checkInput env `ChargeLimit.FiniteScreen.amplitude true
  checkInput env `ChargeLimit.FiniteScreen.tiny_loss true
  checkInput env `ChargeLimit.FiniteScreen.exact_cost true
  checkInput env `ChargeLimit.FiniteScreen.difference true
  checkInput env `ChargeLimit.FiniteScreen.readout true
  checkInput env `ChargeLimit.FiniteScreen.translation true
  checkInput env `ChargeLimit.FiniteScreen.density_gap true
  checkInput env `ChargeLimit.FiniteScreen.translation_step true
  checkInput env `ChargeLimit.FiniteScreen.joint true
  checkInput env `ChargeLimit.FiniteScreen.prediction true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.normalized true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.jacobi true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.loop true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.routed true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.wrap true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.propagators true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.weight true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.finite true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.trace_eq true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.nonlinear true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.Data2.inverse true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.project true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.Sampled.realize true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.gradient_dual true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.Realizes.inv true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.replacement true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.ghost_op true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.completion_op true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.faces_ok true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.ghost_ok true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.vector_ok true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.full_loop true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.same true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.nonzero true
  checkInput env `ChargeLimit.VectorLoop.FiniteDet.regular true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.control true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.Control.taylor true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.origin true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.pointwise true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.far true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.remainder_int true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.low_converges true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.excess_limit true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.discrepancy true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.reading_eq true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.comparison true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.asymptotic true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.gauge_eq true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.gauge_limit true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.schur_limit true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.coupled_limit true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.measured_limit true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.unit_scale true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.gauge_step true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.coupled_step true
  checkInput env `ChargeLimit.VectorLoop.MeshLimit.measured_step true
  checkInput env `ChargeLimit.VectorLoop.RealWave.polarize true
  checkInput env `ChargeLimit.VectorLoop.RealWave.backward_s true
  checkInput env `ChargeLimit.VectorLoop.RealWave.wilson_s true
  checkInput env `ChargeLimit.VectorLoop.RealWave.smooth true
  checkInput env `ChargeLimit.VectorLoop.RealWave.real_plane true
  checkInput env `ChargeLimit.VectorLoop.RealWave.signal_at true
  checkInput env `ChargeLimit.VectorLoop.RealWave.link_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.first true
  checkInput env `ChargeLimit.VectorLoop.RealWave.invariant true
  checkInput env `ChargeLimit.VectorLoop.RealWave.corners_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.forward_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.backward_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.wilson_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.energy_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.pair_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.regular true
  checkInput env `ChargeLimit.VectorLoop.RealWave.twice_energy true
  checkInput env `ChargeLimit.VectorLoop.RealWave.mixed_neg true
  checkInput env `ChargeLimit.VectorLoop.RealWave.response_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.joint_eq true
  checkInput env `ChargeLimit.VectorLoop.RealWave.joint_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.phase_shift true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.wilson_shift true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.gradient_diag true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.wilson_diag true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.ghost_diag true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.vector_diag true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.energy_sum true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.lattice_period true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.vanishes true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.profile_scale true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.bound true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.stencil_bound true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.subtracted true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.tail true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.absolute true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.constant_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.finite_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.gauge_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.combined_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.measured_limit true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.unit_mass true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.gauge_step true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.combined_step true
  checkInput env `ChargeLimit.VectorLoop.Holonomy.measured_step true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.step true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.longitudinal true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.prefix true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.action true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.unit true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.test_edge true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.R_eq true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.W_eq true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Same.inv true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.gradient true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.wilson true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.ghost true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.vector true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.det true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.Pure.nonzero true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.ward true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.cancel true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.longitudinal_loop true
  checkInput env `ChargeLimit.VectorLoop.FlatGauge.combined_zero true
  checkInput env `ChargeLimit.VectorLoop.Secant.W_flip true
  checkInput env `ChargeLimit.VectorLoop.Secant.even true
  checkInput env `ChargeLimit.VectorLoop.Secant.stationary true
  checkInput env `ChargeLimit.VectorLoop.Secant.logarithm true
  checkInput env `ChargeLimit.VectorLoop.Secant.variation true
  checkInput env `ChargeLimit.VectorLoop.Secant.gauge_fixed true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.VectorLoop.Secant.joint_fixed true
  checkInput env `ChargeLimit.VectorLoop.Secant.near_all true
  checkInput env `ChargeLimit.VectorLoop.Secant.width true
  checkInput env `ChargeLimit.VectorLoop.Secant.Window.eventual true
  checkInput env `ChargeLimit.VectorLoop.Secant.Window.gauge_limit true
  checkInput env `ChargeLimit.VectorLoop.Secant.Window.joint_limit true
  checkInput env `ChargeLimit.VectorLoop.Secant.Window.step true
  checkInput env `ChargeLimit.VectorLoop.Secant.experiment true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.zero_free true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.Probe.linear_bound true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.taylor true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.wilson_cost true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.joint_remainder true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.polynomial true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.simultaneous true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.step true
  checkInput env `ChargeLimit.VectorLoop.WindowBound.explicit true
  checkInput env `ChargeLimit.Bulk.nodes true
  checkInput env `ChargeLimit.Bulk.analytic true
  checkInput env `ChargeLimit.Bulk.massless true
  checkInput env `ChargeLimit.Bulk.local_average true
  checkInput env `ChargeLimit.Bulk.fiber_bound true
  checkInput env `ChargeLimit.Bulk.cube_bound true
  checkInput env `ChargeLimit.Bulk.tree_law true
  checkInput env `ChargeLimit.Bulk.square_law true
  checkInput env `ChargeLimit.Bulk.lower true
  checkInput env `ChargeLimit.Bulk.upper true
  checkInput env `ChargeLimit.Bulk.pressure true
  checkInput env `ChargeLimit.Bulk.two_sided true
  checkInput env `ChargeLimit.Bulk.moment true
  checkInput env `ChargeLimit.Bulk.tail true
  checkInput env `ChargeLimit.Bulk.vacuum_tail true
  checkInput env `ChargeLimit.Bulk.energy true
  checkInput env `ChargeLimit.Bulk.words true
  checkInput env `ChargeLimit.Bulk.joint true
  checkInput env `ChargeLimit.Bulk.strong true
  checkInput env `ChargeLimit.Bulk.denominator true
  checkInput env `ChargeLimit.Bulk.equivalence true
  checkInput env `ChargeLimit.Bulk.normalizers true
  checkInput env `ChargeLimit.Bulk.recover true
  checkInput env `ChargeLimit.Bulk.localize true
  checkInput env `ChargeLimit.Bulk.RestrictedConstruction true
  checkInput env `ChargeLimit.Bulk.cold_limit true
  checkInput env `ChargeLimit.Bulk.small_support true
  checkInput env `ChargeLimit.Bulk.standard_limit true
  checkInput env `ChargeLimit.Bulk.pressures true
  checkInput env `ChargeLimit.Plaquettes.density true
  checkInput env `ChargeLimit.Plaquettes.upper true
  checkInput env `ChargeLimit.Plaquettes.integral_mixed true
  checkInput env `ChargeLimit.Plaquettes.entropy true
  checkInput env `ChargeLimit.Plaquettes.resolution true
  checkInput env `ChargeLimit.Plaquettes.anti true
  checkInput env `ChargeLimit.Plaquettes.lower true
  checkInput env `ChargeLimit.Plaquettes.all_upper true
  checkInput env `ChargeLimit.Plaquettes.fluctuations true
  checkInput env `ChargeLimit.Plaquettes.collapse true
  checkInput env `ChargeLimit.Plaquettes.variational true
  checkInput env `ChargeLimit.Plaquettes.measured_sandwich true
  checkInput env `ChargeLimit.Plaquettes.Thermal.contact true
  checkInput env `ChargeLimit.Plaquettes.Thermal.signed true
  checkInput env `ChargeLimit.Plaquettes.Thermal.amplitude true
  checkInput env `ChargeLimit.Plaquettes.Path.vanish true
  checkInput env `ChargeLimit.Plaquettes.Path.moderate true
  checkInput env `ChargeLimit.Plaquettes.admits true
  checkInput env `ChargeLimit.Plaquettes.Path.subtract true
  checkInput env `ChargeLimit.Plaquettes.Path.diverge true
  checkInput env `ChargeLimit.Plaquettes.simultaneous true
  checkInput env `ChargeLimit.Plaquettes.ordered_zero true
  checkInput env `ChargeLimit.Plaquettes.supply true
  checkInput env `ChargeLimit.Plaquettes.physical true
  checkInput env `ChargeLimit.JointLaw.Aligned.law true
  checkInput env `ChargeLimit.JointLaw.conditional true
  checkInput env `ChargeLimit.JointLaw.closest true
  checkInput env `ChargeLimit.JointLaw.expense true
  checkInput env `ChargeLimit.JointLaw.prediction true
  checkInput env `ChargeLimit.JointLaw.coercive true
  checkInput env `ChargeLimit.JointLaw.quadratic true
  checkInput env `ChargeLimit.JointLaw.spectral true
  checkInput env `ChargeLimit.JointLaw.constant true
  checkInput env `ChargeLimit.JointLaw.Spectral.full true
  checkInput env `ChargeLimit.JointLaw.Spectral.eigenvalues true
  checkInput env `ChargeLimit.JointLaw.Spectral.determinant true
  checkInput env `ChargeLimit.JointLaw.chiral_scale true
  checkInput env `ChargeLimit.JointLaw.Spectral.chiral_det true
  checkInput env `ChargeLimit.JointLaw.compact true
  checkInput env `ChargeLimit.JointLaw.limit_bounds true
  checkInput env `ChargeLimit.JointLaw.positive true
  checkInput env `ChargeLimit.JointLaw.nonsingular true
  checkInput env `ChargeLimit.JointLaw.opposite true
  checkInput env `ChargeLimit.JointLaw.strong true
  checkInput env `ChargeLimit.JointLaw.simultaneous true
  checkInput env `ChargeLimit.JointLaw.physical true
  checkInput env `ChargeLimit.JointLaw.Budget.chain true
  checkInput env `ChargeLimit.JointLaw.zero true
  checkInput env `ChargeLimit.JointLaw.variational true
  checkInput env `ChargeLimit.FlatGauge.curvature true
  checkInput env `ChargeLimit.FlatGauge.advance true
  checkInput env `ChargeLimit.FlatGauge.transverse true
  checkInput env `ChargeLimit.FlatGauge.axial_cost true
  checkInput env `ChargeLimit.FlatGauge.partial_control true

run_cmd do
  let env ← getEnv
  checkInput env `ChargeLimit.FlatGauge.control true
  checkInput env `ChargeLimit.FlatCost.Budget.change true
  checkInput env `ChargeLimit.FlatCost.Cost.mul true
  checkInput env `ChargeLimit.FlatCost.inverse_root true
  checkInput env `ChargeLimit.FlatCost.difference true
  checkInput env `ChargeLimit.FlatCost.physical true
  checkInput env `ChargeLimit.FlatDet.spectrum true
  checkInput env `ChargeLimit.FlatDet.displacement true
  checkInput env `ChargeLimit.FlatDet.lower true
  checkInput env `ChargeLimit.FlatDet.mass_inverse true
  checkInput env `ChargeLimit.FlatDet.relative_square true
  checkInput env `ChargeLimit.FlatDet.vacuum_upper true
  checkInput env `ChargeLimit.FlatDet.vacuum_lower true
  checkInput env `ChargeLimit.FlatDet.above true
  checkInput env `ChargeLimit.FlatDet.below true
  checkInput env `ChargeLimit.FlatPressure.partition_upper true
  checkInput env `ChargeLimit.FlatPressure.partition_lower true
  checkInput env `ChargeLimit.FlatPressure.rate true
  checkInput env `ChargeLimit.FlatPressure.optimize true
  checkInput env `ChargeLimit.FlatPressure.comparison true
  checkInput env `ChargeLimit.FlatPressure.Comparison.bound true
  checkInput env `ChargeLimit.FlatPressure.one_sided true
  checkInput env `ChargeLimit.FlatPressure.fixed true
  checkInput env `ChargeLimit.FlatPressure.moving true
  checkInput env `ChargeLimit.Brillouin.diagonalize true
  checkInput env `ChargeLimit.Brillouin.determinant true
  checkInput env `ChargeLimit.Brillouin.product true
  checkInput env `ChargeLimit.Brillouin.exact_log true
  checkInput env `ChargeLimit.Brillouin.smooth true
  checkInput env `ChargeLimit.Brillouin.lipschitz true
  checkInput env `ChargeLimit.Brillouin.tile_eq true
  checkInput env `ChargeLimit.Brillouin.choice true
  checkInput env `ChargeLimit.Brillouin.sum true
  checkInput env `ChargeLimit.Brillouin.mode_int true
  checkInput env `ChargeLimit.Brillouin.expression true
  checkInput env `ChargeLimit.Brillouin.sample_bound true
  checkInput env `ChargeLimit.Brillouin.continuity_bound true
  checkInput env `ChargeLimit.Brillouin.uniform true
  checkInput env `ChargeLimit.Brillouin.finite_limit true
  checkInput env `ChargeLimit.Brillouin.gap true
  checkInput env `ChargeLimit.Brillouin.negative true
  checkInput env `ChargeLimit.Brillouin.comparison true
  checkInput env `ChargeLimit.Brillouin.massless true
  checkInput env `ChargeLimit.Brillouin.continuous true
  checkInput env `ChargeLimit.Brillouin.moving true
  checkInput env `ChargeLimit.Brillouin.fixed true
  checkInput env `ChargeLimit.Brillouin.lower_loss true
  checkInput env `ChargeLimit.Brillouin.iterated true
  checkInput env `ChargeLimit.NearRay.kernel true
  checkInput env `ChargeLimit.NearRay.sharp true
  checkInput env `ChargeLimit.NearRay.disk true
  checkInput env `ChargeLimit.NearRay.backward true
  checkInput env `ChargeLimit.NearRay.across true
  checkInput env `ChargeLimit.NearRay.extrapolate true
  checkInput env `ChargeLimit.NearRay.witness true
  checkInput env `ChargeLimit.NearRay.good true
  checkInput env `ChargeLimit.NearRay.exact_sq true
  checkInput env `ChargeLimit.NearRay.transfer true
  checkInput env `ChargeLimit.NearRay.point true
  checkInput env `ChargeLimit.NearRay.grid true
  checkInput env `ChargeLimit.NearRay.jacobian true
  checkInput env `ChargeLimit.NearRay.volume_price true
  checkInput env `ChargeLimit.NearRay.Test.integrate true
  checkInput env `ChargeLimit.NearRay.Test.haar true
  checkInput env `ChargeLimit.NearRay.log_toll true
  checkInput env `ChargeLimit.OrbitPatch.gauge_dist true
  checkInput env `ChargeLimit.OrbitPatch.law_mean true
  checkInput env `ChargeLimit.OrbitPatch.unit true
  checkInput env `ChargeLimit.OrbitPatch.change true
  checkInput env `ChargeLimit.OrbitPatch.orbit true
  checkInput env `ChargeLimit.OrbitPatch.normalized true
  checkInput env `ChargeLimit.OrbitPatch.bound true
  checkInput env `ChargeLimit.OrbitPatch.room true
  checkInput env `ChargeLimit.OrbitPatch.guard_fixed true
  checkInput env `ChargeLimit.OrbitPatch.Room.product true
  checkInput env `ChargeLimit.OrbitPatch.marginal_integral true
  checkInput env `ChargeLimit.OrbitPatch.Room.marginal true
  checkInput env `ChargeLimit.OrbitPatch.compact true
  checkInput env `ChargeLimit.OrbitPatch.retained_le true
  checkInput env `ChargeLimit.OrbitPatch.source_ge true
  checkInput env `ChargeLimit.OrbitPatch.window true
  checkInput env `ChargeLimit.OrbitPatch.shift true
  checkInput env `ChargeLimit.OrbitPatch.Inputs.test true
  checkInput env `ChargeLimit.OrbitPatch.comparison true
  checkInput env `ChargeLimit.OrbitPatch.feasible true
  checkInput env `ChargeLimit.OrbitPatch.expense_le true
  checkInput env `ChargeLimit.OrbitPatch.law_exists true
  checkInput env `ChargeLimit.OrbitPatch.Law.lower true
  checkInput env `ChargeLimit.OrbitPatch.limit true

end ChargeLimitAudit
