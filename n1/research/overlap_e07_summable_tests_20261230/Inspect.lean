import Lean
import MultiplierTests
import PeriodicAssignment
import SupportedLimit
import PointwiseLift
import VectorLift
import IndicatorWeight

/-! Read-only client. Run after the proof modules have been compiled. -/
open Lean
namespace Query

#eval show CoreM Unit from do
  let env ← getEnv
  let wanted : List (Name × Name × Bool) := [
    (`SummableTests, `E07.Review.assigned_sup, true),
    (`SummableTests, `E07.Review.common_to_assigned, true),
    (`AssignmentLimit, `E07.Review.linear_to_assigned, true),
    (`AssignmentLimit, `E07.Review.assigned_limit, true),
    (`DyadicWeights, `E07.Review.freq, false),
    (`DyadicWeights, `E07.Review.cost, false),
    (`DyadicWeights, `E07.Review.dyadic_cost, true),
    (`SharpTests, `E07.Review.envelope, false),
    (`SharpTests, `E07.Review.test_cost, true),
    (`SharpTests, `E07.Review.summable_tests, true),
    (`SharpTests, `E07.Review.tests_total, true),
    (`SharpTests, `E07.Review.smooth_assignment, true),
    (`SharpTests, `E07.Review.smooth_assignment_limit, true),
    (`MultiplierTests, `E07.Review.multiplier_assignment, true),
    (`PeriodicModes, `E07.Review.axis, false),
    (`PeriodicModes, `E07.Review.waveNumber, false),
    (`PeriodicModes, `E07.Review.torus_probability, true),
    (`PeriodicModes, `E07.Review.mode_translation, true),
    (`PeriodicModes, `E07.Review.mode_axis, true),
    (`PeriodicModes, `E07.Review.mode_translated_deriv, true),
    (`PeriodicModes, `E07.Review.mode_value_le, true),
    (`PeriodicModes, `E07.Review.coefficient_integral, true),
    (`PeriodicModes, `E07.Review.coefficient_le, true),
    (`PeriodicModes, `E07.Review.shifted_coefficient, true),
    (`TorusPartial, `E07.Review.IsPartial, false),
    (`TorusPartial, `E07.Review.coefficient_partial, true),
    (`JetDecay, `E07.Review.Jet, false),
    (`JetDecay, `E07.Review.IsJet, false),
    (`JetDecay, `E07.Review.coefficient_power, true),
    (`JetDecay, `E07.Review.waveNumber_norm, true),
    (`JetDecay, `E07.Review.jet_decay, true),
    (`JetDecay, `E07.Review.jet_envelope, true),
    (`JetModes, `E07.Review.waveProduct, false),
    (`JetModes, `E07.Review.modeJet, false),
    (`JetModes, `E07.Review.mode_isJet, true),
    (`JetModes, `E07.Review.jet_coefficient, true),
    (`JetModes, `E07.Review.Slots, false),
    (`JetModes, `E07.Review.Window, false),
    (`JetModes, `E07.Review.window, false),
    (`JetModes, `E07.Review.waveProduct_le, true),
    (`JetModes, `E07.Review.window_growth, true),
    (`WindowSeries, `E07.Review.window_absolute, true),
    (`WindowSeries, `E07.Review.entry_summable, true),
    (`WindowSeries, `E07.Review.window_series, true),
    (`PeriodicAssignment, `E07.Review.testSpace, false),
    (`PeriodicAssignment, `E07.Review.test, false),
    (`PeriodicAssignment, `E07.Review.testMode, false),
    (`PeriodicAssignment, `E07.Review.test_series, true),
    (`PeriodicAssignment, `E07.Review.test_mode_bound, true),
    (`PeriodicAssignment, `E07.Review.periodic_assignment, true),
    (`PeriodicAssignment, `E07.Review.periodic_assignment_limit, true),
    (`SmoothWindow, `E07.Review.SmoothJet, false),
    (`SmoothWindow, `E07.Review.smoothSpace, false),
    (`SmoothWindow, `E07.Review.smoothTest, false),
    (`SmoothWindow, `E07.Review.smoothMode, false),
    (`SmoothWindow, `E07.Review.window_le, true),
    (`SmoothWindow, `E07.Review.get_window_le, true),
    (`SmoothWindow, `E07.Review.smooth_series, true),
    (`JetProduct, `E07.Review.shiftJet, false),
    (`JetProduct, `E07.Review.splitProduct, false),
    (`JetProduct, `E07.Review.productJet, false),
    (`JetProduct, `E07.Review.shift_derivatives, true),
    (`JetProduct, `E07.Review.product_derivatives, true),
    (`JetProduct, `E07.Review.split_bound, true),
    (`SmoothSupport, `E07.Review.SmoothJet.add, true),
    (`SmoothSupport, `E07.Review.SmoothJet.smul, true),
    (`SmoothSupport, `E07.Review.smooth_zero, true),
    (`SmoothSupport, `E07.Review.SmoothJet.product, true),
    (`SmoothSupport, `E07.Review.smooth_representative, true),
    (`SmoothSupport, `E07.Review.product_bound, true),
    (`SmoothDomain, `E07.Review.smooth_domain_bound, true),
    (`BoxTests, `E07.Review.boxSpace, false),
    (`BoxTests, `E07.Review.boxTest, false),
    (`BoxTests, `E07.Review.multiplyCutoff, false),
    (`BoxTests, `E07.Review.multiplyCutoff_eq, true),
    (`BoxTests, `E07.Review.cutoff_recovers, true),
    (`FiniteGlue, `E07.Review.finite_glue, true),
    (`SignedGlue, `E07.Review.signed_glue, true),
    (`SignedGlue, `E07.Review.separate_bounded, true),
    (`CutoffEstimates, `E07.Review.BoxBound, false),
    (`CutoffEstimates, `E07.Review.BoxBound.pull_cutoff, true),
    (`AtlasTransfer, `E07.Review.atlas_bound, true),
    (`SupportedAtlas, `E07.Review.liftCost, false),
    (`SupportedAtlas, `E07.Review.supported_assignment, true),
    (`SupportedLimit, `E07.Review.supported_limit, true),
    (`BorelModes, `E07.Review.borel_coefficient, true),
    (`DensityAction, `E07.Review.densityAction, false),
    (`DensityAction, `E07.Review.densityAction_ae, true),
    (`DensityAction, `E07.Review.densityAction_bound, true),
    (`PartitionBound, `E07.Review.densityMeasure, false),
    (`PartitionBound, `E07.Review.densityMeasure_apply, true),
    (`PartitionBound, `E07.Review.densityMeasure_injective, true),
    (`PartitionBound, `E07.Review.partition_bound, true),
    (`SimplePartition, `E07.Review.simple_partition, true),
    (`VariationNorm, `E07.Review.partitionValues, false),
    (`VariationNorm, `E07.Review.density_partition_lub, true),
    (`VariationNorm, `E07.Review.variation_eq_norm, true),
    (`BorelAssignment, `E07.Review.retainedMode, false),
    (`BorelAssignment, `E07.Review.retainedMode_bound, true),
    (`BorelAssignment, `E07.Review.borel_assignment, true),
    (`BorelReading, `E07.Review.retainedMode_mass, true),
    (`BorelReading, `E07.Review.readSet, false),
    (`BorelReading, `E07.Review.retained_series, true),
    (`MeasuredLift, `E07.Review.measured_lift, true),
    (`Representatives, `E07.Review.sum_representatives, true),
    (`Representatives, `E07.Review.series_representatives, true),
    (`RetainedReading, `E07.Review.retained_reading, true),
    (`PointwiseLift, `E07.Review.lift_identified, true),
    (`MeasureBound, `E07.Review.VariationBound, false),
    (`MeasureBound, `E07.Review.VariationBound.nonneg, true),
    (`MeasureBound, `E07.Review.VariationBound.cell, true),
    (`MeasureBound, `E07.Review.VariationBound.variation, true),
    (`MeasureBound, `E07.Review.sum_cells, true),
    (`ScalarNet, `E07.Review.simple_net, true),
    (`VectorLimit, `E07.Review.vector_limit, true),
    (`VariationLimits, `E07.Review.bound_limit, true),
    (`VariationLimits, `E07.Review.bound_sum, true),
    (`VariationLimits, `E07.Review.measure_sum_apply, true),
    (`SimpleAction, `E07.Review.simpleAction, false),
    (`SimpleAction, `E07.Review.simpleAction_apply, true),
    (`SimpleAction, `E07.Review.sum_fibres, true),
    (`SimpleDiff, `E07.Review.simple_refine, true),
    (`SimpleDiff, `E07.Review.simple_diff, true),
    (`ProductBudget, `E07.Review.VariationBound.refine, true),
    (`ProductBudget, `E07.Review.fibres_disjoint, true),
    (`ProductBudget, `E07.Review.VariationBound.simple, true),
    (`SimpleBound, `E07.Review.VariationBound.simple_dist, true),
    (`SeriesMeasure, `E07.Review.series_measure, true),
    (`Weight, `E07.Review.HasWeight, false),
    (`Weight, `E07.Review.HasWeight.simple, true),
    (`Weight, `E07.Review.HasWeight.unique, true),
    (`SimpleLimit, `E07.Review.simple_limit, true),
    (`WeightExists, `E07.Review.weight_exists, true),
    (`IndicatorWeight, `E07.Review.weight_indicator, true),
    (`ModeBudget, `E07.Review.mode_budget, true),
    (`LeastBudget, `E07.Review.budget, false),
    (`LeastBudget, `E07.Review.VariationBound.budget_le, true),
    (`LeastBudget, `E07.Review.VariationBound.least, true),
    (`LeastBudget, `E07.Review.VariationBound.mono, true),
    (`VectorBox, `E07.Review.VectorBoxBound, false),
    (`VectorBox, `E07.Review.VectorBoxBound.cutoff, true),
    (`WeightedSeries, `E07.Review.WeightedSum, false),
    (`WeightedSeries, `E07.Review.WeightedSum.unique, true),
    (`WeightedSeries, `E07.Review.weighted_sum, true),
    (`VectorAssignment, `E07.Review.vector_assignment, true),
    (`VectorLift, `E07.Review.vector_lift, true)]
  let localNames := [`SummableTests, `AssignmentLimit, `DyadicWeights, `SharpTests, `MultiplierTests, `PeriodicModes, `TorusPartial, `JetDecay, `JetModes, `WindowSeries, `PeriodicAssignment, `SmoothWindow, `JetProduct, `SmoothSupport, `SmoothDomain, `BoxTests, `FiniteGlue, `SignedGlue, `CutoffEstimates, `AtlasTransfer, `SupportedAtlas, `SupportedLimit, `BorelModes, `DensityAction, `PartitionBound, `SimplePartition, `VariationNorm, `BorelAssignment, `BorelReading, `MeasuredLift, `Representatives, `RetainedReading, `PointwiseLift, `MeasureBound, `ScalarNet, `VectorLimit, `VariationLimits, `SimpleAction, `SimpleDiff, `ProductBudget, `SimpleBound, `SeriesMeasure, `Weight, `SimpleLimit, `WeightExists, `IndicatorWeight, `ModeBudget, `LeastBudget, `VectorBox, `WeightedSeries, `VectorAssignment, `VectorLift]
  let mut thms := 0
  let mut defs := 0
  for (expected, n, kind) in wanted do
    let some ci := env.find? n | throwError "missing declaration {n}"
    if kind then
      unless ci.isTheorem do throwError "expected theorem {n}"
      thms := thms + 1
    else
      unless ci.isDefinition do throwError "expected definition {n}"
      defs := defs + 1
    let some idx := env.getModuleIdxFor? n | throwError "missing owner {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == expected do throwError "wrong owner {n}: {m}"
    let (_, state) := ((CollectAxioms.collect n).run env).run {}
    for ax in state.axioms do
      unless ([`propext, `Classical.choice, `Quot.sound] : List Name).contains ax do
        throwError "unexpected axiom {n}: {ax}"
    let label := if kind then "THEOREM" else "DEFINITION"
    IO.println s!"{label}\t{m}\t{n}\t{state.visited.size}\t{state.axioms}"
    for k in state.visited.toList do
      if k == n then continue
      if let some i := env.getModuleIdxFor? k then
        let owner := env.header.moduleNames[i.toNat]!
        if localNames.contains owner then
          IO.println s!"USES\t{n}\t{k}"
    if n == `E07.Review.assigned_limit then
      unless state.visited.contains `E07.Review.assigned_sup do
        throwError "missing dependency E07.Review.assigned_sup"
    if n == `E07.Review.smooth_assignment_limit then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.smooth_assignment then
      unless state.visited.contains `E07.Review.linear_to_assigned do
        throwError "missing dependency E07.Review.linear_to_assigned"
    if n == `E07.Review.multiplier_assignment then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.periodic_assignment then
      unless state.visited.contains `E07.Review.coefficient_partial do
        throwError "missing dependency E07.Review.coefficient_partial"
    if n == `E07.Review.periodic_assignment then
      unless state.visited.contains `UnitAddTorus.hasSum_mFourier_series_of_summable do
        throwError "missing dependency UnitAddTorus.hasSum_mFourier_series_of_summable"
    if n == `E07.Review.periodic_assignment then
      unless state.visited.contains `E07.Review.window_series do
        throwError "missing dependency E07.Review.window_series"
    if n == `E07.Review.periodic_assignment_limit then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.cutoff_recovers do
        throwError "missing dependency E07.Review.cutoff_recovers"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.product_bound do
        throwError "missing dependency E07.Review.product_bound"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.signed_glue do
        throwError "missing dependency E07.Review.signed_glue"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.smooth_representative do
        throwError "missing dependency E07.Review.smooth_representative"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.coefficient_partial do
        throwError "missing dependency E07.Review.coefficient_partial"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.supported_limit then
      unless state.visited.contains `UnitAddTorus.hasSum_mFourier_series_of_summable do
        throwError "missing dependency UnitAddTorus.hasSum_mFourier_series_of_summable"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.retained_reading do
        throwError "missing dependency E07.Review.retained_reading"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.series_representatives do
        throwError "missing dependency E07.Review.series_representatives"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.measured_lift do
        throwError "missing dependency E07.Review.measured_lift"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.partition_bound do
        throwError "missing dependency E07.Review.partition_bound"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.variation_eq_norm do
        throwError "missing dependency E07.Review.variation_eq_norm"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.simple_partition do
        throwError "missing dependency E07.Review.simple_partition"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.borel_assignment do
        throwError "missing dependency E07.Review.borel_assignment"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.borel_coefficient do
        throwError "missing dependency E07.Review.borel_coefficient"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.window_series do
        throwError "missing dependency E07.Review.window_series"
    if n == `E07.Review.lift_identified then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.retained_series then
      unless state.visited.contains `E07.Review.retainedMode_mass do
        throwError "missing dependency E07.Review.retainedMode_mass"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.VectorBoxBound.cutoff do
        throwError "missing dependency E07.Review.VectorBoxBound.cutoff"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.vector_assignment do
        throwError "missing dependency E07.Review.vector_assignment"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.weight_exists do
        throwError "missing dependency E07.Review.weight_exists"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.simple_net do
        throwError "missing dependency E07.Review.simple_net"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.simple_limit do
        throwError "missing dependency E07.Review.simple_limit"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.vector_limit do
        throwError "missing dependency E07.Review.vector_limit"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.series_measure do
        throwError "missing dependency E07.Review.series_measure"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.VariationBound.simple_dist do
        throwError "missing dependency E07.Review.VariationBound.simple_dist"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.jet_envelope do
        throwError "missing dependency E07.Review.jet_envelope"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.borel_coefficient do
        throwError "missing dependency E07.Review.borel_coefficient"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.vector_lift then
      unless state.visited.contains `E07.Review.product_bound do
        throwError "missing dependency E07.Review.product_bound"
    if n == `E07.Review.WeightedSum.unique then
      unless state.visited.contains `E07.Review.HasWeight.unique do
        throwError "missing dependency E07.Review.HasWeight.unique"
    if n == `E07.Review.weight_indicator then
      unless state.visited.contains `E07.Review.HasWeight.simple do
        throwError "missing dependency E07.Review.HasWeight.simple"
  unless thms == 107 && defs == 39 do throwError "incomplete selection"
end Query
