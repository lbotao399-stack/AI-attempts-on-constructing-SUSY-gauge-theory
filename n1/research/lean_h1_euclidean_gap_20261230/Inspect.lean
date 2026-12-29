import Lean
import OptimalMass
import StrongBoundary
import Spacetime
import ContinuumProbe

/-! Read-only client. Run after the proof modules have been compiled. -/
open Lean
namespace Query

def sameBinders : Expr → Expr → Option Nat
  | .forallE _ d b i, .forallE _ d' b' i' =>
    if i == i' && d == d' then
      (sameBinders b b').map fun n => if i.isExplicit then n+1 else n
    else none
  | .forallE .., _ => none
  | _, .forallE .. => none
  | _, _ => some 0

#eval show CoreM Unit from do
  let env ← getEnv
  let wanted : List (Name × Name × Bool) := [
    (`BufferGap, `XuGap.JointSpectrum.buffer_ground, true),
    (`BufferGap, `XuGap.JointSpectrum.undo_ground, true),
    (`BufferGap, `XuGap.JointSpectrum.buffer_of_flat_cut, true),
    (`BufferGap, `XuGap.JointSpectrum.flat_cut_of_buffer, true),
    (`BufferGap, `XuGap.JointSpectrum.gap_iff_buffer, true),
    (`BufferGap, `XuGap.JointSpectrum.buffer_iterates, true),
    (`SectorDecay, `XuGap.JointSpectrum.connected_bound, true),
    (`SectorDecay, `XuGap.MultipletChart.gap_and_euclidean_decay, true),
    (`BandRead, `XuGap.JointSpectrum.diagonal_square, true),
    (`BandRead, `XuGap.JointSpectrum.band_read, true),
    (`DenseDecay, `XuGap.JointSpectrum.denseRead, false),
    (`DenseDecay, `XuGap.JointSpectrum.equal_on_readings, true),
    (`DenseDecay, `XuGap.JointSpectrum.flat_of_denseRead, true),
    (`DenseDecay, `XuGap.JointSpectrum.denseRead_of_flat, true),
    (`DenseDecay, `XuGap.JointSpectrum.gap_iff_denseRead, true),
    (`WordGap, `XuGap.ContinuumSector.wordDecay, false),
    (`WordGap, `XuGap.ContinuumSector.word_read, true),
    (`WordGap, `XuGap.ContinuumSector.flat_of_wordDecay, true),
    (`WordGap, `XuGap.ContinuumSector.word_iff_gap, true),
    (`WordGap, `XuGap.ContinuumSector.mass_of_wordDecay, true),
    (`ExactRate, `XuGap.JointSpectrum.ae_jointSupport, true),
    (`ExactRate, `XuGap.JointSpectrum.flat_below_mass, true),
    (`ExactRate, `XuGap.ContinuumSector.word_iff_mass, true),
    (`ExactStep, `XuGap.ContinuumSector.word_iff_step, true),
    (`ExactStep, `XuGap.MultipletChart.word_readout_from_continuum, true),
    (`EdgeSymbol, `XuGap.edgeMultiplier, false),
    (`EdgeSymbol, `XuGap.edgeLevel, false),
    (`EdgeSymbol, `XuGap.edgeMultiplier_le, true),
    (`EdgeSymbol, `XuGap.edge_powers_bounded, true),
    (`EdgeSymbol, `XuGap.edgeLevel_bounded, true),
    (`EdgeSymbol, `XuGap.edge_pointwise, true),
    (`EdgeSymbol, `XuGap.JointSpectrum.edge_read_power, true),
    (`EdgeSymbol, `XuGap.JointSpectrum.edge_read_limit, true),
    (`Endpoint, `XuGap.JointSpectrum.read_on_support, true),
    (`Endpoint, `XuGap.JointSpectrum.edgeMultiplier_eq, true),
    (`Endpoint, `XuGap.JointSpectrum.edgeLevel_eq, true),
    (`Endpoint, `XuGap.JointSpectrum.edge_limit, true),
    (`EdgeReading, `XuGap.JointSpectrum.edgeReading, false),
    (`EdgeReading, `XuGap.JointSpectrum.edgeReading_square, true),
    (`EdgeReading, `XuGap.JointSpectrum.edgeReading_limit, true),
    (`EdgeReading, `XuGap.JointSpectrum.edgeReading_inf, true),
    (`WordEdge, `XuGap.ContinuumSector.wordEdge, false),
    (`WordEdge, `XuGap.ContinuumSector.wordEdge_eq, true),
    (`WordEdge, `XuGap.ContinuumSector.wordEdge_limit, true),
    (`WordEdge, `XuGap.ContinuumSector.closed_edge_iff, true),
    (`BoostFibres, `XuGap.three_boosts, true),
    (`BoostFibres, `XuGap.three_contractions, true),
    (`OrbitTriple, `XuGap.close_triple, true),
    (`NoEnergyAtom, `XuGap.LorentzAction.no_positive_energy, true),
    (`ClosedThreshold, `XuGap.LorentzAction.energy_level_null, true),
    (`ClosedThreshold, `XuGap.LorentzAction.flat_at_mass, true),
    (`ClosedThreshold, `XuGap.LorentzAction.strong_at_mass, true),
    (`ClosedThreshold, `XuGap.ContinuumSector.word_iff_flat, true),
    (`ClosedThreshold, `XuGap.ContinuumSector.word_iff_limit, true),
    (`ClosedThreshold, `XuGap.ContinuumSector.step_iff_closed, true),
    (`OptimalMass, `XuGap.ContinuumSector.admissible_rates, true),
    (`OptimalMass, `XuGap.ContinuumSector.optimal_mass, true),
    (`NullRapidity, `XuGap.rapidity_null, true),
    (`NullFubini, `XuGap.select_positive_parameter, true),
    (`OrbitNull, `XuGap.JointSpectrum.event_zero, true),
    (`OrbitNull, `XuGap.LorentzAction.event_orbit, true),
    (`EnergyDensity, `XuGap.measurable_boost_energy, true),
    (`EnergyDensity, `XuGap.LorentzAction.energy_null, true),
    (`EnergyDensity, `XuGap.JointSpectrum.energyPart, false),
    (`EnergyDensity, `XuGap.JointSpectrum.energy_finite, true),
    (`EnergyDensity, `XuGap.LorentzAction.energy_ac, true),
    (`PhaseDecay, `XuGap.phase_decay, true),
    (`TimeMarginal, `XuGap.JointSpectrum.time_integral, true),
    (`TimePolarization, `XuGap.mixed_decay, true),
    (`TimeClustering, `XuGap.LorentzAction.time_mixing, true),
    (`TimeClustering, `XuGap.ContinuumSector.real_time_cluster, true),
    (`TimeClustering, `XuGap.ContinuumSector.word_cluster, true),
    (`StrongBoundary, `XuGap.JointSpectrum.translation_distance, true),
    (`StrongBoundary, `XuGap.JointSpectrum.time_strong_iff, true),
    (`LineAxis, `XuGap.spatial_perpendicular, true),
    (`LineAxis, `XuGap.line_axis, true),
    (`ShiftNull, `XuGap.rapidity_root_null, true),
    (`ShiftNull, `XuGap.rapidity_shift_null, true),
    (`LineFrequency, `XuGap.lineFrequency, false),
    (`LineFrequency, `XuGap.frequency_cont, true),
    (`LineFrequency, `XuGap.frequency_boost, true),
    (`LineFrequency, `XuGap.boost_line_null, true),
    (`LineFrequency, `XuGap.lifted_boost_measurable, true),
    (`NullEvent, `XuGap.select_positive_event, true),
    (`LineDensity, `XuGap.JointSpectrum.linePart, false),
    (`LineDensity, `XuGap.JointSpectrum.line_finite, true),
    (`LineDensity, `XuGap.LorentzAction.line_ac, true),
    (`LineMarginal, `XuGap.line_wave, true),
    (`LineMarginal, `XuGap.JointSpectrum.line_integral, true),
    (`LineClustering, `XuGap.LorentzAction.line_mixing, true),
    (`LineClustering, `XuGap.ContinuumSector.line_cluster, true),
    (`LineClustering, `XuGap.ContinuumSector.line_words, true),
    (`UniformParameter, `XuGap.uniform_parameter, true),
    (`BoostChain, `XuGap.boost_product, true),
    (`BoostChain, `XuGap.rapidity_one, true),
    (`BoostChain, `XuGap.boost_continuous, true),
    (`UniformOrbit, `XuGap.JointSpectrum.entry_dist, true),
    (`UniformOrbit, `XuGap.LorentzAction.countable_approx, true),
    (`BoostEntries, `XuGap.LorentzAction.uniform_boost, true),
    (`Drift, `XuGap.drift, false),
    (`Drift, `XuGap.drift_nonzero, true),
    (`Drift, `XuGap.boost_displacement, true),
    (`Drift, `XuGap.drift_limit, true),
    (`BoostShift, `XuGap.JointSpectrum.entry_zero, true),
    (`BoostShift, `XuGap.LorentzAction.drift_vanish, true),
    (`Fading, `XuGap.JointSpectrum.fading, false),
    (`Fading, `XuGap.JointSpectrum.fading_closed, true),
    (`Trajectory, `XuGap.LorentzAction.mixing_path, true),
    (`Directions, `XuGap.escaping_directions, true),
    (`Spacetime, `XuGap.LorentzAction.spacetime_mixing, true),
    (`Spacetime, `XuGap.JointSpectrum.strong_path_iff, true),
    (`Spacetime, `XuGap.ContinuumSector.spacetime_cluster, true),
    (`Spacetime, `XuGap.ContinuumSector.spacetime_words, true),
    (`GenericProbe, `XuGap.dense_off_kernel, true),
    (`GenericProbe, `XuGap.JointSpectrum.bottomProbes, false),
    (`GenericProbe, `XuGap.JointSpectrum.bottom_dense, true),
    (`LogConvex, `XuGap.iter_logConvex, true),
    (`LogConvex, `XuGap.iter_pos, true),
    (`LogConvex, `XuGap.JointSpectrum.reduced_symm, true),
    (`IterRatio, `XuGap.iterRatio, false),
    (`IterRatio, `XuGap.iterRatio_le, true),
    (`IterRatio, `XuGap.iterRatio_mono, true),
    (`IterRatio, `XuGap.iterRatio_bound, true),
    (`SingleBound, `XuGap.JointSpectrum.single_bound, true),
    (`SingleBound, `XuGap.JointSpectrum.bound_from_ratio, true),
    (`SingleBound, `XuGap.JointSpectrum.single_rate, true),
    (`ReadRatio, `XuGap.JointSpectrum.evenReading, false),
    (`ReadRatio, `XuGap.JointSpectrum.readRatio, false),
    (`ReadRatio, `XuGap.JointSpectrum.readRatio_eq, true),
    (`ReadRatio, `XuGap.JointSpectrum.ratio_monotone, true),
    (`ReadRatio, `XuGap.JointSpectrum.reading_pos, true),
    (`ProbeLimit, `XuGap.JointSpectrum.probe_active, true),
    (`ProbeLimit, `XuGap.JointSpectrum.probe_norm_limit, true),
    (`ProbeLimit, `XuGap.JointSpectrum.probe_ratio_limit, true),
    (`EffectiveMass, `XuGap.JointSpectrum.effectiveMass, false),
    (`EffectiveMass, `XuGap.JointSpectrum.ratio_pos, true),
    (`EffectiveMass, `XuGap.JointSpectrum.mass_antitone, true),
    (`EffectiveMass, `XuGap.JointSpectrum.mass_limit, true),
    (`EffectiveMass, `XuGap.JointSpectrum.mass_upper, true),
    (`EffectiveMass, `XuGap.JointSpectrum.mass_gap_iff, true),
    (`StrictFinite, `XuGap.JointSpectrum.edgeReading_step, true),
    (`StrictFinite, `XuGap.JointSpectrum.strict_finite_mass, true),
    (`ProbeRate, `XuGap.ContinuumSector.one_probe_iff, true),
    (`ProbeRate, `XuGap.ContinuumSector.one_probe_mass_iff, true),
    (`ProbeOutput, `XuGap.ContinuumSector.probeOutput, false),
    (`ProbeOutput, `XuGap.ContinuumSector.probe_output, true),
    (`ContinuumProbe, `XuGap.MultipletChart.probe_from_continuum, true)]
  let localNames := [`BufferGap, `SectorDecay, `BandRead, `DenseDecay, `WordGap, `ExactRate, `ExactStep, `EdgeSymbol, `Endpoint, `EdgeReading, `WordEdge, `BoostFibres, `OrbitTriple, `NoEnergyAtom, `ClosedThreshold, `OptimalMass, `NullRapidity, `NullFubini, `OrbitNull, `EnergyDensity, `PhaseDecay, `TimeMarginal, `TimePolarization, `TimeClustering, `StrongBoundary, `LineAxis, `ShiftNull, `LineFrequency, `NullEvent, `LineDensity, `LineMarginal, `LineClustering, `UniformParameter, `BoostChain, `UniformOrbit, `BoostEntries, `Drift, `BoostShift, `Fading, `Trajectory, `Directions, `Spacetime, `GenericProbe, `LogConvex, `IterRatio, `SingleBound, `ReadRatio, `ProbeLimit, `EffectiveMass, `StrictFinite, `ProbeRate, `ProbeOutput, `ContinuumProbe]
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
        if localNames.contains owner || k == `XuGap.MultipletChart.gap_from_continuum then
          IO.println s!"USES\t{n}\t{k}"
    if n == `XuGap.MultipletChart.gap_and_euclidean_decay then
      unless state.visited.contains `XuGap.MultipletChart.gap_from_continuum do
        throwError "missing dependency XuGap.MultipletChart.gap_from_continuum"
    if n == `XuGap.MultipletChart.word_readout_from_continuum then
      unless state.visited.contains `XuGap.MultipletChart.gap_from_continuum do
        throwError "missing dependency XuGap.MultipletChart.gap_from_continuum"
    if n == `XuGap.MultipletChart.word_readout_from_continuum then
      unless state.visited.contains `XuGap.ContinuumSector.word_iff_mass do
        throwError "missing dependency XuGap.ContinuumSector.word_iff_mass"
    if n == `XuGap.ContinuumSector.word_iff_mass then
      unless state.visited.contains `XuGap.JointSpectrum.band_read do
        throwError "missing dependency XuGap.JointSpectrum.band_read"
    if n == `XuGap.ContinuumSector.word_iff_mass then
      unless state.visited.contains `XuGap.ContinuumFields.word_dense do
        throwError "missing dependency XuGap.ContinuumFields.word_dense"
    if n == `XuGap.ContinuumSector.optimal_mass then
      unless state.visited.contains `XuGap.LorentzAction.no_positive_energy do
        throwError "missing dependency XuGap.LorentzAction.no_positive_energy"
    if n == `XuGap.ContinuumSector.optimal_mass then
      unless state.visited.contains `XuGap.JointSpectrum.strong do
        throwError "missing dependency XuGap.JointSpectrum.strong"
    if n == `XuGap.ContinuumSector.word_iff_limit then
      unless state.visited.contains `XuGap.ContinuumSector.closed_edge_iff do
        throwError "missing dependency XuGap.ContinuumSector.closed_edge_iff"
    if n == `XuGap.ContinuumSector.word_iff_limit then
      unless state.visited.contains `XuGap.LorentzAction.no_positive_energy do
        throwError "missing dependency XuGap.LorentzAction.no_positive_energy"
    if n == `XuGap.LorentzAction.no_positive_energy then
      unless state.visited.contains `XuGap.three_boosts do
        throwError "missing dependency XuGap.three_boosts"
    if n == `XuGap.LorentzAction.no_positive_energy then
      unless state.visited.contains `XuGap.close_triple do
        throwError "missing dependency XuGap.close_triple"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `XuGap.LorentzAction.energy_ac do
        throwError "missing dependency XuGap.LorentzAction.energy_ac"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `XuGap.rapidity_null do
        throwError "missing dependency XuGap.rapidity_null"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `XuGap.select_positive_parameter do
        throwError "missing dependency XuGap.select_positive_parameter"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `XuGap.LorentzAction.event_orbit do
        throwError "missing dependency XuGap.LorentzAction.event_orbit"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `Real.tendsto_integral_exp_smul_cocompact do
        throwError "missing dependency Real.tendsto_integral_exp_smul_cocompact"
    if n == `XuGap.ContinuumSector.word_cluster then
      unless state.visited.contains `XuGap.mixed_decay do
        throwError "missing dependency XuGap.mixed_decay"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.LorentzAction.mixing_path do
        throwError "missing dependency XuGap.LorentzAction.mixing_path"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.LorentzAction.line_ac do
        throwError "missing dependency XuGap.LorentzAction.line_ac"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.LorentzAction.line_mixing do
        throwError "missing dependency XuGap.LorentzAction.line_mixing"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.boost_line_null do
        throwError "missing dependency XuGap.boost_line_null"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.rapidity_shift_null do
        throwError "missing dependency XuGap.rapidity_shift_null"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.select_positive_event do
        throwError "missing dependency XuGap.select_positive_event"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.uniform_parameter do
        throwError "missing dependency XuGap.uniform_parameter"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.boost_product do
        throwError "missing dependency XuGap.boost_product"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.LorentzAction.uniform_boost do
        throwError "missing dependency XuGap.LorentzAction.uniform_boost"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.drift_limit do
        throwError "missing dependency XuGap.drift_limit"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.JointSpectrum.fading_closed do
        throwError "missing dependency XuGap.JointSpectrum.fading_closed"
    if n == `XuGap.ContinuumSector.spacetime_words then
      unless state.visited.contains `XuGap.escaping_directions do
        throwError "missing dependency XuGap.escaping_directions"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.MultipletChart.gap_from_continuum do
        throwError "missing dependency XuGap.MultipletChart.gap_from_continuum"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.ContinuumSector.optimal_mass do
        throwError "missing dependency XuGap.ContinuumSector.optimal_mass"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.JointSpectrum.bottom_dense do
        throwError "missing dependency XuGap.JointSpectrum.bottom_dense"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.JointSpectrum.single_bound do
        throwError "missing dependency XuGap.JointSpectrum.single_bound"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.JointSpectrum.strict_finite_mass do
        throwError "missing dependency XuGap.JointSpectrum.strict_finite_mass"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.JointSpectrum.mass_limit do
        throwError "missing dependency XuGap.JointSpectrum.mass_limit"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.JointSpectrum.probe_ratio_limit do
        throwError "missing dependency XuGap.JointSpectrum.probe_ratio_limit"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.iter_logConvex do
        throwError "missing dependency XuGap.iter_logConvex"
    if n == `XuGap.MultipletChart.probe_from_continuum then
      unless state.visited.contains `XuGap.LorentzAction.no_positive_energy do
        throwError "missing dependency XuGap.LorentzAction.no_positive_energy"
    if n == `XuGap.ContinuumSector.one_probe_mass_iff then
      unless state.visited.contains `XuGap.JointSpectrum.single_rate do
        throwError "missing dependency XuGap.JointSpectrum.single_rate"
  unless thms == 130 && defs == 17 do throwError "incomplete selection"
  let some old := env.find? `XuGap.MultipletChart.gap_from_continuum | throwError "old"
  for n in [`XuGap.MultipletChart.gap_and_euclidean_decay,
      `XuGap.MultipletChart.word_readout_from_continuum,
      `XuGap.MultipletChart.probe_from_continuum] do
    let some result := env.find? n | throwError "new"
    unless sameBinders old.type result.type == some 20 do throwError "binder mismatch {n}"
    IO.println s!"TELESCOPE\tidentical\t20\t{n}"
end Query
