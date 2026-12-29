import Lean
import ExactStep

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
    (`ExactStep, `XuGap.MultipletChart.word_readout_from_continuum, true)]
  let localNames := [`BufferGap, `SectorDecay, `BandRead, `DenseDecay, `WordGap, `ExactRate, `ExactStep]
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
  unless thms == 23 && defs == 2 do throwError "incomplete selection"
  let some old := env.find? `XuGap.MultipletChart.gap_from_continuum | throwError "old"
  for n in [`XuGap.MultipletChart.gap_and_euclidean_decay,
      `XuGap.MultipletChart.word_readout_from_continuum] do
    let some result := env.find? n | throwError "new"
    unless sameBinders old.type result.type == some 20 do throwError "binder mismatch {n}"
    IO.println s!"TELESCOPE\tidentical\t20\t{n}"
end Query
