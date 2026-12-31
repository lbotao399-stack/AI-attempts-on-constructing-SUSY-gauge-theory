"""Use the repository's empty-kernel verifier with the packet selector of
#2302 (chidafenxiaogui-alt). The additional check examines both the construction and the final implication.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


def pinned_text(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"input changed: {path}")
    return data.decode()


def replay(research, lean, libraries, stage, modules, roots):
    original = pinned_text(research / "gap_of_theory_20261227/Replay.lean",
                           "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9")
    selector = pinned_text(research / "lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in",
                           "b3a5b16c0d18504c9391874d3d29466d6e3741a23fea143c0534c8d42dd58ed8")
    with tempfile.TemporaryDirectory(prefix="trial-shift-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "TrialShift")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let construction := [`TrialShift.existence_of_massless_narrow, `TrialShift.existence_of_open_narrow,
    `TrialShift.existence_of_massless_averaged_narrow, `TrialShift.existence_of_open_averaged_narrow]
  let targets := [`TrialShift.final_of_massless_narrow, `TrialShift.final_of_open_narrow,
    `TrialShift.final_of_massless_averaged_narrow, `TrialShift.final_of_open_averaged_narrow]
  let tests := [`TrialShift.Sparse.separation, `TrialShift.Test.separation, `TrialShift.of_readings,
    `TrialShift.one_walk, `TrialShift.late_stationary, `TrialShift.weak, `TrialShift.of_five]
  for n in construction ++ targets ++ tests do
    unless roots.contains n do refuse s!"missing root {n}"
  let forbidden := [`LatticeDag.BoundsSplit.FilledCells, `LatticeDag.Ordered.FilledCellsO,
    `LatticeDag.Ordered.ContactIsLower, `LatticeDag.Ordered.Contact,
    `LatticeDag.BoundsSplit.Leaves, `LatticeDag.Ordered.Leaves, `LatticeDag.SmallLattice,
    `LatticeOpen.CommonLeaves, `LatticeOpen.OpenLeaves, `LatticeOpen.MasslessLeaves,
    `ChargeSquare.Remaining, `ChargeSquare.OpenRest, `ChargeSquare.ZeroRest,
    `LatticeDag.Energy.EnergyGrowth, `LatticeDag.Energy.Model.Good,
    `Recon.ScalarEstimates, `SlopeSelection.seven_of_eight, `FixedWords.Remaining, `FixedWords.OpenRest,
    `FixedWords.ZeroRest, `PeriodicTests.Remaining, `PeriodicTests.OpenRest, `PeriodicTests.ZeroRest,
    `LatticeDag.Xi.TwistedPair, `LatticeGap.Programme.XiNonzero, `LatticeDag.Xi.pairLower_of_leaves,
    `LatticeDag.Xi.rulesP, `LatticeDag.Xi.periodicFunctional_of_leaves, `LatticeDag.Xi.xi_of_lower,
    `LatticeGap.existence_with, `LatticeDag.Split.PeriodicEstimate, `LatticeDag.Split.periodicBound, `SlopeSelection.Seven,
    `SlopeSelection.choose_lattice, `Recon.ScalarShift, `LatticeDag.Energy.SmallBoxes,
    `FirstPeriod.of_first, `FirstPeriod.six_of_seven, `FirstPeriod.Six, `FirstPeriod.choose_six,
    `LatticeDag.Energy.CouplingRate, `LatticeDag.Energy.Formulas, `LatticeDag.Energy.partitionSize,
    `LatticeDag.Energy.PartitionBound, `SlopeSelection.Facts, `SlopeSelection.selection,
    `RealSlopes.of_first, `RealSlopes.of_six, `RealSlopes.separation, `RealSlopes.choose_five,
    `RealSlopes.Five, `RealSlopes.model_data, `LatticeDag.Energy.CouplingShift,
    `TrialShift.Sparse, `TrialShift.Test]
  let vacuum := [`MagneticVacuum.vacuum_pos, `MagneticVacuum.reference_pos, `MagneticVacuum.anti_cycle,
    `MagneticVacuum.common_kernel, `MagneticVacuum.kinetic_unit, `MagneticVacuum.flat_overlap_unit,
    `MagneticVacuum.vacuum_ne_of_unit]
  let select := [`TrialShift.Narrow, `TrialShift.point_strip, `TrialShift.move_point, `FirstPeriod.PointFloor, `FirstPeriod.priced_of_point,
    `FirstPeriod.simultaneous, `TrialShift.ready, `TrialShift.live_shift, `FirstPeriod.anchor_eventual,
    `FirstPeriod.anchor_step, `FirstPeriod.anchor_valid, `FirstPeriod.rows,
    `FirstPeriod.restore, `FirstPeriod.original_at, `LatticeDag.Energy.PartitionSize,
    `RealSlopes.RealData, `RealSlopes.real_selection, `TrialShift.choose, `TrialShift.late_choice,
    `RealSlopes.secant, `RealSlopes.rat_deriv, `RealSlopes.actual_limits,
    `RealSlopes.real_common, `RealSlopes.real_extract, `RealSlopes.real_small_limits,
    `RealSlopes.physical_smooth, `RealSlopes.original_smooth, `RealSlopes.real_mean,
    `LatticeGap.CouplingFamily.rate, `LatticeDag.Energy.zA_real, `LatticeDag.Energy.zP_real]
  let built := vacuum ++ select ++ [`MagneticVacuum.magnetic_tests, `MagneticVacuum.Signal,
    `MagneticVacuum.empty, `MagneticVacuum.rules, `MagneticVacuum.functional, `MagneticVacuum.Detect,
    `MagneticVacuum.selection, `MagneticVacuum.detect_sub, `MagneticVacuum.xi_chosen, `MagneticVacuum.existence_at,
    `PeriodicTests.Pointwise, `PeriodicTests.converges_tests, `PeriodicTests.two_orders,
    `FixedWords.window_limits_open, `FixedWords.each_filling, `FixedWords.spin_square,
    `ChargeSquare.original, `MagneticVacuum.on_programme]
  for (phase, group, deny, demand) in [
      ("choice", [`TrialShift.choose], forbidden ++ [`LatticeGap.Programme, `MagneticVacuum.Signal,
        `LatticeGap.Existence, `GoT.gapOfTheory], vacuum ++ select),
      ("separation", [`TrialShift.Sparse.separation], [`TrialShift.choose, `RealSlopes.choose_five],
        [`TrialShift.Sparse.keep, `TrialShift.Sparse.transfer, `TrialShift.Sparse.exclusive,
         `TrialShift.Sparse.maps, `LatticeGap.CouplingFamily.rate]),
      ("supplier", [`TrialShift.of_readings, `TrialShift.one_walk, `TrialShift.late_stationary,
                    `TrialShift.weak, `TrialShift.from_schedule],
        [`TrialShift.choose, `RealSlopes.choose_five, `SlopeSelection.selection, `LatticeDag.Energy.CouplingShift],
        [`TrialShift.predict, `TrialShift.bracket, `TrialShift.accumulated, `TrialShift.along,
         `TrialShift.residual_rate, `TrialShift.native_bound, `FittedCoupling.correction_point,
         `FittedCoupling.correction_line, `XuGap.ActualStationaryTrialHistory948.actual_delta_step,
         `XuGap.ActualU03FitBounds948.actual_lip]),
      ("construction", construction, forbidden ++ [`GoT.gapOfTheory, `LatticeGap.final_of_existence], built),
      ("final", targets, forbidden, `LatticeGap.final_of_existence :: built)] do
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        if b.isPrefixOf n then refuse s!"forbidden dependency in {phase}: {n}"
    for n in demand do
      unless used.contains n do refuse s!"missing dependency in {phase}: {n}"
    IO.println s!"{phase} dependency check passed, {used.size} constants"
"""
        (driver / "Check.lean").write_text(code.replace(marker, check + marker))
        (driver / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        (driver / "roots.txt").write_text("".join(n + "\n" for n in sorted(roots)))
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "-j1", "--trust=0", "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)
