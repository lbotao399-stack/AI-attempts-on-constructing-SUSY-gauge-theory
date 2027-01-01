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
    with tempfile.TemporaryDirectory(prefix="tests-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "PeriodicTests")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let construction := [`PeriodicTests.existence_of_massless_seven, `PeriodicTests.existence_of_open_seven,
    `PeriodicTests.existence_of_massless_averaged_seven, `PeriodicTests.existence_of_open_averaged_seven]
  let targets := [`PeriodicTests.final_of_massless_seven, `PeriodicTests.final_of_open_seven,
    `PeriodicTests.final_of_massless_averaged_seven, `PeriodicTests.final_of_open_averaged_seven]
  let tests := [`PeriodicTests.pointwise_of_upper, `PeriodicTests.countable_test]
  for n in construction ++ targets ++ tests do
    unless roots.contains n do refuse s!"missing root {n}"
  let forbidden := [`LatticeDag.BoundsSplit.FilledCells, `LatticeDag.Ordered.FilledCellsO,
    `LatticeDag.Ordered.ContactIsLower, `LatticeDag.Ordered.Contact,
    `LatticeDag.BoundsSplit.Leaves, `LatticeDag.Ordered.Leaves, `LatticeDag.SmallLattice,
    `LatticeOpen.CommonLeaves, `LatticeOpen.OpenLeaves, `LatticeOpen.MasslessLeaves,
    `ChargeSquare.Remaining, `ChargeSquare.OpenRest, `ChargeSquare.ZeroRest,
    `LatticeDag.Energy.EnergyGrowth, `LatticeDag.Energy.Model.Good,
    `Recon.ScalarEstimates, `SlopeSelection.seven_of_eight, `FixedWords.Remaining, `FixedWords.OpenRest,
    `FixedWords.ZeroRest, `LatticeDag.Split.PeriodicEstimate, `LatticeDag.Split.periodicBound]
  let built := [`PeriodicTests.magnetic_tests, `PeriodicTests.Pointwise, `PeriodicTests.corr_continuous,
    `PeriodicTests.on_box, `PeriodicTests.outer_box, `PeriodicTests.closure_bound, `PeriodicTests.center_box,
    `PeriodicTests.inner_bound, `PeriodicTests.two_orders, `PeriodicTests.shift_tests,
    `PeriodicTests.converges_tests, `FixedWords.window_shift, `FixedWords.window_limits_open,
    `FixedWords.selection, `FixedWords.each_filling, `FixedWords.spin_square,
    `ChargeSquare.original, `SlopeSelection.choose_lattice, `LatticeGap.existence_with]
  for (phase, group, deny, demand) in [
      ("testing", tests, forbidden, [`PeriodicTests.three_bounds, `PeriodicTests.normalize,
        `PeriodicTests.three_tests, `PeriodicTests.span_labels, `PeriodicTests.divide]),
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
