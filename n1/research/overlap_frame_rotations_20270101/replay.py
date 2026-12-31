"""Use the repository's empty-kernel verifier with the packet selector of
#2302 (chidafenxiaogui-alt). Test the order of proof before replaying the union.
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
    with tempfile.TemporaryDirectory(prefix="frame-rotations-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "FrameRotations")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let outer := [`LatticeGap.Final, `LatticeGap.final_of_existence, `LatticeGap.Existence,
    `GoT.gapOfTheory, `ChargedWave.finish, `LatticeDag.Action.multiplet_of_half,
    `LatticeDag.Charges.stressTranslates_of_leaves, `LatticeDag.Charges.supercharges_of_leaves,
    `LatticeDag.Sectors.disintegration_of_leaves, `MassScalar.restore, `TraceSpin.restore, `TraceSpin.forget, `AxialCurrent.forget]
  let past := [`FrameRotations.of_native, `FrameRotations.replace_frame,
    `FrameRotations.exact_tested, `FrameRotations.staged, `FrameRotations.zero_iff,
    `ChiralAlignment.measured, `ChiralAlignment.readings_of_two,
    `ChiralAlignment.restore_readings, `ChiralAlignment.from_source,
    `AxialCurrent.from_triple, `MassScalar.on_programme, `TraceSpin.on_programme]
  let blocked := outer ++ [`FrameRotations.previous, `ChiralAlignment.on_programme,
    `ChiralAlignment.previous, `ChiralAlignment.CalibratedOpen, `AxialCurrent.on_programme,
    `LatticeDag.Action.HalfMultiplet, `AxialCurrent.restore, `ChargedWave.Pair]
  let physical := [`LatticeDag.RingSplit.Frame.Free3, `LatticeDag.RingSplit.Frame.Shell,
    `LatticeDag.RingSplit.Frame.Sizes, `LatticeDag.RingSplit.ShortDistanceFrame,
    `ChargeSquare.rotation_part, `FrameRotations.Component, `FrameRotations.Later,
    `FrameRotations.calibration]
  let early := blocked ++ physical ++ [`AxialCurrent.early, `AxialCurrent.before_first,
    `LatticeDag.Charges.ChargeActionT, `LatticeDag.Charges.ChargeSpinT,
    `ChargeSquare.operator_square, `ChiralAlignment.Input, `FrameRotations.Window]
  let average := [`FrameRotations.quadrature, `FrameRotations.commute, `FrameRotations.intertwine,
    `FrameRotations.improves, `FrameRotations.equivalent, `FrameRotations.late]
  let rotations := average ++ [`FrameRotations.two_columns, `FrameRotations.two,
    `FrameRotations.phase_injective, `FrameRotations.polynomial, `FrameRotations.free_pol]
  let theory := rotations ++ [`FrameRotations.before_square, `FrameRotations.approximate,
    `FrameRotations.square, `AxialCurrent.early, `ChargeSquare.operator_square,
    `LatticeDag.WardLabels.chargeSpin_of_ward]
  let single := [`FrameRotations.exchange_label, `FrameRotations.exchange_free,
    `FrameRotations.exchange_alg, `FrameRotations.opposite, `FrameRotations.Component.range,
    `FrameRotations.Component.move, `FrameRotations.Window.free, `FrameRotations.factor]
  let bridge := theory ++ single ++ [`FrameRotations.prior, `FrameRotations.from_stage,
    `FrameRotations.single, `FrameRotations.restore_frame]
  let consumers := [`FrameRotations.final_of_open_staged, `FrameRotations.final_of_massless_staged,
    `FrameRotations.final_of_open_averaged_staged, `FrameRotations.final_of_massless_averaged_staged]
  let test : List (String × List Name × List Name × List Name) := [
    ("moving", [`FrameRotations.from_moving], early ++
      [`FrameRotations.free_pol, `FrameRotations.two_columns, `FrameRotations.Euclidean],
      average ++ [`FrameRotations.moving, `FrameRotations.same]),
    ("euclidean", [`FrameRotations.before_square], early ++
      [`LatticeDag.RingSplit.Frame, `FrameRotations.Limit, `FrameRotations.of_equivalence],
      rotations ++ [`FrameRotations.read_at, `FrameRotations.approximate]),
    ("minimal", [`FrameRotations.one_fails], early ++ [`FrameRotations.equivalent],
      [`FrameRotations.noncommuting, `FrameRotations.constant_iff, `FrameRotations.two_columns]),
    ("tower", [`FrameRotations.coherent], early,
      rotations ++ [`FrameRotations.compatible, `FrameRotations.continue_iso,
        `FrameRotations.retract, `FrameRotations.permanent]),
    ("all_clauses", [`FrameRotations.canonical], blocked ++ [`FrameRotations.Component],
      [`FrameRotations.coherent, `FrameRotations.Near.sizes, `FrameRotations.Near.shell,
        `FrameRotations.Near.variations, `FrameRotations.same_of_two]),
    ("calibration", [`FrameRotations.relative], blocked ++
      [`FrameRotations.before_square, `FrameRotations.Window, `LatticeDag.Charges.ChargeActionT],
      [`ChiralAlignment.right_exact, `FrameRotations.read_value, `FrameRotations.calibration]),
    ("opposite", [`FrameRotations.opposite], blocked ++ [`FrameRotations.Window.free],
      [`FrameRotations.Component.move, `FrameRotations.undo_free, `FrameRotations.undo_label]),
    ("square", [`FrameRotations.square], blocked ++ physical ++
      [`ChiralAlignment.Input, `FrameRotations.restore_frame], theory),
    ("prior", [`FrameRotations.prior], blocked ++ physical, theory),
    ("restore", [`FrameRotations.from_stage], blocked ++ [`ChargeSquare.rotation_part,
      `FrameRotations.staged, `ChiralAlignment.supply], bridge),
    ("smooth", [`FrameRotations.all_points], outer ++ [`FrameRotations.prior, `AxialCurrent.early],
      [`LatticeDag.Construct.points_unique, `FrameRotations.distinct_image]),
    ("zero", [`FrameRotations.zero_iff], outer ++ [`ChiralAlignment.on_programme],
      bridge ++ [`FrameRotations.previous, `FrameRotations.of_native, `FrameRotations.replace_frame])]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past, bridge ++ [`FrameRotations.all_points, `FrameRotations.restore_at,
        `FrameRotations.previous, `FrameRotations.on_programme, `ChiralAlignment.criterion,
        `ChiralAlignment.on_programme, `AxialCurrent.restore, `TraceSpin.restore, `MassScalar.restore,
        `AxialCurrent.on_programme, `ChargedWave.finish, `LatticeGap.final_of_existence])) do
    for n in group do
      unless roots.contains n do refuse s!"missing root {n}"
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
