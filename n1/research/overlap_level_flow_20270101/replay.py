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


def replay(research, lean, libraries, stage, modules, roots, *, application=False):
    original = pinned_text(research / "gap_of_theory_20261227/Replay.lean",
                           "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9")
    selector = pinned_text(research / "lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in",
                           "b3a5b16c0d18504c9391874d3d29466d6e3741a23fea143c0534c8d42dd58ed8")
    with tempfile.TemporaryDirectory(prefix="level-flow-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "LevelFlow")
        if application:
            code = code.replace("load path `Joint", "load path `LevelRoot.Apply")
            code = code.replace("m.getRoot == `LevelFlow", "m.getRoot == `LevelRoot")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let outer := [`LatticeGap.Final, `LatticeGap.final_of_existence, `LatticeGap.Existence,
    `GoT.gapOfTheory, `ChargedWave.finish, `LatticeDag.Action.multiplet_of_half,
    `LatticeDag.Charges.stressTranslates_of_leaves, `LatticeDag.Charges.supercharges_of_leaves,
    `LatticeDag.Sectors.disintegration_of_leaves, `MassScalar.restore, `TraceSpin.restore, `TraceSpin.forget, `AxialCurrent.forget]
  let past := [`FrameRotations.of_native, `FrameRotations.replace_frame, `FrameRotations.zero_iff,
    `ChiralAlignment.measured, `ChiralAlignment.restore_readings, `LatticeCharacter.recover,
    `LatticeCharacter.programme_iff, `LatticeCharacter.zero_iff, `LatticeCharacter.character_iff,
    `LatticeCharacter.Witness]
  let blocked := outer ++ [`FrameRotations.on_programme, `FrameRotations.previous,
    `FrameRotations.restore_at, `FrameRotations.from_stage, `LatticeCharacter.previous,
    `ChiralAlignment.on_programme, `ChiralAlignment.criterion, `ChiralAlignment.restore_readings,
    `ChiralAlignment.supply, `LatticeDag.RingSplit.exists_charge, `AxialCurrent.restore,
    `LatticeDag.Action.HalfMultiplet, `LatticeDag.Action.multiplet_of_half]
  let energy := [`LatticeDag.Energy.vacuumEnergyZero_of_leaves, `ChiralAlignment.Input,
    `LatticeCharacter.CharacterData, `FrameRotations.StagedData, `LatticeCharacter.charge_at]
  let inside := blocked ++ energy ++ [`GoT.SYM, `LatticeDag.RingSplit.LatticeCharge]
  let noEnd := inside ++ past ++ [`OrderedIndex.restore_open, `OrderedIndex.restore_zero,
    `LatticeCharacter.all_points, `OrderedIndex.IndexData, `OrderedIndex.IndexOpen, `OrderedIndex.IndexZero]
  let raw := noEnd ++ [`OrderedIndex.Escape, `OrderedIndex.OnSupport, `OrderedIndex.Relative,
    `OrderedIndex.Late, `OrderedIndex.Matched, `OrderedIndex.divisible, `OrderedIndex.of_support]
  let spectral := raw ++ [`XuGap.OriginalMeasure.axial_index, `XuGap.OriginalMeasure.indexValue,
    `XuGap.OriginalMeasure.modeCount, `IndexTransport.TraceTest]
  let test := [
    ("matrix", [`LevelFlow.six, `LevelFlow.forward_supported, `LevelFlow.forward_turn,
       `LevelFlow.recover, `LevelFlow.cut, `LevelFlow.true_scale],
      spectral ++ [`LevelFlow.Five, `WeightTurn.Lift, `LevelFlow.Chart],
      [`LevelFlow.triangular, `LevelFlow.spin_edge, `ReadingFit.Tests.matrices,
       `LevelFlow.reflected, `LevelFlow.backward_forward, `LevelFlow.inv_append]),
    ("inverse estimate", [`LevelFlow.Five.cost, `LevelFlow.Five.success],
      spectral ++ [`ReadingFit.Tests.symmetry, `LevelFlow.Start, `LevelFlow.Chart],
      [`ReadingFit.Tests.success, `LevelFlow.left_factor, `LevelFlow.Five.whole_row,
       `LevelFlow.Five.inverse, `LevelFlow.units_norm]),
    ("physical basis", [`LevelFlow.Supplied.exterior, `LevelFlow.Chart.filtered, `LevelFlow.Chart.continue_iff],
      spectral ++ [`LatticeLinks.four, `NullTwist.exterior_charge, `NullTwist.charge,
       `WeightTurn.realizes, `LevelFlow.applied, `LevelFlow.Five, `IndexRoot],
      [`ReadingFit.Tests.eight, `LevelFlow.Start.insert_turn, `LevelFlow.emit_degree, `LevelFlow.spin_edge,
       `LevelFlow.Chart.identify, `LevelFlow.recording, `LevelFlow.fixed_iff, `LevelFlow.exact_span,
       `WeightTurn.by_weight, `NullTwist.kernel_turn]),
    ("application", [`LevelFlow.applied], outer ++ [`IndexRoot, `LatticeCharacter.recover],
      [`LevelFlow.Supplied.exterior, `NullTwist.exterior_charge, `LatticeLinks.four])]
  for (phase, group, deny, demand) in test do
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
        if application:
            check = """  let supplied ← closure s.info [`LevelRoot.FlowData.register]
  for x in [`LevelRoot.FlowData.columns, `LevelFlow.Supplied.exterior, `LevelFlow.Chart.identify,
            `ReadingFit.Tests.eight, `NullTwist.kernel_turn] do
    unless supplied.contains x do refuse s!"missing in registration {x}"
  for x in [`LatticeGap.Final, `IndexRoot.TurnData.turn, `NullTwist.exterior_charge,
            `LatticeLinks.four, `LatticeCharacter.charge_at] do
    if supplied.contains x then refuse s!"unexpected in registration {x}"
  IO.println s!"consumer registration {supplied.size}"
  let checks := [(`LevelRoot.final_of_open_flow, `IndexRoot.final_of_open_index),
    (`LevelRoot.final_of_massless_flow, `IndexRoot.final_of_massless_index),
    (`LevelRoot.final_of_open_averaged_flow, `IndexRoot.final_of_open_averaged_index),
    (`LevelRoot.final_of_massless_averaged_flow, `IndexRoot.final_of_massless_averaged_index)]
  for (n, input) in checks do
    unless roots.contains n do refuse s!"missing consumer {n}"
    let q ← closure s.info [n]
    for x in [input, `LatticeGap.Final, `LevelRoot.FlowData.register, `LevelFlow.Supplied.exterior,
      `IndexRoot.TurnData.turn, `NullTwist.exterior_charge, `LatticeLinks.four] do
      unless q.contains x do refuse s!"consumer {n} lacks {x}"
    IO.println s!"{n} {q.size}"
"""
        (driver / "Check.lean").write_text(code.replace(marker, check + marker))
        (driver / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        (driver / "roots.txt").write_text("".join(n + "\n" for n in sorted(roots)))
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "-j1", "--trust=0", "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)
