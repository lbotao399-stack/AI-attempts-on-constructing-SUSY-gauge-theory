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
    with tempfile.TemporaryDirectory(prefix="wilson-comparison-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "WilsonCompare")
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
    ("segment", [`WilsonCompare.near], spectral,
     [`WilsonCompare.interpolate, `WilsonCompare.correction, `WilsonCompare.Gram.cover,
       `IndexTransport.path]),
    ("transport", [`WilsonCompare.transfer], spectral,
     [`WilsonCompare.natural, `WilsonCompare.intertwine_sum, `WilsonCompare.Iso.index,
      `WilsonCompare.Tight.gram, `WilsonCompare.near]),
    ("colour", [`WilsonCompare.distance], spectral,
     [`WilsonCompare.defect_quadratic, `WilsonCompare.chord_square,
       `WilsonCompare.ad_difference, `WilsonCompare.fund_difference]),
    ("admission", [`WilsonCompare.admitted, `WilsonCompare.seam], spectral,
     [`WilsonCompare.chord_le, `IndexTransport.square_norm,
       `XuGap.ActualU1GaugeAdmissionU01.actual_plaquette_admitted]),
    ("forward", [`WilsonCompare.transfer_shifts], spectral,
     [`WilsonCompare.inc_norm_error, `WilsonCompare.factor, `WilsonCompare.separate,
       `WilsonCompare.left_branch, `WilsonCompare.right_branch, `WilsonCompare.transfer]),
    ("physical", [`WilsonCompare.divided], raw ++ [`IndexTransport.multiple, `IndexTransport.TraceTest],
     [`WilsonCompare.physical, `WilsonCompare.transfer_shifts, `WilsonCompare.seam,
       `IndexTransport.on_support, `IndexTransport.holonomy, `IndexTransport.original])]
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
        (driver / "Check.lean").write_text(code.replace(marker, check + marker))
        (driver / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        (driver / "roots.txt").write_text("".join(n + "\n" for n in sorted(roots)))
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "-j1", "--trust=0", "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)
