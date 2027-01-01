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
    with tempfile.TemporaryDirectory(prefix="weight-turn-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "WeightTurn")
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
    ("homogeneous quotient", [`WeightTurn.simultaneous, `WeightTurn.free_iff],
      spectral ++ [`LatticeLinks.four, `NullTwist.charge, `WeightTurn.Priced],
      [`WeightTurn.actual, `WeightTurn.isolate, `WeightTurn.gauge_dim,
       `WeightTurn.free_block, `WeightTurn.free, `WeightTurn.part_part, `WeightTurn.parts]),
    ("bare map", [`WeightTurn.exists_lift, `WeightTurn.bare_covariant, `WeightTurn.bare_aligned],
      noEnd ++ [`LatticeLinks.four, `NullTwist.charge, `WeightTurn.turnActive, `WeightTurn.Priced],
      [`WeightTurn.equivariant, `WeightTurn.diagonal_piece, `WeightTurn.price, `WeightTurn.insertion_apply]),
    ("lower blocks", [`WeightTurn.extracts, `WeightTurn.lower_price, `WeightTurn.rejected_sum,
       `WeightTurn.discrepancy_low],
      spectral ++ [`NullTwist.charge, `LatticeLinks.four, `WeightTurn.sharp],
      [`WeightTurn.four_raw, `WeightTurn.four_labels, `WeightTurn.grade,
       `WeightTurn.wrong_phase, `WeightTurn.wrong_coeff, `WeightTurn.disparity,
       `WeightTurn.lower_dim, `WeightTurn.mean_full, `WeightTurn.rejected_part]),
    ("counterexample", [`WeightTurn.sharp, `WeightTurn.new_at_eight],
      noEnd ++ [`LatticeLinks.four, `NullTwist.charge, `NullTwist.strict_exterior],
      [`WeightTurn.face_value, `WeightTurn.freeLine, `WeightTurn.visible, `WeightTurn.change,
       `WeightTurn.fixed_functional, `WeightTurn.obstruction, `WeightTurn.leading_fixed]),
    ("active rows", [`WeightTurn.active_exterior, `WeightTurn.one_map, `WeightTurn.exterior_iff],
      noEnd ++ [`LatticeLinks.four, `NullTwist.charge],
      [`WeightTurn.realizes.priced, `WeightTurn.active_drop, `WeightTurn.glued_mirror,
       `WeightTurn.promote, `WeightTurn.combine_pure, `WeightTurn.exists_lift,
       `WeightTurn.glued_turn, `WeightTurn.realized_difference]),
    ("selection", [`WeightTurn.relative, `WeightTurn.charge],
      noEnd ++ [`NullTwist.exteriorTest, `WeightTurn.turnActive, `WeightTurn.bound],
      [`WeightTurn.active_iff, `WeightTurn.active_drop, `WeightTurn.zero_tail,
       `NullTwist.tails_le, `NullTwist.charge, `NullTwist.stable_radical, `LatticeLinks.four])]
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
