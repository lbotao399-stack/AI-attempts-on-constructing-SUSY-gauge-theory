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
    with tempfile.TemporaryDirectory(prefix="column-twist-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "ColumnTwist")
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
    ("occupied rank", [`ColumnTwist.direct, `ColumnTwist.on_span],
      raw ++ [`WeightTurn.Lift, `NullTwist.charge, `ColumnTwist.rawPair, `ColumnTwist.covariance],
      [`ColumnTwist.rank_index, `ColumnTwist.reference_count, `ColumnTwist.turn_act,
       `ColumnTwist.blade_character, `LatticeLinks.four, `XuGap.OriginalMeasure.axial_index]),
    ("ordered reading", [`ColumnTwist.original_product, `ColumnTwist.original_site,
       `ColumnTwist.full_differs, `ColumnTwist.raw_touch, `ColumnTwist.heat_turn],
      raw ++ [`ColumnTwist.covariance, `WeightTurn.Lift, `NullTwist.exteriorTest],
      [`ColumnTwist.surplus_ne, `ColumnTwist.rotate_contact, `ColumnTwist.mass_sign,
       `PairedWords.contact_reading, `PairedWords.split_order, `OrderedIndex.quarter_site,
       `ColumnTwist.on_support, `LatticeLinks.four]),
    ("flat ket", [`ColumnTwist.line, `ColumnTwist.opposite, `ColumnTwist.balance,
       `ColumnTwist.residual],
      spectral ++ [`ColumnTwist.basisKet, `LatticeLinks.four, `ColumnTwist.start],
      [`ColumnTwist.hit, `ColumnTwist.ket_graph, `ColumnTwist.graph_sq, `ColumnTwist.row_car,
       `ColumnTwist.equal_types, `ColumnTwist.contraction, `ColumnTwist.regular_reverse]),
    ("Wick inverse", [`ColumnTwist.basis_turns, `ColumnTwist.basis_top, `ColumnTwist.flag_ne],
      spectral ++ [`LatticeLinks.four, `ColumnTwist.ket, `WeightTurn.Lift],
      [`ColumnTwist.rotateCut, `ColumnTwist.rotated_word, `ColumnTwist.expansion_phase,
       `ColumnTwist.exchange_partial, `ColumnTwist.derivative_start, `ColumnTwist.compose,
       `ColumnTwist.drop, `ColumnTwist.flag_defect]),
    ("nonempty excess", [`ColumnTwist.difference_exterior, `ColumnTwist.difference_free,
       `ColumnTwist.probe_negative, `ColumnTwist.test_gauge],
      spectral ++ [`LatticeLinks.four, `WeightTurn.sharp, `ColumnTwist.ordered_start],
      [`ColumnTwist.same_plane, `ColumnTwist.factor_two, `ColumnTwist.difference,
       `ColumnTwist.probe_values, `WeightTurn.pair_nz, `LatticeGap.singlet_not_freeNull]),
    ("site", [`ColumnTwist.simultaneous, `ColumnTwist.ordered_vanish],
      raw ++ [`NullTwist.exteriorTest, `NullTwist.charge, `WeightTurn.turnActive,
       `WeightTurn.realizes, `WeightTurn.lowerTest],
      [`ColumnTwist.ordered_start, `ColumnTwist.cover_type, `ColumnTwist.invariant_copies,
       `WeightTurn.exists_lift, `ColumnTwist.label_faithful, `ColumnTwist.label_upper,
       `ColumnTwist.original_site, `LatticeLinks.four])]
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
