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
    with tempfile.TemporaryDirectory(prefix="native-stages-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "NativeStages")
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
    ("tests in isolation", [`NativeStages.robust_zero, `NativeStages.robust_open],
      spectral ++ [`NativeStages.StageData, `IndexRoot.TurnData, `FixedWords.contact_N,
        `NativeWindow.zero_eq, `NativeWindow.zero_exact, `LatticeOpen.Massless],
      [`NativeWindow.needed, `NativeWindow.row_needed, `NativeWindow.positive,
       `NativeWindow.lowerN, `NativeDelay.staircase, `NativeStages.slower]),
    ("transport below one cap", [`NativeStages.transfer_zero, `NativeStages.transfer_open],
      blocked ++ [`IndexRoot.TurnOpen.character, `IndexRoot.TurnZero.character],
      [`NativeStages.robust_zero, `NativeStages.robust_open, `NativeStages.zero_inputs,
       `NativeStages.open_inputs, `NativeStages.StageData.give]),
    ("cutoff and period", [`NativeStages.limitA, `NativeStages.limitP,
       `NativeStages.charged, `NativeStages.calibrated, `NativeStages.same_observations],
      spectral ++ [`NativeWindow.exact_test, `FixedWords.contact_N],
      [`NativeStages.on_A, `NativeStages.on_P, `NativeStages.flux_again, `SparseRunning.raw_iff,
       `NativeWindow.old, `NativeWindow.program]),
    ("full programmes", [`NativeStages.massless_iff, `NativeStages.open_iff],
      blocked ++ past ++ [`NullTwist.exterior_charge, `IndexRoot.TurnOpen.character,
       `IndexRoot.TurnZero.character, `LatticeOpen.AveragedRenorm.renorm],
      [`NativeStages.StageOpen.supply, `NativeStages.StageZero.supply, `NativeStages.StageData.give,
       `NativeStages.measured, `NativeStages.zeroP, `NativeStages.charged, `NativeStages.facts,
       `NativeStages.restrict_open, `NativeStages.restrict_zero, `NativeStages.same_observations,
       `NativeWindow.averaged, `NativeWindow.keep_renorm, `NativeWindow.exact_test, `NativeWindow.zero_exact]),
    ("construction", [`NativeStages.existence_of_massless_stages,
       `NativeStages.existence_of_massless_averaged_stages, `NativeStages.existence_of_open_stages,
       `NativeStages.existence_of_open_averaged_stages],
      [`LatticeGap.Final, `GoT.gapOfTheory, `LatticeGap.final_of_existence],
      [`LatticeGap.Existence, `NativeStages.StageOpen.supply, `NativeStages.StageZero.supply,
       `IndexRoot.TurnOpen.character, `IndexRoot.TurnZero.character, `LatticeLinks.four,
       `LatticeCharacter.existence_of_open_character, `LatticeCharacter.existence_of_massless_character,
       `LatticeCharacter.existence_of_open_averaged_character,
       `LatticeCharacter.existence_of_massless_averaged_character]),
    ("four applications", [`NativeStages.final_of_massless_stages,
       `NativeStages.final_of_massless_averaged_stages, `NativeStages.final_of_open_stages,
       `NativeStages.final_of_open_averaged_stages],
      [`NativeStages.existence_of_open_stages, `NativeStages.existence_of_massless_stages],
      [`NativeStages.StageOpen.supply, `NativeStages.StageZero.supply,
       `IndexRoot.final_of_open_index, `IndexRoot.final_of_massless_index,
       `IndexRoot.final_of_open_averaged_index, `IndexRoot.final_of_massless_averaged_index,
       `LatticeGap.final_of_existence, `GoT.gapOfTheory])]
  for (phase, group, deny, demand) in test do
    for n in group do
      unless roots.contains n do refuse s!"missing root {n}"
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        -- The generated Final._proof_7 supplies the measure class also used by Existence.
        let hit := if b == `LatticeGap.Final then n == b else b.isPrefixOf n
        if hit then refuse s!"forbidden dependency in {phase}: {n}"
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
