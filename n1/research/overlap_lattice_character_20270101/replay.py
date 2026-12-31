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
    with tempfile.TemporaryDirectory(prefix="lattice-character-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "LatticeCharacter")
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
  let spin := [`LatticeCharacter.Curve.rigid, `LatticeCharacter.twist_curve, `LatticeCharacter.twist_norm,
    `LatticeCharacter.generate, `LatticeCharacter.label_of_states, `LatticeCharacter.two_shears,
    `LatticeCharacter.internal]
  let labels := [`LatticeCharacter.lQuarter_four, `LatticeCharacter.lQuarter_dim,
    `LatticeCharacter.plus_name, `LatticeCharacter.reflection, `LatticeCharacter.low_odd,
    `LatticeCharacter.invert_current, `LatticeCharacter.read_current, `LatticeCharacter.read_mirror]
  let finite := [`LatticeCharacter.square, `LatticeDag.OneMap.corrA_cyclic,
    `LatticeCharacter.roll, `LatticeCharacter.exact_else]
  let projected := finite ++ [`LatticeCharacter.resolve, `LatticeCharacter.eigen,
    `LatticeCharacter.seeds_span, `LatticeCharacter.one_slot, `LatticeCharacter.extend_difference,
    `LatticeCharacter.necessary, `LatticeCharacter.invariant_iff]
  let ordered := projected ++ [`LatticeCharacter.near_ordered, `LatticeCharacter.invariant_ordered,
    `FixedWords.many_N, `LatticeDag.Ordered.near_mean, `LatticeDag.Ordered.atZero_eq]
  let character := spin ++ labels ++ [`LatticeCharacter.descended, `LatticeCharacter.quarter_rotation,
    `LatticeCharacter.is_charge]
  let data := character ++ ordered ++ [`LatticeCharacter.charge_at, `LatticeCharacter.all_points,
    `LatticeDag.Energy.vacuumEnergyZero_of_leaves, `LatticeCharacter.CharacterData.measuredLaw,
    `LatticeCharacter.CharacterData.chargeTwo]
  let consumers := [`LatticeCharacter.final_of_open_character, `LatticeCharacter.final_of_massless_character,
    `LatticeCharacter.final_of_open_averaged_character, `LatticeCharacter.final_of_massless_averaged_character]
  let test := [
    ("raw", [`LatticeCharacter.lQuarter_dim, `LatticeCharacter.lQuarter_four,
      `LatticeCharacter.reflection, `LatticeCharacter.square], inside,
      [`LatticeCharacter.rawQuarter_zero, `LatticeCharacter.rawQuarter_dim,
       `LatticeCharacter.raw_reflection, `LatticeCharacter.raw_square]),
    ("clover", [`LatticeCharacter.mirrored_J, `LatticeCharacter.mirrored_plus],
      inside ++ [`LatticeCharacter.Invariant],
      [`LatticeCharacter.clover, `LatticeCharacter.plus_name, `LatticeCharacter.reflection]),
    ("spin", [`LatticeCharacter.internal], inside ++ [`LatticeCharacter.Invariant,
      `LatticeCharacter.lQuarter, `LatticeDag.RingSplit.IsCharge, `LatticeGap.Programme], spin),
    ("current", [`LatticeCharacter.read_current], inside ++ [`LatticeCharacter.mirrored_J,
      `LatticeCharacter.clover, `LatticeCharacter.internal],
      [`LatticeCharacter.invert_current, `LatticeCharacter.low_odd, `LatticeCharacter.odd_lift]),
    ("descent", [`LatticeCharacter.quarter_rotation], inside ++ [`LatticeDag.RingSplit.IsCharge],
      spin ++ [`LatticeCharacter.descended, `LatticeCharacter.reflection]),
    ("finite", [`LatticeCharacter.exact_else], inside ++ [`LatticeCharacter.ChargeTwo,
      `LatticeCharacter.Invariant, `LatticeGap.Programme], finite),
    ("projected", [`LatticeCharacter.invariant_iff], inside ++ [`LatticeCharacter.is_charge,
      `LatticeCharacter.internal, `LatticeCharacter.near_ordered], projected),
    ("ordered", [`LatticeCharacter.invariant_ordered], inside ++ [`LatticeCharacter.is_charge,
      `LatticeCharacter.internal], ordered),
    ("character", [`LatticeCharacter.is_charge], inside ++ [`LatticeCharacter.mirrored_J,
      `LatticeCharacter.clover, `LatticeCharacter.ChargeTwo], character),
    ("selected", [`LatticeCharacter.charge_at], blocked ++ past, data),
    ("nonempty", [`LatticeCharacter.realizations], blocked ++ [`LatticeCharacter.charge_at,
      `LatticeCharacter.invariant_ordered], [`LatticeCharacter.all_points, `LatticeCharacter.assemble]),
    ("reverse", [`LatticeCharacter.zero_iff], outer ++ [`FrameRotations.on_programme],
      data ++ [`LatticeCharacter.recover, `LatticeCharacter.previous, `LatticeCharacter.realizations])]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past, data ++ [`LatticeCharacter.previous, `LatticeCharacter.on_programme,
        `FrameRotations.from_stage, `FrameRotations.on_programme, `ChiralAlignment.criterion,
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
