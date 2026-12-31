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
    with tempfile.TemporaryDirectory(prefix="odd-vacuum-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "OddVacuum")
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
  let localOnly := noEnd ++ [`OrderedIndex.Escape, `OrderedIndex.OnSupport,
    `OrderedIndex.Relative, `OddVacuum.Priced, `OddVacuum.Fast]
  let test := [
    ("support", [`OddVacuum.local_support, `OddVacuum.at_every, `OddVacuum.almost], localOnly,
     [`OddVacuum.same_count, `OddVacuum.mode_rank, `OddVacuum.first_weight,
      `OddVacuum.raise_two, `SeaDisk.selection, `SeaDisk.order_zero, `SeaDisk.order_ae]),
    ("words", [`OddVacuum.observable_iff, `OddVacuum.response, `OddVacuum.witness], localOnly,
     [`OrderedIndex.detect, `OrderedIndex.window, `OddVacuum.exact_probe, `OddVacuum.literal,
      `OddVacuum.twist_pairs, `OddVacuum.choose_list, `OddVacuum.local_visible]),
    ("power", [`OddVacuum.joint, `OddVacuum.integrated], localOnly,
     [`OddVacuum.axis_stride, `OddVacuum.optimized, `OddVacuum.even_field, `OddVacuum.at_radius,
      `OddVacuum.normalized, `OddVacuum.weight_cancel, `BoundaryWords.sharp_env, `SeaDisk.coeff_absolute]),
    ("uniform", [`OddVacuum.uniform_iff, `OddVacuum.swift_iff], localOnly,
     [`OddVacuum.literal, `OddVacuum.volume_growth, `OddVacuum.upper, `OddVacuum.integrated]),
    ("silence", [`OddVacuum.escape_iff, `OddVacuum.exact_supply], noEnd ++ [`OrderedIndex.OnSupport],
     [`OddVacuum.at_every, `OddVacuum.almost, `OrderedIndex.Relative.of_escape]),
    ("signed", [`OddVacuum.signed, `OddVacuum.signed_aligned, `OddVacuum.uniform_supply],
     noEnd ++ [`OrderedIndex.Escape, `OrderedIndex.OnSupport, `OddVacuum.Silent],
     [`OrderedIndex.Relative.matched, `OrderedIndex.observed_cost, `OrderedIndex.finite_test,
      `OddVacuum.cutoff, `OddVacuum.integrated, `OddVacuum.of_uniform, `OrderedIndex.relative_iff])]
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
