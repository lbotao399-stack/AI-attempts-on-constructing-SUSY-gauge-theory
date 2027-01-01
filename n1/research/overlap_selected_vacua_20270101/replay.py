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
    with tempfile.TemporaryDirectory(prefix="selected-vacua-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "SelectedVacua")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let gap := [`LatticeGap.Final, `LatticeGap.FinalMassless, `LatticeGap.final_of_existence, `GoT.gapOfTheory]
  let prior := [`NativeStages.final_of_massless_stages, `NativeStages.final_of_massless_averaged_stages,
    `NativeStages.final_of_open_stages, `NativeStages.final_of_open_averaged_stages,
    `ChargedWave.finish, `MagneticVacuum.existence_at, `SparseRunning.existence_at_limit]
  let test := [
    ("measurable recurrence", [`SelectedVacua.area, `SelectedVacua.balance_support, `SelectedVacua.balance_mean],
      gap ++ [`PressureRatio.choose_pressure, `LatticeGap.Existence],
      [`SelectedVacua.exclude, `SelectedVacua.common_set, `VacuumShare.cross]),
    ("coupling set", [`SelectedVacua.pressure_set, `SelectedVacua.within_budget],
      gap ++ [`PressureRatio.choose_pressure, `SelectedVacua.Family, `NativeStages.StageZero],
      [`SelectedVacua.recurrent_set, `SelectedVacua.area, `PressureRatio.original_sequence,
       `PressureRatio.common, `SelectedVacua.retain_floor]),
    ("specified selection", [`SelectedVacua.at_selection, `SelectedVacua.on_stage, `SelectedVacua.on_massless_stage],
      gap ++ prior ++ [`SelectedVacua.Covered, `PressureRatio.choose_pressure],
      [`SelectedVacua.recorded, `SelectedVacua.square, `SelectedVacua.at_selection,
       `MagneticVacuum.xi_chosen, `SelectedVacua.Family.original, `NativeDelay.Alphabet.transfer,
       `NativeStages.StageOpen.supply, `NativeStages.StageZero.supply, `LatticeLinks.four]),
    ("whole families", [`SelectedVacua.covered_of_massless_stages,
       `SelectedVacua.covered_of_massless_averaged_stages, `SelectedVacua.covered_of_open_stages,
       `SelectedVacua.covered_of_open_averaged_stages],
      gap ++ prior ++ [`LatticeGap.Existence, `PressureRatio.choose_pressure],
      [`SelectedVacua.cover, `SelectedVacua.pressure_set, `SelectedVacua.on_stage,
       `SelectedVacua.on_massless_stage, `LatticeOpen.AveragedRenorm.renorm]),
    ("same vacua", [`SelectedVacua.Carries.axes, `SelectedVacua.Family.all_further, `SelectedVacua.Covered.existence],
      gap ++ prior ++ [`SelectedVacua.cover],
      [`SelectedVacua.stable_iff, `SelectedVacua.Constructed.sub, `SelectedVacua.same_tr, `MagneticVacuum.detect_sub]),
    ("strict mass", [`SelectedVacua.final_massless_of_stages, `SelectedVacua.final_massless_of_averaged_stages],
      prior ++ [`LatticeGap.final_of_existence, `LatticeGap.Final, `SelectedVacua.under_budget],
      [`SelectedVacua.Carries.axes, `SelectedVacua.Constructed.good, `LatticeGap.FinalMassless,
       `GoT.gapOfTheory, `SelectedVacua.covered_of_massless_stages, `SelectedVacua.covered_of_massless_averaged_stages]),
    ("rejections", [`SelectedVacua.under_budget], prior ++ [`SelectedVacua.free_budget],
      [`SelectedVacua.admission, `SelectedVacua.within_budget, `GoT.gapOfTheory])]
  for (phase, group, deny, demand) in test do
    for n in group do
      unless roots.contains n do refuse s!"missing root {n}"
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        -- The generated Final._proof_7 supplies the measure class also used by Existence.
        let hit := if b == `LatticeGap.Final || b == `LatticeGap.FinalMassless || b == `LatticeGap.Existence then n == b else b.isPrefixOf n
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
