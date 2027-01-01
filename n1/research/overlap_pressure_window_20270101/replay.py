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
    with tempfile.TemporaryDirectory(prefix="pressure-window-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "PressureWindow")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let gap := [`LatticeGap.Final, `LatticeGap.FinalMassless, `LatticeGap.final_of_existence, `GoT.gapOfTheory]
  let prior := [`NativeStages.final_of_massless_stages, `NativeStages.final_of_massless_averaged_stages,
    `NativeStages.final_of_open_stages, `NativeStages.final_of_open_averaged_stages,
    `ChargedWave.finish, `MagneticVacuum.existence_at, `SparseRunning.existence_at_limit]
  let intervalGap := `LatticeGap.FinalAE :: gap
  let test := [
    ("common pressure weight", [`PressureWindow.uniform_iff, `PressureWindow.fixed_iff],
      intervalGap ++ [`PressureWindow.FullPressure, `SelectedVacua.Carries, `VacuumShare.uniform_twist],
      [`PressureWindow.test_of_floors, `PressureWindow.from_band, `PressureWindow.to_band,
       `PressureWindow.rescale, `PressureWindow.diagonal, `PressureRatio.slow]),
    ("unweighted areas", [`PressureWindow.area_iff, `PressureWindow.full_of_area],
      intervalGap ++ [`VacuumShare.uniform_twist, `PressureWindow.twist_band, `SelectedVacua.Carries],
      [`PressureRatio.uniform_off, `PressureWindow.from_region, `PressureWindow.test_of_area]),
    ("original comparison", [`PressureWindow.full_of_original],
      intervalGap ++ [`SelectedVacua.Carries, `PressureWindow.area_iff],
      [`VacuumShare.uniform_twist, `VacuumShare.late_expense, `PressureWindow.price_bad,
       `PressureWindow.expensive, `PressureWindow.twist_band, `PressureWindow.full_of_twist]),
    ("trajectory extension", [`PressureWindow.extend_family, `PressureWindow.prescribed],
      intervalGap ++ prior ++ [`PressureWindow.FullPressure, `SelectedVacua.cover],
      [`PressureWindow.patch_at, `PressureWindow.patch_off, `PressureWindow.patch_lim,
       `PressureWindow.farther, `SelectedVacua.Constructed.sub]),
    ("exact area", [`PressureWindow.result, `PressureWindow.exact_area],
      intervalGap ++ prior ++ [`LatticeGap.Existence, `PressureRatio.choose_pressure],
      [`PressureWindow.almost, `PressureWindow.closed_area, `PressureWindow.extend_family,
       `SelectedVacua.Constructed.sub]),
    ("four families", [`PressureWindow.interval_of_massless_stages,
       `PressureWindow.interval_of_massless_averaged_stages, `PressureWindow.interval_of_open_stages,
       `PressureWindow.interval_of_open_averaged_stages],
      intervalGap ++ prior ++ [`LatticeGap.Existence, `PressureRatio.choose_pressure],
      [`PressureWindow.result, `PressureRatio.common, `NativeStages.StageZero.supply,
       `NativeStages.StageOpen.supply, `MagneticVacuum.xi_chosen, `LatticeLinks.four,
       `LatticeOpen.AveragedRenorm.renorm]),
    ("almost everywhere", [`PressureWindow.finalAE_of_massless_stages,
       `PressureWindow.finalAE_of_massless_averaged_stages, `PressureWindow.finalAE_of_open_stages,
       `PressureWindow.finalAE_of_open_averaged_stages],
      prior ++ [`LatticeGap.final_of_existence, `LatticeGap.Final, `LatticeGap.FinalMassless],
      [`PressureWindow.RealInterval.finalAE, `SelectedVacua.Constructed.good, `LatticeGap.FinalAE,
       `GoT.gapOfTheory, `PressureWindow.prescribed, `PressureWindow.to_final])]
  for (phase, group, deny, demand) in test do
    for n in group do
      unless roots.contains n do refuse s!"missing root {n}"
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        -- The generated Final._proof_7 supplies the measure class also used by Existence.
        let hit := if b == `LatticeGap.FinalAE || b == `LatticeGap.Final || b == `LatticeGap.FinalMassless || b == `LatticeGap.Existence then n == b else b.isPrefixOf n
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
