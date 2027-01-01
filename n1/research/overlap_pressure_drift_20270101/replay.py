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
    with tempfile.TemporaryDirectory(prefix="pressure-drift-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "PressureDrift")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let gap := [`LatticeGap.Final, `LatticeGap.FinalMassless, `LatticeGap.final_of_existence, `GoT.gapOfTheory]
  let prior := [`NativeStages.final_of_massless_stages, `NativeStages.final_of_massless_averaged_stages,
    `NativeStages.final_of_open_stages, `NativeStages.final_of_open_averaged_stages,
    `ChargedWave.finish, `MagneticVacuum.existence_at, `SparseRunning.existence_at_limit]
  let intervalGap := `LatticeGap.FinalAE :: gap
  let before := intervalGap ++ prior ++ [`LatticeGap.Existence,
    `PressureRatio.choose_pressure, `SlopeSelection.clipped_vanishes, `PressureWindow.result,
    `SelectedVacua.cover, `SelectedVacua.select_set, `MagneticVacuum.xi_chosen]
  let test := [
    ("guarded slope", [`PressureDrift.control],
      before ++ [`PressureWindow.FullPressure, `PressureRatio.prepare, `SignedPressure.from_five, `PressureRatio.negative],
      [`PressureDrift.local_sign, `PressureDrift.at_point, `PressureDrift.energy_cap, `PressureDrift.secant_rate,
        `PressureDrift.guard_pair, `PressureDrift.off, `PressureDrift.loss_zero, `SlopeSelection.interval_bound]),
    ("original trials", [`PressureDrift.from_trials],
      before ++ [`PressureDrift.control, `PressureDrift.edge, `PressureWindow.FullPressure],
      [`PressureDrift.inside_shift, `PressureDrift.sample_lower, `TrialShift.predict, `TrialShift.of_pair]),
    ("positive to full area", [`PressureDrift.counted],
      before ++ [`PressureWindow.FullPressure, `PressureDrift.from_trials,
        `SignedPressure.from_five, `VacuumShare.uniform_twist],
      [`PressureDrift.control, `PressureDrift.iterate, `PressureDrift.one_return, `PressureDrift.box_change,
        `PressureDrift.reach, `PressureDrift.fill, `PressureRatio.prepare]),
    ("fixed trial comparison", [`PressureDrift.trial_full],
      before ++ [`SignedPressure.from_five, `VacuumShare.uniform_twist, `PressureDrift.edge],
      [`PressureDrift.counted, `PressureDrift.trial_count, `PressureDrift.from_trials, `PressureWindow.full_of_area]),
    ("four families", [`PressureDrift.interval_of_massless_stages,
       `PressureDrift.interval_of_massless_averaged_stages, `PressureDrift.interval_of_open_stages,
       `PressureDrift.interval_of_open_averaged_stages],
      intervalGap ++ prior ++ [`LatticeGap.Existence, `PressureRatio.choose_pressure],
      [`PressureDrift.trial_full, `PressureWindow.result, `PressureRatio.common, `NativeStages.StageZero.supply,
       `NativeStages.StageOpen.supply, `MagneticVacuum.xi_chosen, `LatticeLinks.four,
       `LatticeOpen.AveragedRenorm.renorm]),
    ("almost everywhere", [`PressureDrift.finalAE_of_massless_stages,
       `PressureDrift.finalAE_of_massless_averaged_stages, `PressureDrift.finalAE_of_open_stages,
       `PressureDrift.finalAE_of_open_averaged_stages],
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
