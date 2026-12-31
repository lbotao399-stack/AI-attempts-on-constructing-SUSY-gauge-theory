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
    with tempfile.TemporaryDirectory(prefix="mass-scalar-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "MassScalar")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let outer := [`LatticeGap.Final, `LatticeGap.final_of_existence, `LatticeGap.Existence,
    `GoT.gapOfTheory, `ChargedWave.finish, `LatticeDag.Action.multiplet_of_half,
    `LatticeDag.Charges.stressTranslates_of_leaves, `LatticeDag.Charges.supercharges_of_leaves,
    `LocalStress.Seed, `LocalStress.stress_from_one, `MassScalar.restrict]
  let old := [`LatticeDag.Action.HalfMultiplet, `LatticeDag.Action.HalfT, `LatticeDag.Charges.ChiralLabelsT,
    `LatticeDag.WardLabels.labelAlgebra_of_ward, `Recon.Quarter.J_dim_of_half,
    `LatticeDag.Action.variations_of_half, `LatticeDag.NameList.square_of_half,
    `LatticeDag.NameList.square_mirror]
  let raw := [`MassScalar.form_table, `MassScalar.skew_plane, `MassScalar.congruence,
    `MassScalar.spin_form, `MassScalar.quarter_pair, `MassScalar.plus_fixed,
    `MassScalar.plus_name, `MassScalar.read_action, `MassScalar.three_lifts]
  let early := [`MassScalar.polarize, `MassScalar.barred, `MassScalar.supplied_variations,
    `MassScalar.variations, `MassScalar.level_even, `MassScalar.label_even, `MassScalar.odd_part,
    `ChargeSquare.implement, `ChargeSquare.all_square, `ChargeSquare.translations]
  let translate := [`MassScalar.odd_local, `MassScalar.profiles, `MassScalar.curl_boundary,
    `MassScalar.local_density, `MassScalar.left_side, `MassScalar.right_side]
  let action := [`MassScalar.killed_bar, `MassScalar.killed, `MassScalar.adjoint_defect,
    `MassScalar.cancel_spin, `MassScalar.transport, `MassScalar.resolved]
  let full := early ++ translate ++ raw ++ action ++ [`MassScalar.spin_of_reduced,
    `MassScalar.current_dimension, `MassScalar.early_algebra, `MassScalar.stationary,
    `MassScalar.phi_scalar, `MassScalar.no_static, `MassScalar.stationary_field, `MassScalar.translates,
    `LatticeDag.Sectors.disintegration_of_leaves, `LatticeDag.FieldNodes.rank_dim]
  let past := [`ChargedWave.WaveData, `ChargedWave.WaveZero, `ChargedWave.WaveOpen,
    `ChargedWave.on_programme, `MassScalar.from_wave, `MassScalar.restrict]
  let consumers := [`MassScalar.final_of_open_reduced, `MassScalar.final_of_massless_reduced,
    `MassScalar.final_of_open_averaged_reduced, `MassScalar.final_of_massless_averaged_reduced]
  let test : List (String × List Name × List Name × List Name) := [
    ("scalar", [`MassScalar.phi_scalar], outer ++ old ++ [`MassScalar.LocalT], raw),
    ("algebra", [`MassScalar.early_algebra], outer.erase `LatticeDag.Charges.supercharges_of_leaves ++ old,
      early ++ [`LatticeDag.Charges.supercharges_of_leaves]),
    ("stress", [`MassScalar.translates], outer ++ old, translate),
    ("defect", [`MassScalar.stationary], outer ++ old, action),
    ("restore", [`MassScalar.restore], (outer.erase `LatticeDag.Charges.supercharges_of_leaves) ++ past, full)]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past, full ++ [`MassScalar.restore, `MassScalar.on_programme,
        `ChargedWave.finish, `LatticeGap.final_of_existence])) do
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
