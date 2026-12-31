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
    with tempfile.TemporaryDirectory(prefix="axial-current-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "AxialCurrent")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let outer := [`LatticeGap.Final, `LatticeGap.final_of_existence, `LatticeGap.Existence,
    `GoT.gapOfTheory, `ChargedWave.finish, `LatticeDag.Action.multiplet_of_half,
    `LatticeDag.Charges.stressTranslates_of_leaves, `LatticeDag.Charges.supercharges_of_leaves,
    `LatticeDag.Sectors.disintegration_of_leaves, `MassScalar.restore, `TraceSpin.restore, `TraceSpin.forget, `AxialCurrent.forget]
  let old := [`LatticeDag.Action.HalfMultiplet, `LatticeDag.Action.HalfT, `LatticeDag.Charges.ChiralLabelsT,
    `LatticeDag.Action.Supplied.numbers, `LatticeDag.Charges.CurrentVariationsT,
    `LatticeDag.WardLabels.labelAlgebra_of_ward, `Recon.Quarter.J_dim_of_half,
    `LatticeDag.Action.variations_of_half, `LatticeDag.NameList.square_of_half,
    `MassScalar.early_algebra, `MassScalar.LocalT.J_trace, `MassScalar.variations,
    `MassScalar.supplied_variations, `MassScalar.resolved, `MassScalar.no_static, `TraceSpin.ThreeT.δR, `TraceSpin.at_witness, `TraceSpin.early,
    `TraceSpin.degree, `TraceSpin.spin_half, `TraceSpin.trace_of_zero, `TraceSpin.silent_top,
    `MassScalar.stationary, `LatticeDag.Action.HalfT.R_vector, `LatticeDag.Action.HalfT.φ_scalar]
  let past := [`ChargedWave.WaveData, `ChargedWave.WaveZero, `ChargedWave.WaveOpen,
    `MassScalar.ReducedData, `MassScalar.ReducedOpen, `MassScalar.ReducedZero,
    `MassScalar.on_programme, `ChargedWave.on_programme, `TraceSpin.from_scalar, `TraceSpin.forget,
    `TraceSpin.TripleData, `TraceSpin.TripleOpen, `TraceSpin.TripleZero, `TraceSpin.on_programme,
    `AxialCurrent.from_triple, `AxialCurrent.forget]
  let before := [`AxialCurrent.at_dotted, `LatticeDag.WardLabels.mixed, `TraceSpin.implement_at,
    `ChargeSquare.operator_square, `ChargeSquare.label_square, `MassScalar.polarize, `MassScalar.barred]
  let tensor := [`AxialCurrent.recover, `AxialCurrent.difference, `AxialCurrent.scalar_axial,
    `AxialCurrent.rotate_axial, `AxialCurrent.mix_defect, `AxialCurrent.killed, `TraceSpin.transfer]
  let highest := [`AxialCurrent.polarize, `AxialCurrent.diagonal, `AxialCurrent.b_column,
    `AxialCurrent.annihilate, `AxialCurrent.weight_zero, `AxialCurrent.expand, `AxialCurrent.active]
  let signal := [`AxialCurrent.moves, `SparseRunning.successive, `SparseRunning.high_iff,
    `AxialCurrent.stationary_euler, `AxialCurrent.stationary_slope, `AxialCurrent.ray]
  let full := before ++ tensor ++ highest ++ signal ++ [`AxialCurrent.before_first,
    `AxialCurrent.plane_moves, `AxialCurrent.physical_active, `AxialCurrent.scale_pos,
    `AxialCurrent.closed_top, `AxialCurrent.answer_spin, `AxialCurrent.mirrored,
    `AxialCurrent.first_law, `AxialCurrent.rem_spin, `AxialCurrent.proportional,
    `AxialCurrent.recover_first, `TraceSpin.at_frame, `TraceSpin.orbit_zero,
    `TraceSpin.reflected_scalar, `MassScalar.phi_scalar, `AxialCurrent.early, `ChargeSquare.spin_from_rotations]
  let consumers := [`AxialCurrent.final_of_open_dotted, `AxialCurrent.final_of_massless_dotted,
    `AxialCurrent.final_of_open_averaged_dotted, `AxialCurrent.final_of_massless_averaged_dotted]
  let pre := outer ++ old ++ past
  let initial := pre ++ [`TraceSpin.ThreeT, `MassScalar.LocalT]
  let noFrame := [`LatticeDag.RingSplit.ShortDistanceFrame, `LatticeDag.RingSplit.Frame.Free3,
    `ChargeSquare.frame_matches, `ChargeSquare.rotation_part, `AxialCurrent.TwoT]
  let early := before ++ [`AxialCurrent.before_first, `ChargeSquare.spin_from_rotations, `ChargeSquare.torus_part]
  let test : List (String × List Name × List Name × List Name) := [
    ("algebra", [`AxialCurrent.before_first], initial ++ noFrame, before),
    ("early", [`AxialCurrent.early], initial ++ noFrame, early),
    ("previous", [`AxialCurrent.square_of_three], outer ++ past ++ noFrame,
      early ++ [`TraceSpin.degree, `AxialCurrent.early]),
    ("transport", [`AxialCurrent.answer_spin], initial, tensor),
    ("highest", [`AxialCurrent.top_zero], initial, highest),
    ("measured", [`AxialCurrent.plane_moves], initial ++ [`SparseRunning.raw_iff], signal),
    ("columns", [`AxialCurrent.original], outer ++ past ++ [`TraceSpin.degree, `AxialCurrent.restore],
      [`LatticeSymm.current_dim, `LatticeSymm.current_law, `AxialCurrent.low_of_names]),
    ("axial", [`AxialCurrent.restore], pre, full)]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past, full ++ [`AxialCurrent.restore, `TraceSpin.restore,
        `MassScalar.restore, `AxialCurrent.on_programme, `ChargedWave.finish, `LatticeGap.final_of_existence])) do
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
