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
    with tempfile.TemporaryDirectory(prefix="trace-spin-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "TraceSpin")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let outer := [`LatticeGap.Final, `LatticeGap.final_of_existence, `LatticeGap.Existence,
    `GoT.gapOfTheory, `ChargedWave.finish, `LatticeDag.Action.multiplet_of_half,
    `LatticeDag.Charges.stressTranslates_of_leaves, `LatticeDag.Charges.supercharges_of_leaves,
    `LatticeDag.Sectors.disintegration_of_leaves, `MassScalar.restore, `TraceSpin.forget]
  let old := [`LatticeDag.Action.HalfMultiplet, `LatticeDag.Action.HalfT, `LatticeDag.Charges.ChiralLabelsT,
    `LatticeDag.Action.Supplied.numbers, `LatticeDag.Charges.CurrentVariationsT,
    `LatticeDag.WardLabels.labelAlgebra_of_ward, `Recon.Quarter.J_dim_of_half,
    `LatticeDag.Action.variations_of_half, `LatticeDag.NameList.square_of_half,
    `MassScalar.early_algebra, `MassScalar.LocalT.J_trace, `MassScalar.variations,
    `MassScalar.supplied_variations, `MassScalar.resolved, `MassScalar.no_static]
  let past := [`ChargedWave.WaveData, `ChargedWave.WaveZero, `ChargedWave.WaveOpen,
    `MassScalar.ReducedData, `MassScalar.ReducedOpen, `MassScalar.ReducedZero,
    `MassScalar.on_programme, `ChargedWave.on_programme, `TraceSpin.from_scalar, `TraceSpin.forget]
  let lift := [`TraceSpin.entries, `TraceSpin.weyl, `TraceSpin.raise, `TraceSpin.unique,
    `TraceSpin.projected, `TraceSpin.fixed_sum, `TraceSpin.active, `TraceSpin.primitive,
    `TraceSpin.at_frame, `TraceSpin.highest]
  let field := [`TraceSpin.curl_eq, `TraceSpin.divergence, `TraceSpin.wave,
    `TraceSpin.returning, `TraceSpin.transfer, `TraceSpin.pairing,
    `TraceSpin.annihilates, `TraceSpin.top_fixed]
  let sep := [`TraceSpin.last_point, `TraceSpin.highest_point, `TraceSpin.silent_ordered,
    `TraceSpin.silent_le, `LatticeDag.FieldNodes.null_of_ordered, `LatticeDag.Split.zero_of_open]
  let pre := [`TraceSpin.at_witness, `TraceSpin.implement_at, `ChargeSquare.operator_square,
    `ChargeSquare.label_square, `MassScalar.polarize, `MassScalar.barred, `LatticeDag.WardLabels.mixed]
  let full := lift ++ field ++ sep ++ pre ++ [`TraceSpin.early, `TraceSpin.exact_dot,
    `TraceSpin.silent_top, `TraceSpin.orbit_zero, `TraceSpin.spin_half, `TraceSpin.degree,
    `TraceSpin.reflected_scalar, `TraceSpin.residual_spin, `TraceSpin.trace_of_zero,
    `MassScalar.phi_scalar]
  let consumers := [`TraceSpin.final_of_open_triple, `TraceSpin.final_of_massless_triple,
    `TraceSpin.final_of_open_averaged_triple, `TraceSpin.final_of_massless_averaged_triple]
  let test : List (String × List Name × List Name × List Name) := [
    ("doublet", [`TraceSpin.exact_dot], outer ++ old ++ [`TraceSpin.ThreeT, `MassScalar.LocalT], lift),
    ("conservation", [`TraceSpin.silent_top], outer ++ old ++ [`MassScalar.LocalT], field),
    ("separation", [`TraceSpin.orbit_zero], outer ++ old ++ [`TraceSpin.ThreeT, `MassScalar.LocalT], sep),
    ("algebra", [`TraceSpin.early], outer ++ old ++ [`MassScalar.LocalT], pre),
    ("trace", [`TraceSpin.restore], outer ++ old ++ past, full)]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past, full ++ [`TraceSpin.restore, `MassScalar.restore, `TraceSpin.on_programme,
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
