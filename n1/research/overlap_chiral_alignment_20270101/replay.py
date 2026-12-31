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
    with tempfile.TemporaryDirectory(prefix="chiral-alignment-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "ChiralAlignment")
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
  let cut := outer ++ old ++ past ++ [`TraceSpin.ThreeT, `MassScalar.LocalT, `AxialCurrent.restore,
    `AxialCurrent.on_programme, `AxialCurrent.DottedData, `AxialCurrent.DottedOpen, `AxialCurrent.DottedZero]
  let prior := cut ++ [`AxialCurrent.early, `AxialCurrent.plane_moves, `AxialCurrent.TwoT,
    `AxialCurrent.TwoMultiplet, `AxialCurrent.DottedLaw, `LatticeDag.WardLabels.StressWard,
    `LatticeDag.RingSplit.ShortDistanceFrame, `ChargedWave.Pair, `ChiralAlignment.Input]
  let beforeWave := prior ++ [`LatticeDag.RingSplit.Frame.Free3, `ChargeSquare.rotation_part,
    `MassScalar.phi_scalar, `ChiralAlignment.Orientation, `ChiralAlignment.History]
  let raw := [`ChiralAlignment.raw_columns, `ChiralAlignment.literal_pair, `ChiralAlignment.normalize,
    `ChiralAlignment.coefficients, `ChiralAlignment.sources, `ChiralAlignment.reflected_raw]
  let transport := raw ++ [`ChiralAlignment.base_exact, `ChiralAlignment.transfer, `ChiralAlignment.gain,
    `ChiralAlignment.unit_pair, `ChiralAlignment.compare_full, `ChiralAlignment.stable,
    `ChiralAlignment.uniform, `ChiralAlignment.of_menu, `ChiralAlignment.transported,
    `ChiralAlignment.test_arrival, `ChiralAlignment.of_window, `ChiralAlignment.phase]
  let observe := [`ChiralAlignment.device, `ChiralAlignment.Probe.limit, `ChiralAlignment.full_word,
    `ChiralAlignment.Probe.detect, `ChiralAlignment.fixed_reading]
  let inputs := observe ++ [`ChiralAlignment.obstruction, `ChiralAlignment.line,
    `ChiralAlignment.no_slope, `ChiralAlignment.positive_scalar, `ChargeSquare.spin_from_rotations]
  let tests := [`ChiralAlignment.criterion, `ChiralAlignment.supply, `ChiralAlignment.recover,
    `ChiralAlignment.previous, `ChiralAlignment.on_programme]
  let consumers := [`ChiralAlignment.final_of_open_calibrated, `ChiralAlignment.final_of_massless_calibrated,
    `ChiralAlignment.final_of_open_averaged_calibrated, `ChiralAlignment.final_of_massless_averaged_calibrated]
  let test : List (String × List Name × List Name × List Name) := [
    ("bare", [`ChiralAlignment.massless_rank, `ChiralAlignment.names_rank], beforeWave,
      raw ++ [`ChiralAlignment.independent, `ChiralAlignment.bare_rank]),
    ("suffix", [`ChiralAlignment.at_zero], prior ++ [`ChiralAlignment.criterion, `ChiralAlignment.kernel],
      transport),
    ("aligned", [`ChiralAlignment.identify], prior ++ [`ChiralAlignment.Calibrated],
      [`ChiralAlignment.kernel, `ChiralAlignment.not_closed, `ChiralAlignment.line]),
    ("probe", [`ChiralAlignment.criterion], beforeWave, inputs),
    ("fixed", [`ChiralAlignment.every_probe], beforeWave, inputs),
    ("clover", [`ChiralAlignment.from_source], cut ++ [`ChiralAlignment.criterion, `AxialCurrent.TwoT],
      transport ++ observe ++ [`ChiralAlignment.identify, `AxialCurrent.low_of_names,
        `LatticeSymm.current_dim, `LatticeSymm.current_law]),
    ("supply", [`ChiralAlignment.supply], cut ++ [`AxialCurrent.early, `ChiralAlignment.readings_of_two,
      `LatticeDag.RingSplit.Frame.Free3, `AxialCurrent.plane_moves], inputs),
    ("converse", [`ChiralAlignment.readings_of_two], cut ++ [`ChiralAlignment.supply],
      observe ++ [`AxialCurrent.early, `AxialCurrent.physical_active, `AxialCurrent.plane_moves,
        `AxialCurrent.scale_pos, `ChiralAlignment.nontrivial_action]),
    ("zero", [`ChiralAlignment.zero_iff], outer ++ past ++ [`AxialCurrent.restore],
      [`ChiralAlignment.supply, `ChiralAlignment.readings_of_two]),
    ("counterexamples", [`ChiralAlignment.shrinking_test, `ChiralAlignment.leakage,
      `ChiralAlignment.moving_test, `ChiralAlignment.no_budget], beforeWave,
      [`ChiralAlignment.uniform, `ChiralAlignment.spike_tail, `ChiralAlignment.obstruction])]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past ++ [`ChiralAlignment.restore_readings, `ChiralAlignment.from_source],
        inputs ++ tests ++ [`AxialCurrent.restore, `TraceSpin.restore, `MassScalar.restore,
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
