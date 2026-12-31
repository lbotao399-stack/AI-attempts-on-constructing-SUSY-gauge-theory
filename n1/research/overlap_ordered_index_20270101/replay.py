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
    with tempfile.TemporaryDirectory(prefix="ordered-index-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "OrderedIndex")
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
  let elementary := inside ++ [`OrderedIndex.IndexData, `OrderedIndex.IndexOpen, `OrderedIndex.IndexZero,
    `OrderedIndex.restore_open, `OrderedIndex.restore_zero, `LatticeCharacter.invariant_ordered]
  let orderedTerms := [`OrderedIndex.fock_phase, `OrderedIndex.selection, `OrderedIndex.axial,
    `OrderedIndex.dichotomy, `OrderedIndex.twice_bad, `OrderedIndex.telescope, `OrderedIndex.exact_difference]
  let finite := orderedTerms ++ [`OrderedIndex.quarter_site, `OrderedIndex.order_product_eq,
    `OrderedIndex.separated, `OrderedIndex.original_means, `OrderedIndex.finite_test, `OrderedIndex.aligned_project,
    `OrderedIndex.splice_eq, `OrderedIndex.splice_average, `OrderedIndex.leakage_eq, `OrderedIndex.reduce]
  let relative := finite ++ [`OrderedIndex.exact_test, `OrderedIndex.unit_pos, `OrderedIndex.combine,
    `OrderedIndex.bound_iff, `OrderedIndex.relative_iff]
  let consumers := [`OrderedIndex.final_of_open_index, `OrderedIndex.final_of_massless_index,
    `OrderedIndex.final_of_open_averaged_index, `OrderedIndex.final_of_massless_averaged_index]
  let test := [
    ("order", [`OrderedIndex.occupied, `OrderedIndex.selection], elementary,
      [`OrderedIndex.fock_phase, `OrderedIndex.ordered_read]),
    ("first", [`OrderedIndex.quarter_iff, `OrderedIndex.first_slot, `OrderedIndex.detect], elementary,
      [`OrderedIndex.first_probe, `OrderedIndex.axial, `OrderedIndex.above_ceiling,
       `OrderedIndex.too_short, `OrderedIndex.selection, `OrderedIndex.negative_iff]),
    ("centering", [`OrderedIndex.exact_difference], elementary, orderedTerms),
    ("arbitrary", [`OrderedIndex.relative_iff], elementary ++ [`OrderedIndex.Escape, `OrderedIndex.Universal,
      `OrderedIndex.divisible, `OrderedIndex.OnSupport], relative),
    ("counts", [`OrderedIndex.negative_det, `OrderedIndex.signed_window, `OrderedIndex.joint_zero,
      `OrderedIndex.restricted_integrable], elementary,
      [`OrderedIndex.observed_cost, `OrderedIndex.rejected_cost, `OrderedIndex.negative_iff,
       `OrderedIndex.window, `OrderedIndex.above_ceiling]),
    ("matching", [`OrderedIndex.criterion, `OrderedIndex.of_escape], elementary ++ [`OrderedIndex.OnSupport],
      [`OrderedIndex.finite_test, `OrderedIndex.eventually_equal, `OrderedIndex.Escape.vanish, `OrderedIndex.window]),
    ("coefficients", [`OrderedIndex.filter_coeff, `OrderedIndex.twice_project], elementary,
      [`OrderedIndex.aligned_project, `OrderedIndex.keep_conjugate, `OrderedIndex.erase_other]),
    ("filtration", [`OrderedIndex.consistent], elementary ++ [`OrderedIndex.Escape, `OrderedIndex.Relative],
      [`OrderedIndex.split_filtration, `OrderedIndex.parity_mod, `OrderedIndex.lift_one,
       `OrderedIndex.glue_maps, `OrderedIndex.lift_requested, `LatticeDag.OneMap.exists_glue]),
    ("sufficient", [`OrderedIndex.supply], elementary ++ [`OrderedIndex.OnSupport],
      [`OrderedIndex.consistent, `OrderedIndex.of_escape, `OrderedIndex.relative_iff]),
    ("converse", [`OrderedIndex.from_realization_zero], outer ++ [`FrameRotations.on_programme],
      [`OrderedIndex.restore_zero, `LatticeCharacter.zero_iff, `LatticeCharacter.recover,
       `LatticeCharacter.realizations, `LatticeCharacter.previous])]
  for (phase, group, deny, demand) in test ++ consumers.map (fun n =>
      (toString n, [n], past ++ [`OrderedIndex.Escape, `OrderedIndex.OnSupport,
        `OrderedIndex.restore_open, `OrderedIndex.restore_zero, `OrderedIndex.Universal],
        data ++ relative ++ [`OrderedIndex.IndexData.signedSource,
        `LatticeCharacter.previous, `LatticeCharacter.on_programme,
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
