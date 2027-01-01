"""Use the repository's empty-kernel verifier with the packet selector of
#2302 (chidafenxiaogui-alt). The additional check examines the proof before the old entry points.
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
    with tempfile.TemporaryDirectory(prefix="square-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "ChargeSquare")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let consumers := [`ChargeSquare.final_of_open, `ChargeSquare.final_of_massless,
    `ChargeSquare.final_of_open_averaged, `ChargeSquare.final_of_massless_averaged]
  for n in consumers do unless roots.contains n do refuse s!"missing root {n}"
  let combined := [`ChargeSquare.final_of_open_seven, `ChargeSquare.final_of_massless_seven,
    `ChargeSquare.final_of_open_averaged_seven, `ChargeSquare.final_of_massless_averaged_seven]
  for n in combined do unless roots.contains n do refuse s!"missing combined root {n}"
  let before := [`ChargeSquare.operator_square, `ChargeSquare.programme_square]
  let supply := [`ChargeSquare.supply_square]
  for n in before ++ supply do unless roots.contains n do refuse s!"missing root {n}"
  let forbidden := [`LatticeDag.WardLabels.RSquare, `LatticeDag.WardLabels.RSquareT,
    `LatticeDag.Charges.LabelAlgebraT, `LatticeDag.Charges.LabelAlgebra,
    `LatticeDag.WardLabels.labelAlgebra_of_ward, `LatticeDag.NameList.CoreLeaves,
    `LatticeOpen.CommonLeaves, `LatticeOpen.OpenLeaves, `LatticeOpen.MasslessLeaves]
  let light := [`LatticeDag.RingSplit.ShortDistanceFrame, `LatticeDag.RingSplit.Frame.Free3,
    `LatticeDag.RingSplit.Frame.Shell, `LatticeDag.RingSplit.Frame.Sizes, `ChargeSquare.rotation_part]
  for (phase, group, deny) in [("vanishing", before, `LatticeDag.NameList.RSquareHalf :: forbidden ++ light),
      ("ordered", [`ChargeSquare.from_ordered], forbidden ++ light),
      ("supply", supply, forbidden),
      ("combined", combined, [`LatticeDag.Energy.EnergyGrowth, `LatticeDag.Energy.Model.Good,
        `Recon.ScalarEstimates, `SlopeSelection.seven_of_eight])] do
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        if b.isPrefixOf n then refuse s!"forbidden dependency in {phase}: {n}"
    IO.println s!"{phase} audit passed, {used.size} constants"
"""
        (driver / "Check.lean").write_text(code.replace(marker, check + marker))
        (driver / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        (driver / "roots.txt").write_text("".join(n + "\n" for n in sorted(roots)))
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "-j1", "--trust=0", "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)
