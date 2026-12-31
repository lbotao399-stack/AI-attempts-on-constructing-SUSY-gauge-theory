"""Negative controls for the retained-build audit. Never write through a staged link."""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

lib = runpy.run_path(str(Path(__file__).with_name("audit_build.py")))
audit, compare = lib["audit"], lib["compare"]


def test(root):
    root = root.resolve()
    audit(root)
    cases = [
        ("manifest.json", lambda data: data + b" "),
        ("reused.txt", lambda data: data + b"SeaDisk.Result\n"),
        ("SeaDisk/Erase.lean", lambda data: data + b"\n"),
        ("SeaDisk/EraseOrder.lean", lambda data: data + b"\n"),
        ("SeaDisk/MomentFloor.lean", lambda data: data + b"\n"),
        ("SeaDisk/Truncated.lean", lambda data: data + b"\n"),
        ("SeaDisk/FullSupport.olean", lambda _: b""),
        ("SeaDisk/Result.olean", lambda _: b""),
        ("reports/SeaDisk.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/SeaDisk.Tests.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("SeaDisk/Sparse.lean", lambda data: data + b"\n"),
        ("SeaDisk/PhysicalCoefficients.lean", lambda data: data + b"\n"),
        ("SeaDisk/ProductSlope.olean", lambda _: b""),
        ("SeaDisk/CoefficientFloor.lean", lambda data: data + b"\n"),
        ("SeaDisk/ZeroOrder.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Reduction.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Result.olean", lambda _: b""),
        ("BoundaryWords/Interface.lean", lambda data: data + b"\n"),
        ("SeaDisk/IndicatorBound.olean", lambda data: data + b"X"),
        ("SeaDisk/VolumeCost.lean", lambda data: data + b"\n"),
        ("SeaDisk/Monotonicity.olean", lambda _: b""),
        ("LatticeDag/Energy/Family.lean", lambda data: data + b"\n"),
        ("TwistedVacuum/Result.lean", lambda data: data + b"\n"),
        ("LatticeDag/OneMap.lean", lambda data: data + b"\n"),
        ("SeaDisk/PowersOfTwo.lean", lambda data: data + b"\n"),
        ("SeaDisk/FactorLine.lean", lambda data: data + b"\n"),
        ("SeaDisk/Missing.lean", lambda data: data + b"\n"),
        ("SeaDisk/PressureSlope.lean", lambda data: data + b"\n"),
        ("SeaDisk/GlobalBound.lean", lambda data: data + b"\n"),
        ("SeaDisk/Occupation.lean", lambda data: data + b"\n"),
        ("SeaDisk/SmallOrders.lean", lambda data: data + b"\n"),
        ("SeaDisk/WindowParity.lean", lambda data: data + b"\n"),
        ("SeaDisk/Collar.lean", lambda data: data + b"\n"),
        ("PairedWords/Result.lean", lambda data: data + b"\n"),
        ("PairedWords/WordHeat.lean", lambda data: data + b"\n"),
        ("SeaDisk/BareFloor.lean", lambda data: data + b"\n"),
        ("SeaDisk/ThinOrders.lean", lambda data: data + b"\n"),
        ("ThermalWords/Result.lean", lambda data: data + b"\n"),
        ("ThermalWords/Identity.lean", lambda data: data + b"\n"),
        ("ThermalWords/LoopCriterion.lean", lambda data: data + b"\n"),
        ("SeaDisk/Estimate.lean", lambda data: data + b"\n"),
        ("SeaDisk/Moments.lean", lambda data: data + b"\n"),
        ("SeaDisk/OnePoint.lean", lambda data: data + b"\n"),
        ("SeaDisk/WilsonHops.lean", lambda data: data + b"\n"),
        ("SeaDisk/Absolute.lean", lambda data: data + b"\n"),
        ("SeaDisk/Lowering.lean", lambda data: data + b"\n"),
        ("SeaDisk/UpperSeries.lean", lambda data: data + b"\n"),
        ("SeaDisk/Necessary.lean", lambda data: data + b"\n"),
        ("SeaDisk/Physical.lean", lambda data: data + b"\n"),
        ("SeaDisk/Hierarchy.lean", lambda data: data + b"\n"),
        ("SeaDisk/WeightedLine.lean", lambda data: data + b"\n"),
        ("PublicCheck.olean", lambda data: data + b"a"),
        ("SeaDisk/FromReference.olean", lambda data: data + b"a"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("SeaDisk/WindowParity.olean", lambda _: b""),
        ("SeaDisk/CoefficientFloor.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/SeaDisk.Expansion.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/SeaDisk.WindowParity.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"3224 project", b"3223 project")),
        ("kernel.log", lambda data: data.replace(b"494 local", b"493 local")),
        ("kernel.log", lambda data: data.replace(b"79581 constants", b"0 constants")),
    ]
    with TemporaryDirectory() as temp:
        clone = Path(temp) / "copy"
        shutil.copytree(root, clone, copy_function=lambda src, dst: Path(dst).symlink_to(src))
        for file, change in cases:
            f = clone / file
            original = root / file
            data = original.read_bytes()
            altered = change(data)
            if data == altered or not f.is_symlink() or f.resolve() != original.resolve():
                raise SystemExit("bad fixture " + file)
            f.unlink()
            f.write_bytes(altered)
            try:
                with redirect_stdout(StringIO()):
                    audit(clone)
            except SystemExit as failure:
                if not str(failure).startswith("FAIL "):
                    raise
            else:
                raise SystemExit("accepted mutation " + file)
            finally:
                f.unlink()
                f.symlink_to(original)
        obj = clone / "SeaDisk/Erase.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch SeaDisk/Erase.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
