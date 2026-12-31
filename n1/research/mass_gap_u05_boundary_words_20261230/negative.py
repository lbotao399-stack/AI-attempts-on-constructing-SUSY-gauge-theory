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
        ("reused.txt", lambda data: data + b"BoundaryWords.Result\n"),
        ("BoundaryWords/HalfStep.lean", lambda data: data + b"\n"),
        ("BoundaryWords/ContactMirror.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Finish.lean", lambda data: data + b"\n"),
        ("BoundaryWords/MassSegment.lean", lambda data: data + b"\n"),
        ("BoundaryWords/RowBounds.olean", lambda _: b""),
        ("BoundaryWords/Result.olean", lambda _: b""),
        ("reports/BoundaryWords.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/BoundaryWords.Interface.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("BoundaryWords/PairRadius.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Chiral.lean", lambda data: data + b"\n"),
        ("BoundaryWords/PositiveRatio.olean", lambda _: b""),
        ("BoundaryWords/CentredTest.lean", lambda data: data + b"\n"),
        ("BoundaryWords/UniformLocal.lean", lambda data: data + b"\n"),
        ("LatticeDag/Energy/Family.lean", lambda data: data + b"\n"),
        ("TwistedVacuum/Result.lean", lambda data: data + b"\n"),
        ("LatticeDag/OneMap.lean", lambda data: data + b"\n"),
        ("BoundaryWords/FrameCharge.lean", lambda data: data + b"\n"),
        ("BoundaryWords/SmallDeficit.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Surface.lean", lambda data: data + b"\n"),
        ("BoundaryWords/LocalTests.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Suppression.lean", lambda data: data + b"\n"),
        ("BoundaryWords/FastMatrix.lean", lambda data: data + b"\n"),
        ("BoundaryWords/SegmentRows.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Reduction.lean", lambda data: data + b"\n"),
        ("BoundaryWords/SignedCells.lean", lambda data: data + b"\n"),
        ("PairedWords/Result.lean", lambda data: data + b"\n"),
        ("PairedWords/WordHeat.lean", lambda data: data + b"\n"),
        ("BoundaryWords/OneSite.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Fourth.lean", lambda data: data + b"\n"),
        ("ThermalWords/Result.lean", lambda data: data + b"\n"),
        ("ThermalWords/Identity.lean", lambda data: data + b"\n"),
        ("ThermalWords/LoopCriterion.lean", lambda data: data + b"\n"),
        ("BoundaryWords/SegmentExpectation.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Pressure.lean", lambda data: data + b"\n"),
        ("BoundaryWords/ExactGrowth.lean", lambda data: data + b"\n"),
        ("BoundaryWords/BareEquivalent.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Regroup.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Thin.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Leibniz.lean", lambda data: data + b"\n"),
        ("BoundaryWords/ReferenceExpectation.lean", lambda data: data + b"\n"),
        ("BoundaryWords/LogTest.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Interior.lean", lambda data: data + b"\n"),
        ("BoundaryWords/SegmentIntegral.lean", lambda data: data + b"\n"),
        ("PublicCheck.olean", lambda data: data + b"a"),
        ("BoundaryWords/Interval.olean", lambda data: data + b"a"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Reduction.olean", lambda _: b""),
        ("BoundaryWords/CentredTest.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/BoundaryWords.SegmentLipschitz.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/BoundaryWords.Reduction.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"3097 project", b"3096 project")),
        ("kernel.log", lambda data: data.replace(b"757 local", b"756 local")),
        ("kernel.log", lambda data: data.replace(b"78672 constants", b"0 constants")),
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
        obj = clone / "BoundaryWords/HalfStep.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch BoundaryWords/HalfStep.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
