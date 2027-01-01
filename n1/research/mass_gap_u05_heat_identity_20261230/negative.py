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
        ("reused.txt", lambda data: data + b"ThermalWords.Result\n"),
        ("ThermalWords/ExactReading.lean", lambda data: data + b"\n"),
        ("ThermalWords/DualCharge.lean", lambda data: data + b"\n"),
        ("ThermalWords/Filling.lean", lambda data: data + b"\n"),
        ("ThermalWords/MassEquation.lean", lambda data: data + b"\n"),
        ("ThermalWords/AllSources.olean", lambda _: b""),
        ("ThermalWords/Result.olean", lambda _: b""),
        ("reports/ThermalWords.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/ThermalWords.Identity.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("ThermalWords/SharpMinors.lean", lambda data: data + b"\n"),
        ("ThermalWords/Monomial.lean", lambda data: data + b"\n"),
        ("ThermalWords/Threshold.olean", lambda _: b""),
        ("ThermalWords/LoopCriterion.lean", lambda data: data + b"\n"),
        ("ThermalWords/CommonTime.lean", lambda data: data + b"\n"),
        ("LatticeDag/Energy/Family.lean", lambda data: data + b"\n"),
        ("TwistedVacuum/Result.lean", lambda data: data + b"\n"),
        ("LatticeDag/OneMap.lean", lambda data: data + b"\n"),
        ("ThermalWords/CircleRoot.lean", lambda data: data + b"\n"),
        ("ThermalWords/GridResidual.lean", lambda data: data + b"\n"),
        ("ThermalWords/ExactCells.lean", lambda data: data + b"\n"),
        ("ThermalWords/ModeWalk.lean", lambda data: data + b"\n"),
        ("ThermalWords/AdjustedPath.lean", lambda data: data + b"\n"),
        ("ThermalWords/DirectionTest.lean", lambda data: data + b"\n"),
        ("ThermalWords/Relative.lean", lambda data: data + b"\n"),
        ("ThermalWords/Weights.lean", lambda data: data + b"\n"),
        ("ThermalWords/InsertionCells.lean", lambda data: data + b"\n"),
        ("PairedWords/Result.lean", lambda data: data + b"\n"),
        ("PairedWords/WordHeat.lean", lambda data: data + b"\n"),
        ("ThermalWords/OneDirection.lean", lambda data: data + b"\n"),
        ("ThermalWords/NormalDet.lean", lambda data: data + b"\n"),
        ("PublicCheck.olean", lambda data: data + b"a"),
        ("ThermalWords/LocalTolerance.olean", lambda data: data + b"a"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("ThermalWords/Weights.olean", lambda _: b""),
        ("ThermalWords/LoopCriterion.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/ThermalWords.LocalComparison.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/ThermalWords.Weights.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"2897 project", b"2896 project")),
        ("kernel.log", lambda data: data.replace(b"680 local", b"679 local")),
        ("kernel.log", lambda data: data.replace(b"77543 constants", b"0 constants")),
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
        obj = clone / "ThermalWords/ExactReading.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch ThermalWords/ExactReading.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
