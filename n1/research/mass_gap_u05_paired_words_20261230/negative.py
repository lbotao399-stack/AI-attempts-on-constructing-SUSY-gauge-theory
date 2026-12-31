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
        ("reused.txt", lambda data: data + b"PairedWords.Result\n"),
        ("PairedWords/WickOrder.lean", lambda data: data + b"\n"),
        ("PairedWords/Spinor.lean", lambda data: data + b"\n"),
        ("PairedWords/AveragedCoefficients.lean", lambda data: data + b"\n"),
        ("PairedWords/PhysicalHeat.lean", lambda data: data + b"\n"),
        ("PairedWords/StrictFields.olean", lambda _: b""),
        ("PairedWords/Result.olean", lambda _: b""),
        ("reports/PairedWords.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/PairedWords.HeatApproximation.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("PairedWords/BasisChange.lean", lambda data: data + b"\n"),
        ("PairedWords/GaugeRead.lean", lambda data: data + b"\n"),
        ("PairedWords/LinkWord.olean", lambda _: b""),
        ("PairedWords/Comparison.lean", lambda data: data + b"\n"),
        ("PairedWords/WordHeat.lean", lambda data: data + b"\n"),
        ("LatticeDag/Energy/Family.lean", lambda data: data + b"\n"),
        ("TwistedVacuum/Result.lean", lambda data: data + b"\n"),
        ("LatticeDag/OneMap.lean", lambda data: data + b"\n"),
        ("PairedWords/RawContact.lean", lambda data: data + b"\n"),
        ("PairedWords/Adjustment.lean", lambda data: data + b"\n"),
        ("PairedWords/LinkSmearing.lean", lambda data: data + b"\n"),
        ("PairedWords/StencilHalf.lean", lambda data: data + b"\n"),
        ("PairedWords/Adaptive.lean", lambda data: data + b"\n"),
        ("PairedWords/OddGrid.lean", lambda data: data + b"\n"),
        ("PairedWords/Recorded.lean", lambda data: data + b"\n"),
        ("PairedWords/MeanCriterion.lean", lambda data: data + b"\n"),
        ("PairedWords/CommonInsertion.lean", lambda data: data + b"\n"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("PairedWords/MeanCriterion.olean", lambda _: b""),
        ("PairedWords/Comparison.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/PairedWords.StarNumber.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/PairedWords.MeanCriterion.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"2737 project", b"2736 project")),
        ("kernel.log", lambda data: data.replace(b"1001 local", b"1000 local")),
        ("kernel.log", lambda data: data.replace(b"77093 constants", b"0 constants")),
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
        obj = clone / "PairedWords/WickOrder.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch PairedWords/WickOrder.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
