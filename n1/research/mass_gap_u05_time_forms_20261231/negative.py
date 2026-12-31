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
        ("reused.txt", lambda data: data + b"TimeForms.Result\n"),
        ("reports/TimeForms.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/TimeForms.Modulo.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("reports/TimeForms.Bump.log", lambda data: data + data),
        ("PublicCheck.olean", lambda data: data + b"X"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("LatticeDag/Ordered/Large.lean", lambda data: data + b"\n"),
        ("LatticeDag/Exchange.lean", lambda data: data + b"\n"),
        ("XuGap/ActualFiniteSU2OverlapU01.lean", lambda data: data + b"\n"),
        ("XuGap/ActualU2GWAlgebra.lean", lambda data: data + b"\n"),
        ("XuGap/ActualU1AdjointChordU01.lean", lambda data: data + b"\n"),
        ("TwistedVacuum/Result.lean", lambda data: data + b"\n"),
        ("PairedWords/WordHeat.lean", lambda data: data + b"\n"),
        ("ThermalWords/Identity.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Reduction.lean", lambda data: data + b"\n"),
        ("BoundaryWords/Fourth.lean", lambda data: data + b"\n"),
        ("SeaDisk/Result.lean", lambda data: data + b"\n"),
        ("SeaDisk/Sparse.lean", lambda data: data + b"\n"),
        ("SeaDisk/PowersOfTwo.lean", lambda data: data + b"\n"),
        ("SeaDisk/Reflection.lean", lambda data: data + b"\n"),
        ("SeaDisk/Estimate.lean", lambda data: data + b"\n"),
        ("LinkVolume/Result.lean", lambda data: data + b"\n"),
        ("LinkVolume/FiniteTest.lean", lambda data: data + b"\n"),
        ("LinkVolume/SeriesTail.lean", lambda data: data + b"\n"),
        ("LatticeGap/Nodes.lean", lambda data: data + b"\n"),
        ("LatticeDag/Selection.lean", lambda data: data + b"\n"),
        ("XuGap/CommonLate.lean", lambda data: data + b"\n"),
        ("XuGap/CommonPair.lean", lambda data: data + b"\n"),
        ("MassBridge/Result.lean", lambda data: data + b"\n"),
        ("MassBridge/ZeroTime.lean", lambda data: data + b"\n"),
        ("MassBridge/TimePositive.lean", lambda data: data + b"\n"),
        ("MassBridge/Selection.lean", lambda data: data + b"\n"),
        ("MassBridge/PlaneMatrix.lean", lambda data: data + b"\n"),
        ("MassBridge/Result.olean", lambda _: b""),
        ("LinkVolume/Result.olean", lambda _: b""),
        ("SeaDisk/Result.olean", lambda _: b""),
        ("BoundaryWords/Result.olean", lambda _: b""),
        ("PairedWords/Result.olean", lambda _: b""),
        ("TimeForms/Cut.olean", lambda _: b""),
        ("TimeForms/Result.olean", lambda _: b""),
        ("TimeForms/LongTime.olean", lambda _: b""),
        ("TimeForms/AnyTranslation.olean", lambda _: b""),
        ("TimeForms/Uniform.olean", lambda _: b""),
        ("TimeForms/Mirror.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/TimeForms.Components.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/TimeForms.Rounding.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"3434 project", b"3433 project")),
        ("kernel.log", lambda data: data.replace(b"207 local", b"206 local")),
        ("kernel.log", lambda data: data.replace(b"79641 constants", b"0 constants")),
    ]
    for file in sorted((root / "TimeForms").glob("*.lean")):
        cases.append(("TimeForms/" + file.name, lambda data: data + b"\n"))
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
        obj = clone / "TimeForms/Along.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch TimeForms/Along.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
