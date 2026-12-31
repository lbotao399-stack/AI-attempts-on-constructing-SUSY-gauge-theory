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
        ("reused.txt", lambda data: data + b"OriginalFields.Result\n"),
        ("reports/OriginalFields.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/OriginalFields.Reflection.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("reports/OriginalFields.Span.log", lambda data: data + data),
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
        ("TimeForms/Result.lean", lambda data: data + b"\n"),
        ("TimeForms/Along.lean", lambda data: data + b"\n"),
        ("TimeForms/Uniform.lean", lambda data: data + b"\n"),
        ("TimeForms/Modulo.lean", lambda data: data + b"\n"),
        ("TimeForms/AnyTranslation.lean", lambda data: data + b"\n"),
        ("StripBound/Operator.lean", lambda data: data + b"\n"),
        ("LatticeMove/Seam.lean", lambda data: data + b"\n"),
        ("MassLift/Recenter.lean", lambda data: data + b"\n"),
        ("MassLift/Change.lean", lambda data: data + b"\n"),
        ("LatticeDag/Ordered/Root.lean", lambda data: data + b"\n"),
        ("LatticeDag/Energy/Flux.lean", lambda data: data + b"\n"),
        ("TimeForms/Result.olean", lambda _: b""),
        ("StripBound/Operator.olean", lambda _: b""),
        ("MassLift/Recenter.olean", lambda _: b""),
        ("MassBridge/Result.olean", lambda _: b""),
        ("LinkVolume/Result.olean", lambda _: b""),
        ("SeaDisk/Result.olean", lambda _: b""),
        ("BoundaryWords/Result.olean", lambda _: b""),
        ("PairedWords/Result.olean", lambda _: b""),
        ("OriginalFields/Facts.olean", lambda _: b""),
        ("OriginalFields/Result.olean", lambda _: b""),
        ("OriginalFields/Four.olean", lambda _: b""),
        ("OriginalFields/Assembly.olean", lambda _: b""),
        ("OriginalFields/Interior.olean", lambda _: b""),
        ("OriginalFields/Endpoint.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/OriginalFields.Components.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/OriginalFields.Recenter.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"3568 project", b"3567 project")),
        ("kernel.log", lambda data: data.replace(b"86 local", b"85 local")),
        ("kernel.log", lambda data: data.replace(b"77290 constants", b"0 constants")),
    ]
    for file in sorted((root / "OriginalFields").glob("*.lean")):
        cases.append(("OriginalFields/" + file.name, lambda data: data + b"\n"))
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
        obj = clone / "OriginalFields/Rows.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch OriginalFields/Rows.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
