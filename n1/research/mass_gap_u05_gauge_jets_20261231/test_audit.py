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
        ("reused.txt", lambda data: data + b"TensorJets.Result\n"),
        ("reports/TensorJets.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("reports/TensorJets.Weights.log", lambda data: data.replace(b"Quot.sound", b"sorryAx")),
        ("reports/TensorJets.Expressions.log", lambda data: data + data),
        ("PublicCheck.olean", lambda data: data + b"X"),
        ("DerivativeFields/Linear.lean", lambda data: data + b"\n"),
        ("DerivativeFields/Result.olean", lambda _: b""),
        ("TotalJets/Profiles.lean", lambda data: data + b"\n"),
        ("TotalJets/Result.olean", lambda _: b""),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("LatticeDag/Ordered/Large.lean", lambda data: data + b"\n"),
        ("LatticeDag/Exchange.lean", lambda data: data + b"\n"),
        ("XuGap/ActualFiniteSU2OverlapU01.lean", lambda data: data + b"\n"),
        ("XuGap/ActualU2GWAlgebra.lean", lambda data: data + b"\n"),
        ("XuGap/ActualU1AdjointChordU01.lean", lambda data: data + b"\n"),
        ("LatticeOpen/Leaves.lean", lambda data: data + b"\n"),
        ("LatticeDag/Ordered/Root.lean", lambda data: data + b"\n"),
        ("LatticeDag/Split/Root.lean", lambda data: data + b"\n"),
        ("LatticeDag/Split/Fields/Glue1.lean", lambda data: data + b"\n"),
        ("LatticeDag/FieldNodes.lean", lambda data: data + b"\n"),
        ("LatticeDag/OneMap.lean", lambda data: data + b"\n"),
        ("LatticeDag/SameLimit.lean", lambda data: data + b"\n"),
        ("LatticeGap/Nodes.lean", lambda data: data + b"\n"),
        ("LatticeDag/FreeLevel.lean", lambda data: data + b"\n"),
        ("LatticeMove/Reflected.lean", lambda data: data + b"\n"),
        ("OneChoice/Split.lean", lambda data: data + b"\n"),
        ("Recon/Stmt/Quarter.lean", lambda data: data + b"\n"),
        ("LatticeOpen/Leaves.olean", lambda _: b""),
        ("OneChoice/Split.olean", lambda _: b""),
        ("LatticeMove/Reflected.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/TensorJets.Data.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/TensorJets.Pullback.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"2504 project", b"2503 project")),
        ("kernel.log", lambda data: data.replace(b"267 local", b"266 local")),
        ("kernel.log", lambda data: data.replace(b"78110 constants", b"0 constants")),
    ]
    for file in sorted((root / "TensorJets").glob("*.lean")):
        cases.append(("TensorJets/" + file.name, lambda data: data + b"\n"))
        cases.append(("TensorJets/" + file.stem + ".olean", lambda _: b""))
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
        obj = clone / "TensorJets/Pullback.olean"
        data = obj.read_bytes()
        obj.unlink()
        obj.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        try:
            compare(root, clone)
        except SystemExit as failure:
            if str(failure) != "FAIL mismatch TensorJets/Pullback.olean":
                raise
        else:
            raise SystemExit("missed a changed object")
    print(f"PASS rejected {len(cases)} audit mutations and one object mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
