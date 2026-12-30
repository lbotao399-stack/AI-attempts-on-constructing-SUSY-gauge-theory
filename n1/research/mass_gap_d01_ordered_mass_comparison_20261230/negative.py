"""Negative controls for the retained-build audit. Never write through a staged link."""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import re
import shutil
from tempfile import TemporaryDirectory

audit = runpy.run_path(str(Path(__file__).with_name("audit_build.py")))["audit"]


def test(root):
    root = root.resolve()
    audit(root)
    cases = [
        ("manifest.json", lambda data: data + b" "),
        ("reused.txt", lambda data: data + b"PositiveMass.Result\n"),
        ("OrderedMass/Ordered.lean", lambda data: data + b"\n"),
        ("PositiveMass/Band.lean", lambda data: data + b"\n"),
        ("GoT/Defs.lean", lambda data: data + b"\n"),
        ("OrderedMass/Result.olean", lambda _: b""),
        ("PositiveMass/Result.olean", lambda _: b""),
        ("PublicCheck.lean", lambda data: data.replace(b"#print axioms ", b"-- ", 1)),
        ("reports/PublicCheck.log", lambda data: data + data),
        ("reports/PositiveMass.Result.log", lambda data: data.replace(b"propext", b"sorryAx")),
        ("reports/OrderedMass.Result.log", lambda data: data.splitlines(keepends=True)[0]),
        ("roots.txt", lambda data: data.replace(b" theorem ", b" def ", 1)),
        ("readings.json", lambda data: data + b"\n"),
        ("Replay.lean", lambda data: data + b"\n"),
        ("kernel.log", lambda data: data.replace(b"2432 project", b"2431 project")),
        ("kernel.log", lambda data: data.replace(b"512 local", b"511 local")),
        ("kernel.log", lambda data: re.sub(rb"\b(?:76374|76356) constants\b", b"0 constants", data, count=1)),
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
    print(f"PASS rejected {len(cases)} mutations")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    test(parser.parse_args().stage)
